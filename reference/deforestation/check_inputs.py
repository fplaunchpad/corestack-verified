"""Checks the files that inputs.py makes against the maps and the outline, in other ways.

usage: check_inputs.py MAPS OUT [2005.txt]        needs rasterio (to read), shapely, scipy, pandas

- Where a 25 m pixel lies on the 30 m map comes from the formulas of the equal-area cylinder on the
  WGS 84 ellipsoid, not from PROJ. Every state has to be that of the 30 m pixel under the centre.
  (GDAL allows itself an error of 1/8 pixel when it moves a map. Here it makes no difference.)
- Whether the centre of a 30 m pixel is in the district comes from shapely.
- The nearest pixel without forest comes from a search tree, and the root of its square is exact.
- altered.txt is compared with 2005.txt: what may differ, and that it reaches what it is made for.
"""
import json
import math
import pathlib
import sys

import numpy as np
import pandas as pd
import rasterio
import shapely
from scipy.spatial import cKDTree

FOREST = {51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185}
A, E = 6378137.0, math.sqrt((2 - 1 / 298.257223563) / 298.257223563)


def expect(ok, what):
    if not ok:
        sys.exit(f"check_inputs: {what}")


def q(sine):
    return (1 - E * E) * (sine / (1 - (E * sine) ** 2) + np.arctanh(E * sine) / E)


def degrees(east, north):
    """Longitude and latitude of places in EPSG:6933 (true at 30 degrees)."""
    k = math.cos(math.radians(30)) / math.sqrt(1 - (E * 0.5) ** 2)
    want = 2 * k * north / A
    sine = want / 2
    for _ in range(50):                                             # Newton; q' = 2 (1-e2) / (1-e2 s2)2
        sine = sine - (q(sine) - want) * (1 - (E * sine) ** 2) ** 2 / (2 * (1 - E * E))
    return np.degrees(east / (A * k)), np.degrees(np.arcsin(sine))


def table(path):
    with open(path) as f:
        head = [int(v) for v in f.readline().split()]
    t = pd.read_csv(path, sep=" ", skiprows=1, header=None, dtype=np.int64,
                    names=["inside", "division", "s1", "s2", "s3", "d1", "d2", "d3"])
    expect(len(t) == head[5], f"{path}: {len(t)} lines, not {head[5]}")
    return head, t


def main(maps, out, only=None):
    maps, out = pathlib.Path(maps), pathlib.Path(out)
    grid = json.loads((out / "grid.json").read_text())
    rows, cols = grid["rows"], grid["columns"]
    lon, _ = degrees(grid["west"] + 25 * (np.arange(cols) + .5), 0)
    _, lat = degrees(0, grid["north"] - 25 * (np.arange(rows) + .5))
    shape = shapely.from_geojson(json.dumps(json.loads((maps / "district.geojson").read_text())["features"][0]["geometry"]))
    shapely.prepare(shape)
    first = None
    for name in [only] if only else ["2005.txt", "2010.txt"]:
        head, t = table(out / name)
        expect(head[3:] == [0, 1, rows * cols], f"{name}: first line")
        maps30, inside30 = [], None
        for y in head[:3]:
            with rasterio.open(maps / f"glc_{y}.tif") as r:
                at, cover = r.transform, r.read(1)
            if inside30 is None:
                x30 = at.c + at.a * (np.arange(cover.shape[1]) + .5)
                y30 = at.f + at.e * (np.arange(cover.shape[0]) + .5)
                inside30 = shapely.contains_xy(shape, *np.meshgrid(x30, y30))
            lut = np.array([v in FOREST for v in range(256)])
            maps30.append(lut[cover] & inside30)
        x, y = (lon - at.c) / at.a, (lat - at.f) / at.e             # place on the 30 m map, in pixels

        r, c = np.floor(y).astype(int), np.floor(x).astype(int)
        ok = ((r >= 0) & (r < cover.shape[0]))[:, None] & ((c >= 0) & (c < cover.shape[1]))[None, :]
        place = np.clip(r, 0, cover.shape[0] - 1)[:, None], np.clip(c, 0, cover.shape[1] - 1)[None, :]

        def compare(got, m, what):
            wrong = got != (m[place] & ok)
            expect(not wrong.any(), f"{name}: {what} differs from the map in {wrong.sum()} pixels")
            print(f"{name}: {what}: {int(got.sum())} pixels, equal")

        inside = t.inside.to_numpy().reshape(rows, cols)
        expect(np.isin(inside, (0, 1)).all() and (t.division == t.inside).all(), f"{name}: inside or division")
        compare(inside == 1, inside30, "district")
        for k, m in enumerate(maps30, 1):
            s = t[f"s{k}"].to_numpy().reshape(rows, cols)
            d = t[f"d{k}"].to_numpy().reshape(rows, cols)
            expect(np.isin(s, (0, 1)).all() and not (s[inside == 0]).any(), f"{name}: state {k}")
            compare(s == 1, m, f"forest {head[k - 1]}")
            forest = np.argwhere(s == 1)
            bare = np.pad(s, 1) == 1
            touched = np.zeros((rows + 2, cols + 2), bool)          # beside or at a corner of forest
            for i in (-1, 0, 1):
                for j in (-1, 0, 1):
                    touched |= np.roll(bare, (i, j), (0, 1))
            edge = np.argwhere(touched[1:-1, 1:-1] & (s == 0))
            _, near = cKDTree(edge).query(forest)
            square = ((forest - edge[near]) ** 2).sum(1)
            values, code = np.unique(square, return_inverse=True)
            want = np.array([math.isqrt(625 * int(v)) for v in values])[code]
            expect((d[s == 1] == want).all() and not d[s == 0].any(), f"{name}: distance {k}")
            print(f"{name}: distance {head[k - 1]}: equal, 25 to {want.max()} m")
        if first is None:
            first = t
    if only:
        return
    head, t = table(out / "altered.txt")
    expect(head[:3] == [2005, 2010, 2015] and head[3:5] == [1, 40], "altered.txt: first line")
    for k in ("inside", "d1", "d2", "d3"):
        expect((t[k] == first[k]).all(), f"altered.txt: {k}")
    here = t.inside == 1
    expect(set(t.division[here]) == set(range(1, 7)), "altered.txt: divisions")
    place = pd.DataFrame({"r": np.repeat(np.arange(rows), cols), "c": np.tile(np.arange(cols), rows), "v": t.division})[here]
    expect((place.groupby("r").v.agg(lambda v: (v > 3).nunique()) == 1).all(), "altered.txt: north and south")
    for k in ("s1", "s2", "s3"):
        gone = t[k] == -1
        expect((gone | (t[k] == first[k])).all() and (gone & here).sum() > 100_000, f"altered.txt: {k}")
        print(f"altered.txt: {k} not known in {int((gone & here).sum())} pixels of the district")
    expect(not ((t.s1 == 1) & t.d1.between(50, 54)).any(), "altered.txt: 50 to 54 m")
    expect(not ((t.s1 == 1) & t.d1.between(55, 56) & (t.division == 3)).any(), "altered.txt: 55 m in division 3")
    print("altered.txt: agrees with its description")


if __name__ == "__main__":
    main(*sys.argv[1:])
