"""Makes the real inputs of pipeline D from the maps of land cover of Chik Ballapur.

usage: inputs.py MAPS OUT       needs rasterio and scipy
MAPS has glc_2005.tif, glc_2010.tif, glc_2015.tif, glc_2020.tif and district.geojson.

OUT/2005.txt, OUT/2010.txt   the years 2005, 2010, 2015 and 2010, 2015, 2020: every pixel of the 25 m
                             map, row by row, in the format of second.py; gap 0, ahead 1, one division
OUT/altered.txt              the same map for 2005, changed so that it reaches what the district lacks
OUT/grid.json                west and north edge, rows and columns of the 25 m map (EPSG:6933)
OUT/given/                   forest of each year, and the district, on the 30 m map. published.py
                             gives these to CoRE Stack

Forest is the eleven classes that the project takes. A pixel of the 30 m map is in the district when
its centre is, and nothing outside is forest. The maps are moved to 25 m by the nearest pixel, with
rasterio, as in the project. The distance to the edge is measured on the whole 25 m map, outside the
district included, from centre to centre, and cut to whole metres.

altered.txt: the district is cut in six divisions (three from west to east, two from north to south).
Land cover is not known in a block of each year, in another place each time. In T1 it is also not
known where the distance is from 50 to 54, so that this class has no rate, and where it is from 55 to
56 in division 3, so that this region takes the rate of its class in the other divisions. The
distances are those of the real maps. gap is 1, and ahead is 40, so that pixels are full.
"""
import json
import pathlib
import sys

import numpy as np

import second

FOREST = (51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185)
KNOWN = FOREST + (10, 11, 12, 20, 120, 121, 122, 130, 140, 150, 152, 153, 181, 182, 183, 184, 186, 187,
                  190, 200, 201, 202, 210, 220)
YEARS = (2005, 2010, 2015, 2020)
RUNS = ((2005, 2010, 2015), (2010, 2015, 2020))


def distance(forest):
    """Whole metres from each pixel to the nearest one without forest, 0 without forest."""
    from scipy.ndimage import distance_transform_edt
    near = distance_transform_edt(forest, return_distances=False, return_indices=True)
    rows, cols = np.ogrid[:forest.shape[0], :forest.shape[1]]
    squares = ((near[0] - rows).astype(np.int64) ** 2 + (near[1] - cols).astype(np.int64) ** 2) * 625
    root = np.sqrt(squares.astype(float)).astype(np.int64)
    root -= root * root > squares                       # the exact whole root
    root += (root + 1) * (root + 1) <= squares
    return root


def altered(px):
    """px of the first run, with what the district lacks. The arrays are 2-dimensional."""
    out = {k: v.copy() for k, v in px.items()}
    rows, cols = np.nonzero(px["inside"])
    r = (np.arange(px["inside"].shape[0]) > np.median(rows))[:, None]
    c = np.searchsorted(np.quantile(cols, (1 / 3, 2 / 3)), np.arange(px["inside"].shape[1]))[None, :]
    out["division"] = 3 * r + c + 1
    h, w = px["inside"].shape
    for k, s in enumerate(("s1", "s2", "s3")):
        out[s][h // 4 * (k + 1): h // 4 * (k + 1) + h // 20, w // 3: 2 * w // 3] = -1
    out["s1"][(px["d1"] >= 50) & (px["d1"] <= 54)] = -1
    out["s1"][(px["d1"] >= 55) & (px["d1"] <= 56) & (out["division"] == 3)] = -1
    return out


def main(maps, out):
    import rasterio
    from rasterio.features import rasterize
    from rasterio.warp import Resampling, calculate_default_transform, reproject
    maps, out = pathlib.Path(maps), pathlib.Path(out)
    (out / "given").mkdir(parents=True, exist_ok=True)
    cover = {}
    for y in YEARS:
        with rasterio.open(maps / f"glc_{y}.tif") as r:
            cover[y], grid, profile = r.read(1), (r.transform, r.shape, r.crs, r.bounds), r.profile
        if y > YEARS[0] and grid != before:
            sys.exit(f"the map of {y} has another grid")
        before = grid
    at, shape, crs, bounds = grid
    district = json.loads((maps / "district.geojson").read_text())["features"]
    here = rasterize([(f["geometry"], 1) for f in district], shape, transform=at, dtype="uint8")
    for y in YEARS:
        if not np.isin(cover[y][here == 1], KNOWN).all():
            sys.exit(f"land cover that is not known in {y}: the rule for distances does not cover this")

    to, width, height = calculate_default_transform(crs, "EPSG:6933", shape[1], shape[0], *bounds, resolution=25)
    if (to.a, to.e) != (25, -25):
        sys.exit("the pixels are not 25 m")

    def move(a, name):
        profile.update(dtype="uint8", nodata=None, compress="lzw")
        with rasterio.open(out / "given" / f"{name}.tif", "w", **profile) as w:
            w.write(a, 1)
        b = np.zeros((height, width), dtype="uint8")
        reproject(a, b, src_transform=at, src_crs=crs, dst_transform=to, dst_crs="EPSG:6933",
                  resampling=Resampling.nearest)
        return b.astype(np.int64)

    inside = move(here, "district")
    state = {y: move((np.isin(cover[y], FOREST) & (here == 1)).astype("uint8"), f"forest_{y}") for y in YEARS}
    away = {y: distance(state[y]) for y in YEARS}
    for years in RUNS:
        px = {"inside": inside, "division": inside}
        for k, y in enumerate(years):
            px[f"s{k + 1}"], px[f"d{k + 1}"] = state[y], away[y]
        flat = {k: v.ravel() for k, v in px.items()}
        (out / f"{years[0]}.txt").write_bytes(second.case_text(flat, years, 0, 1))
        print(f"{years[0]}.txt: {inside.size} pixels, {inside.sum()} inside, forest "
              + ", ".join(str(int(state[y].sum())) for y in years))
        if years is RUNS[0]:
            flat = {k: np.broadcast_to(v, inside.shape).ravel() for k, v in altered(px).items()}
            (out / "altered.txt").write_bytes(second.case_text(flat, years, 1, 40))
    (out / "grid.json").write_text(json.dumps({"west": to.c, "north": to.f, "rows": height, "columns": width}))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: inputs.py MAPS OUT")
    main(*sys.argv[1:])
