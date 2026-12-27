"""Makes the maps of inputs.py again from the raw files, in another way, and compares every number.

usage: check_inputs.py MAPS LAND_COVER DATA      needs numpy only

inputs.py reads and draws with rasterio and geopandas. Here the TIFF files and the shapefile are taken apart by hand,
the place of a pixel in a map is worked out with exact fractions, a value is rounded with decimal numbers, a pixel is in
a watershed if a line to the west of its centre crosses the edges an odd number of times, a road is cut at every grid
line that it crosses, and an area is an integral over the latitude. Nothing is imported from the other programs.
Exits with 1 if a number differs, except for roads that pass within 1e-7 of a pixel of an edge between pixels.
"""
import json
import math
import pathlib
import struct
import sys
import zipfile
import zlib
from decimal import ROUND_HALF_UP, Decimal
from fractions import Fraction

import numpy as np

maps, land, data = map(pathlib.Path, sys.argv[1:])
bad = []


def verdict(name, count, wrong):
    print(f"{name}: {count} compared, {wrong} differ")
    if wrong:
        bad.append(name)


def tiff(path):
    """(pixels, west, north, width, height of a pixel, nodata) of a tiled TIFF compressed with zlib."""
    raw = path.read_bytes()
    e = {b"II": "<", b"MM": ">"}[raw[:2]]
    at = struct.unpack(e + "I", raw[4:8])[0]
    tags = {}
    for i in range(struct.unpack(e + "H", raw[at:at + 2])[0]):
        tag, kind, count = struct.unpack(e + "HHI", raw[at + 2 + 12 * i:at + 10 + 12 * i])
        letter, size = {2: ("s", 1), 3: ("H", 2), 4: ("I", 4), 12: ("d", 8)}.get(kind, (None, 0))
        if letter:
            start = at + 10 + 12 * i
            if count * size > 4:
                start = struct.unpack(e + "I", raw[start:start + 4])[0]
            tags[tag] = struct.unpack(f"{e}{count}{letter}", raw[start:start + count * size])
    assert tags[259][0] in (8, 32946) and tags.get(317, (1,)) == (1,) and tags.get(277, (1,)) == (1,), path
    kind = e + {1: "u", 2: "i", 3: "f"}[tags.get(339, (1,))[0]] + str(tags[258][0] // 8)
    w, h, tw, th = (tags[t][0] for t in (256, 257, 322, 323))
    out = np.zeros((h, w), kind)
    across = -(-w // tw)
    for i, (start, size) in enumerate(zip(tags[324], tags[325])):
        assert size, "an empty tile"
        r, c = i // across * th, i % across * tw
        part = out[r:r + th, c:c + tw]
        part[:] = np.frombuffer(zlib.decompress(raw[start:start + size]), kind).reshape(th, tw)[:part.shape[0], :part.shape[1]]
    if 34264 in tags:
        m = tags[34264]
        place = m[3], m[7], m[0], -m[5]
    else:
        place = tags[33922][3], tags[33922][4], tags[33550][0], tags[33550][1]
    nodata = float(tags[42113][0].split(b"\0")[0]) if 42113 in tags else None
    return (out, *place, nodata)


names = json.loads((data / "names.json").read_text())
text = [line.split() for line in (data / "maps.txt").read_text().splitlines()]
rows, columns = int(text[0][1]), int(text[1][1])
got = {}
for name, kind, r, c in text[2:]:
    got[name] = np.frombuffer((data / f"{name}.bin").read_bytes(), {"i32": "<i4", "i16": "<i2"}[kind]).reshape(int(r), int(c))

_, west, north, step, _, _ = tiff(maps / "slope.tif")
west, north, step = Fraction(west), Fraction(north), Fraction(step)
xs = [west + (names["first_column"] + c + Fraction(1, 2)) * step for c in range(columns)]
ys = [north - (names["first_row"] + r + Fraction(1, 2)) * step for r in range(rows)]


# The window: the pixels of 30 m that the land cover touches, and 12 more on each side. The years: the last three.
cover, cover_west, cover_north, fine, _, _ = tiff(land / f"{names['years'][0]}.tif")
box = [(Fraction(cover_west) - west) / step, (Fraction(cover_west) + cover.shape[1] * Fraction(fine) - west) / step,
       (north - Fraction(cover_north)) / step, (north - Fraction(cover_north) + cover.shape[0] * Fraction(fine)) / step]
box = [Fraction(round(3 * v), 3) for v in box]
want = [math.floor(box[0]) - 12, math.ceil(box[1]) + 12, math.floor(box[2]) - 12, math.ceil(box[3]) + 12]
have = [names["first_column"], names["first_column"] + columns, names["first_row"], names["first_row"] + rows]
verdict("edges of the window", 4, sum(a != b for a, b in zip(want, have)))
verdict("years", 3, sum(a != b for a, b in zip(names["years"], sorted(int(p.stem) for p in land.glob("20*.tif"))[-3:])))


def under(path, xs, ys):
    """The values of a map at the given places, and which of them are outside the map or have no data."""
    grid, w, n, dx, dy, nodata = tiff(path)
    c = [math.floor((x - Fraction(w)) / Fraction(dx)) for x in xs]
    r = [math.floor((Fraction(n) - y) / Fraction(dy)) for y in ys]
    out_c, out_r = (np.array([not 0 <= i < size for i in line]) for line, size in ((c, grid.shape[1]), (r, grid.shape[0])))
    values = grid[np.ix_([min(max(i, 0), grid.shape[0] - 1) for i in r], [min(max(i, 0), grid.shape[1] - 1) for i in c])]
    gone = out_r[:, None] | out_c[None, :]
    return values, gone if nodata is None else gone | (values == nodata)


def rounded(values):
    different, place = np.unique(values, return_inverse=True)
    whole = [int((Decimal(v.item()) * 10_000).to_integral_value(ROUND_HALF_UP)) for v in different]
    return np.array(whole, "i8")[place].reshape(values.shape)


MEASURED = {"annualPrecipitation": "rain", "meanAnnualTemperature": "temperature", "aridityIndex": "aridity",
            "referenceEvapoTranspiration": "evapotranspiration", "elevation": "elevation", "slope": "slope",
            "aspect": "aspect", **{f"{a}soil{b}": f"{a}_{c}" for a in ("top", "sub") for b, c in
                                   (("PH", "ph"), ("OC", "carbon"), ("CEC", "cec"), ("BD", "density"))}}
CODES = {"topsoilTexture": "top_texture", "subsoilTexture": "sub_texture", "drainage": "drainage", "AWC": "awc"}
for file, name in MEASURED.items():
    values, gone = under(maps / f"{file}.tif", xs, ys)
    assert not gone[got["inside"] == 1].any(), f"{file} has gaps in the watersheds"
    want = np.where(gone, -2_000_000_000, rounded(values))
    verdict(name, want.size, (want != got[name]).sum())
for file, name in CODES.items():
    values, gone = under(maps / f"{file}.tif", xs, ys)
    verdict(name, values.size, (np.where(gone, -1, values) != got[name]).sum())
values, gone = under(maps / "distToDrainage.tif", xs, ys)
verdict("stream", values.size, (np.isin(values, (3, 4, 5, 6, 7)) != got["stream"]).sum())
verdict("ndvi", got["ndvi"].size, (got["ndvi"] != -2_000_000_000).sum())

fine_x = [x + k * step / 3 for x in xs for k in (-1, 0, 1)]
fine_y = [y - k * step / 3 for y in ys for k in (-1, 0, 1)]
for i, year in enumerate(names["years"], 1):
    values, gone = under(land / f"{year}.tif", fine_x, fine_y)
    verdict(f"land cover of {year}", values.size, (np.where(gone, -1, values.astype("i8")) != got[f"cover{i}"]).sum())


# ---------------------------------------------------------------- watersheds
def shapefile(path):
    """The rings of each shape by the text in its column uid."""
    with zipfile.ZipFile(path) as z:
        shp, dbf = (z.read(next(n for n in z.namelist() if n.endswith(end))) for end in (".shp", ".dbf"))
    count, head, size = struct.unpack("<IHH", dbf[4:12])
    start, fields = 1, {}
    for i in range(32, head - 1, 32):
        if dbf[i] == 13:
            break
        fields[dbf[i:i + 11].split(b"\0")[0].decode()] = start, start + dbf[i + 16]
        start += dbf[i + 16]
    out, at = {}, 100
    for i in range(count):
        a, b = fields["uid"]
        name = dbf[head + size * i + a:head + size * i + b].decode().strip()
        words = struct.unpack(">I", shp[at + 4:at + 8])[0]
        body = shp[at + 8:at + 8 + 2 * words]
        at += 8 + 2 * words
        parts, points = struct.unpack("<II", body[36:44])
        starts = [*struct.unpack(f"<{parts}I", body[44:44 + 4 * parts]), points]
        xy = np.frombuffer(body[44 + 4 * parts:], "<f8").reshape(points, 2)
        out[name] = [xy[a:b] for a, b in zip(starts, starts[1:])]
    return out


cx, cy = np.array([float(x) for x in xs]), np.array([float(y) for y in ys])
found, twice = np.zeros((rows, columns), "i4"), np.zeros((rows, columns), bool)
sheds = shapefile(land / "layer.zip")
assert sorted(sheds) == names["watersheds"], "the names of the watersheds"
for number, name in enumerate(sorted(sheds), 1):
    odd = np.zeros((rows, columns + 1), "i4")
    for ring in sheds[name]:
        for (x0, y0), (x1, y1) in zip(ring, ring[1:]):
            if y0 == y1:
                continue
            r = np.nonzero((cy >= min(y0, y1)) & (cy < max(y0, y1)))[0]
            np.add.at(odd, (r, np.searchsorted(cx, x0 + (cy[r] - y0) * (x1 - x0) / (y1 - y0))), 1)
    here = np.cumsum(odd, 1)[:, :-1] % 2 == 1
    twice |= here & (found > 0)
    found[here] = number
verdict("inside", found.size, ((found > 0) != got["inside"]).sum())
verdict("watershed", found.size - twice.sum(), ((found != got["watershed"]) & ~twice).sum())
print(f"  {twice.sum()} pixels are in two watersheds and are left out of the last line")

# ---------------------------------------------------------------- roads
road, near = np.zeros((rows, columns), bool), np.zeros((rows, columns), bool)
left, top, size = float(xs[0] - step / 2), float(ys[0] + step / 2), float(step)
count = 0


def mark(x, y, grid):
    r, c = np.floor(y).astype(int), np.floor(x).astype(int)
    ok = (r >= 0) & (r < rows) & (c >= 0) & (c < columns)
    grid[r[ok], c[ok]] = True


for feature in json.loads((maps / "roads.geojson").read_text())["features"]:
    shape = feature["geometry"]
    lines = {"Point": lambda c: [[c, c]], "LineString": lambda c: [c], "MultiLineString": lambda c: c}[shape["type"]](shape["coordinates"])
    for line in lines:
        x, y = ((np.array([p[i] for p in line]) - o) / size * sign for i, o, sign in ((0, left, 1), (1, top, -1)))
        for x0, y0, x1, y1 in zip(x, y, x[1:], y[1:]):
            count += 1
            cuts = [np.array([0.0, 1.0])]
            for a, b in ((x0, x1), (y0, y1)):
                if a != b:
                    cuts.append((np.arange(math.ceil(min(a, b)), math.floor(max(a, b)) + 1) - a) / (b - a))
            t = np.sort(np.concatenate(cuts))
            middle = (t[1:] + t[:-1]) / 2
            mark(x0 + middle * (x1 - x0), y0 + middle * (y1 - y0), road)
            for dx in (-1e-7, 1e-7):
                for dy in (-1e-7, 1e-7):
                    mark(x0 + t * (x1 - x0) + dx, y0 + t * (y1 - y0) + dy, near)
wrong = road != (got["road"] == 1)
print(f"road: {count} pieces of road, {road.sum()} pixels here, {wrong.sum()} differ")
verdict("road, away from corners of pixels", (~near | (road == (got['road'] == 1))).sum(), (wrong & ~near).sum())

# ---------------------------------------------------------------- areas
def area(y0, y1, width):
    """The ground between two latitudes, by Simpson's rule on the element of area of the ellipsoid."""
    a, f = 6378137.0, 1 / 298.257223563
    e2 = f * (2 - f)
    height = lambda y: a * a * (1 - e2) * math.cos(y) / (1 - e2 * math.sin(y) ** 2) ** 2
    y0, y1 = math.radians(y0), math.radians(y1)
    return math.radians(width) * (y1 - y0) / 6 * (height(y0) + 4 * height((y0 + y1) / 2) + height(y1)) * 1e4


for name, line, side in (("area", ys, step), ("fine_area", fine_y, step / 3)):
    want = np.array([area(float(y - side / 2), float(y + side / 2), float(side)) for y in line])
    verdict(name, len(line), (np.abs(want - got[name][:, 0]) > 0.5 + 0.02).sum())
sys.exit(f"different: {bad}" if bad else 0)
