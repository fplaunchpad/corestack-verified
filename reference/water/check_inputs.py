"""Makes the numbers of inputs.py again from the raw files, in another way, and compares every one.

usage: check_inputs.py RASTER_DIR LAYER.json DATA_DIR      needs numpy only

inputs.py reads the maps with rasterio, finds the pixels of a shape with rasterio, and takes areas
from a formula. Here the TIFF files are taken apart by hand, a pixel is in a shape if a line through
its centre crosses the edges an odd number of times to the left of it, and an area is an integral
over the latitude. Nothing is imported from inputs.py or second.py. Exits with 1 if a number differs.
Last, the cropped land is compared with the areas that the layer of watersheds publishes.
"""
import json, math, pathlib, struct, sys, zipfile, zlib
from fractions import Fraction
import numpy as np

tifs, published, data = map(pathlib.Path, sys.argv[1:])
YEARS = list(range(2017, 2026)); bad = []


def verdict(name, count, wrong):
    print(f'{name}: {count} compared, {wrong} differ')
    if wrong: bad.append(name)


def tiff(path):
    """A map of bytes in tiles, compressed with zlib: pixels, west edge, north edge, size of a pixel."""
    raw = path.read_bytes(); order = {b'II': '<', b'MM': '>'}[raw[:2]]
    assert struct.unpack(order + 'H', raw[2:4])[0] == 42, 'not a classic TIFF'
    at = struct.unpack(order + 'I', raw[4:8])[0]; tags = {}
    for i in range(struct.unpack(order + 'H', raw[at:at + 2])[0]):
        tag, kind, count = struct.unpack(order + 'HHI', raw[at + 2 + 12 * i:at + 10 + 12 * i])
        if kind not in (3, 4, 12): continue
        letter, size = {3: ('H', 2), 4: ('I', 4), 12: ('d', 8)}[kind]
        start = at + 10 + 12 * i
        if count * size > 4: start = struct.unpack(order + 'I', raw[start:start + 4])[0]
        tags[tag] = struct.unpack(f'{order}{count}{letter}', raw[start:start + count * size])
    w, h, tw, th = (tags[t][0] for t in (256, 257, 322, 323))
    assert tags[258] == (8,) and tags[259][0] in (8, 32946) and tags.get(317, (1,)) == (1,), 'another kind of TIFF'
    out = np.zeros((h, w), 'u1'); across = -(-w // tw)
    for i, (start, size) in enumerate(zip(tags[324], tags[325])):
        if not size: continue
        tile = np.frombuffer(zlib.decompress(raw[start:start + size]), 'u1').reshape(th, tw)
        r, c = i // across * th, i % across * tw
        part = out[r:r + th, c:c + tw]; part[:] = tile[:part.shape[0], :part.shape[1]]
    m = tags[34264]; assert m[1] == m[4] == 0, 'the map is turned'
    return out, m[3], m[7], m[0], -m[5]


maps = [tiff(tifs / f'{y}.tif') for y in YEARS]
_, west, north, dx, dy = maps[0]
assert all(m[1:] == maps[0][1:] and m[0].shape == maps[0][0].shape for m in maps), 'the maps have other grids'
maps = np.stack([m[0] for m in maps]); height, width = maps.shape[1:]


def shapefile(path):
    """The rings of each shape of a zipped shapefile, by the text in its column uid."""
    with zipfile.ZipFile(path) as z:
        shp, dbf = (z.read(next(n for n in z.namelist() if n.endswith(end))) for end in ('.shp', '.dbf'))
    count, head, size = struct.unpack('<IHH', dbf[4:12]); start = 1; columns = {}
    for i in range(32, head - 1, 32):
        if dbf[i] == 13: break
        columns[dbf[i:i + 11].split(b'\0')[0].decode()] = slice(start, start + dbf[i + 16]); start += dbf[i + 16]
    names = [dbf[head + size * i:][:size][columns['uid']].decode().strip() for i in range(count)]
    out, at = {}, 100
    for name in names:
        words = struct.unpack('>I', shp[at + 4:at + 8])[0]; body = shp[at + 8:at + 8 + 2 * words]; at += 8 + 2 * words
        assert struct.unpack('<I', body[:4])[0] == 5, 'not a polygon'
        parts, points = struct.unpack('<II', body[36:44]); starts = [*struct.unpack(f'<{parts}I', body[44:44 + 4 * parts]), points]
        xy = np.frombuffer(body[44 + 4 * parts:], '<f8').reshape(points, 2).tolist()
        out[name] = [xy[a:b] for a, b in zip(starts, starts[1:])]
    assert len(out) == count and at == len(shp)
    return out


def rings_of(g):
    return g['coordinates'] if g['type'] == 'Polygon' else [r for p in g['coordinates'] for r in p]


def rows_of(rings):
    """(row, first column, column after the last) for the pixels whose centre is in a shape."""
    crossings = {}
    for ring in rings:
        for (x0, y0), (x1, y1) in zip(ring, ring[1:]):
            if y0 == y1: continue
            low, high = sorted((y0, y1))
            for r in range(max(0, math.floor((north - high) / dy - .5)), min(height, math.ceil((north - low) / dy + .5))):
                y = north - (r + .5) * dy
                if (y0 > y) != (y1 > y): crossings.setdefault(r, []).append(x0 + (y - y0) * (x1 - x0) / (y1 - y0))
    for r, xs in crossings.items():
        xs.sort(); assert len(xs) % 2 == 0
        for a, b in zip(xs[::2], xs[1::2]):
            c0, c1 = (min(width, max(0, math.ceil((x - west) / dx - .5))) for x in (a, b))
            if c0 < c1: yield r, c0, c1


def ground(r):
    """Area of a pixel of row r in cm2: the strip of the ellipsoid, by three points of Gauss."""
    a, f = 6378137.0, 1 / 298.257223563; e2 = f * (2 - f); middle = math.radians(north - (r + .5) * dy); half = math.radians(dy) / 2
    def strip(lat): return a * a * (1 - e2) * math.cos(lat) / (1 - e2 * math.sin(lat) ** 2) ** 2
    t = half * math.sqrt(.6)
    return math.radians(dx) * half * (5 * strip(middle - t) + 8 * strip(middle) + 5 * strip(middle + t)) / 9 * 1e4


area = np.array([math.floor(ground(r) + .5) for r in range(height)])
sheds = {f['properties']['uid']: f for f in json.loads((tifs / 'watersheds.json').read_text())['features']}
edges = shapefile(tifs / 'layer.zip'); assert edges.keys() == sheds.keys()
bodies = json.loads(published.read_text())['features']
names = json.loads((data / 'names.json').read_text())
verdict('names', len(bodies) + len(sheds), sum(a != b['properties']['UID'] for a, b in zip(names['bodies'], bodies))
        + (names['watersheds'] != sorted(sheds)) + (len(names['bodies']) != len(bodies)) + (names['grid'] != [west, north, dx]) + (dx != dy))

# The published cropped land is on a sphere (issue #155 of our fork), which makes it 0.6% larger.
ball = np.array([math.radians(dx) * 6378137.0 ** 2 * (math.sin(math.radians(north - r * dy)) - math.sin(math.radians(north - (r + 1) * dy))) for r in range(height)])
holders, crops, on_ball = {}, [], []
for i, u in enumerate(names['watersheds'], 1):
    sums = np.zeros((len(YEARS), 4), 'i8'); balls = np.zeros((len(YEARS), 4))
    for r, c0, c1 in rows_of(edges[u]):
        for k in range(4):
            pixels = (maps[:, r, c0:c1] == 8 + k).sum(1)
            sums[:, k] += pixels * area[r]; balls[:, k] += pixels * ball[r]
        for c in range(c0, c1): holders.setdefault((r, c), []).append(i)
    crops.append(sums); on_ball.append(balls)
mine = []
for i, f in enumerate(bodies, 1):
    for r, c0, c1 in rows_of(rings_of(f['geometry'])):
        for c in range(c0, c1):
            for w in holders.get((r, c), [0]): mine.append((int(area[r]), i, w, *maps[:, r, c].tolist()))


def table(name):
    lines = [list(map(int, l.split())) for l in (data / name).read_text().splitlines()[1:]]
    n, w, b, p = lines[1]; at = 2 + b
    assert (n, w, b) == (len(YEARS), len(sheds), len(bodies)) and len(lines) == at + p + w * n
    return lines[0], lines[2:at], lines[at:at + p], lines[at + p:]


wanted_lists = [[0 if u not in sheds else 1 + names['watersheds'].index(u) for u in f['properties']['mws_uid_list'].split('|')] for f in bodies]
wanted_crops = np.concatenate(crops).tolist()
arguments, lists, given, land = table('pixels.txt')
verdict('pixels, with area, body, watershed and nine classes', len(given), sum((a != b) for a, b in zip(sorted(map(tuple, given)), sorted(mine))) + abs(len(given) - len(mine)))
verdict('lists of the bodies', len(lists), sum(a != [len(b), *b] for a, b in zip(lists, wanted_lists)))
verdict('cropped land', 4 * len(land), sum(a != b for x, y in zip(land, wanted_crops) for a, b in zip(x, y)))

arguments_2, rows, none, land_2 = table('layer.txt'); wrong = 0
for row, f, l in zip(rows, json.loads(published.read_text(), parse_float=Fraction)['features'], wanted_lists):
    p = f['properties']; keys = [('area_ored', 10 ** 8), ('total_area', 10 ** 8)]
    for y in YEARS: keys += [(f'{k}_{y - 2000}-{y - 1999}', 10 ** 8 if k == 'area' else 10 ** 4) for k in ('area', 'k', 'kr', 'krz')]
    values = [-1 if p.get(k) is None else math.floor(p[k] * unit + Fraction(1, 2)) for k, unit in keys]
    wrong += row != [len(l), *l, *values]
verdict('bodies from the layer, 38 numbers each', len(rows), wrong + (land_2 != land) + (none != []) + (arguments != [0] * 4) + (arguments_2 != [0] * 4))

keys = ['single_kharif_cropped_area', 'single_non_kharif_cropped_area', 'doubly_cropped_area', 'triply_cropped_area']
theirs = np.array([[[float(sheds[u]['properties'][f'{k}_{y}']) for k in keys] for y in YEARS] for u in names['watersheds']]) * 1e8
large = theirs > 0
print(f'published cropped land / ours: {(np.array(crops)[large] / theirs[large]).min() ** -1:.5f} at most, as on a sphere')
verdict('published cropped land, within 1 m2, with pixels measured on the sphere', theirs.size, int((np.abs(np.array(on_ball) * 1e4 - theirs) > 1e4).sum()))
print('nothing differs' if not bad else f'DIFFERENCES: {", ".join(bad)}'); sys.exit(bool(bad))
