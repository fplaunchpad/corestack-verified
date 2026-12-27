"""Checks the files of inputs.py, and those of `class-areas clip` that they start from, against the raw
rasters and boundaries.

usage: check_inputs.py CHECKOUT RASTER_DIR LAYER_ZIP PIXELS.json WORK_DIR PUBLISHED
It imports nothing from this folder. inputs.py finds pixels with GDAL and floating point. This file fills
the polygons itself, places pixels with fractions, and works out areas with 50 digits. Both read the
rasters and polygons with rasterio and geopandas, so a fault in those would not show. Exit status 1 when
anything differs.
"""
import json, math, pathlib, sys
from decimal import Decimal, getcontext
from fractions import Fraction
import geopandas as gpd, numpy as np, rasterio
getcontext().prec = 50
PI = Decimal('3.14159265358979323846264338327950288419716939937510582097494')
checkout, tifs, layer, index, work, published = map(pathlib.Path, sys.argv[1:7])
faults = 0

def report(what, wrong, of):
    global faults
    faults += bool(wrong); print(f'{what}: {wrong} of {of} differ')

def raster(path):
    with rasterio.open(path) as r: return r.read(1), r.transform

def crossings(polygon, t, shape):
    """Which pixel centres are inside: a centre is when a line west from it crosses the rings an odd number of times."""
    rings = [r for p in getattr(polygon, 'geoms', [polygon]) for r in (p.exterior, *p.interiors)]
    ends = [np.asarray(r.coords)[:, :2] for r in rings]
    a, b = np.concatenate([e[:-1] for e in ends]), np.concatenate([e[1:] for e in ends])
    ya, yb = (a[:, 1] - t.f) / t.e - .5, (b[:, 1] - t.f) / t.e - .5      # in rows, a centre on a whole number
    low, high = np.ceil(np.minimum(ya, yb)).astype(int), np.ceil(np.maximum(ya, yb)).astype(int)
    many = high - low; edge = np.repeat(np.arange(len(a)), many)
    row = np.arange(many.sum()) - np.repeat(np.cumsum(many) - many, many) + low[edge]
    x = a[edge, 0] + (row - ya[edge]) / (yb[edge] - ya[edge]) * (b[edge, 0] - a[edge, 0])
    col = np.ceil((x - t.c) / t.a - .5).astype(int)
    r0, c0, r1, c1 = row.min(), col.min(), row.max() + 1, col.max()      # the last crossing of a row is where the outside begins
    if r0 < 0 or c0 < 0 or r1 > shape[0] or c1 > shape[1]: raise SystemExit('a watershed beyond the raster')
    count = np.zeros((r1 - r0, c1 - c0 + 1), int); np.add.at(count, (row - r0, col - c0), 1)
    return r0, c0, np.cumsum(count, 1)[:, :-1] % 2 == 1

def sine(degrees):
    x = degrees * PI / 180; term = total = x; n = 1
    while abs(term) > Decimal(10) ** -45: term = -term * x * x / ((n + 1) * (n + 2)); n += 2; total += term
    return total

def north(lat):
    """Area from the equator to a latitude, for one radian of longitude, on WGS 84 in square metres."""
    f = 1 / Decimal('298.257223563'); e2 = f * (2 - f); e = e2.sqrt(); z = e * sine(lat)
    return Decimal(6378137) ** 2 * (1 - e2) / 2 * (z / (1 - z * z) + ((1 + z) / (1 - z)).ln() / 2) / e

def row_area(t, row, memo={}):
    top, high, wide = (Decimal(v) for v in (t.f, t.e, t.a))      # the exact values of the numbers in the file
    for r in (row, row + 1):
        if (top, high, r) not in memo: memo[top, high, r] = north(top + r * high)
    return wide * PI / 180 * (memo[top, high, row] - memo[top, high, row + 1]) * 10_000

def differ(v, given, r0, c0, own, values):
    """Pixels where a window from the files differs from the raster `values` inside `own`, with 254 outside.
    Looks at all pixels of either window."""
    size = len(v['ground']), v['width']; top, left = min(r0, v['row']), min(c0, v['col'])
    low, right = max(r0 + own.shape[0], v['row'] + size[0]), max(c0 + own.shape[1], v['col'] + size[1])
    a, b = np.full((low - top, right - left), 254, 'u1'), np.full((low - top, right - left), 254, 'u1')
    a[v['row'] - top:, v['col'] - left:][:size[0], :size[1]] = given.reshape(size)
    part = values[r0:r0 + own.shape[0], c0:c0 + own.shape[1]]
    b[r0 - top:, c0 - left:][:own.shape[0], :own.shape[1]] = np.where(own, part, 254)
    return int((a != b).sum())

form, coarse_grid = raster(published / 'landforms.tif')
px = json.loads(index.read_text()); rough = json.loads((work / 'coarse.json').read_text())
maps = {}
for y in px['years']:
    maps[y], fine_grid = raster(tifs / f'{y}.tif')
    if y == px['years'][0]: grid = fine_grid
    elif fine_grid != grid: raise SystemExit(f'{y} has another grid')
shape = maps[px['years'][0]].shape
for name, j, t, s in (('10 m', px, grid, shape), ('30 m', rough, coarse_grid, form.shape)):
    report(f'grid of the {name} pixels', sum(a != b for a, b in zip((j['x'], j['y'], j['dx'], j['dy'], j['w'], j['h']), (t.c, t.f, t.a, -t.e, s[1], s[0]))), 6)

def under(n, start, step, start_, step_, size):
    """For each centre at 10 m, the 30 m row or column that has it, or -1."""
    k = [math.floor((Fraction(start) + Fraction(2 * i + 1, 2) * Fraction(step) - Fraction(start_)) / Fraction(step_)) for i in range(n)]
    return np.array([v if 0 <= v < size else -1 for v in k])
row = under(shape[0], grid.f, grid.e, coarse_grid.f, coarse_grid.e, form.shape[0])
col = under(shape[1], grid.c, grid.a, coarse_grid.c, coarse_grid.a, form.shape[1])
clean = np.where((form >= 1) & (form <= 11), form, 255).astype('u1')
fine = np.where((row >= 0)[:, None] & (col >= 0)[None, :], clean[row[:, None], col[None, :]], 255)

polygons = gpd.read_file(f'zip://{layer}')[['uid', 'geometry']].to_crs(4326).set_index('uid').geometry
report('names of the watersheds', len(set(polygons.index) ^ {v['uid'] for v in px['windows']} | set(polygons.index) ^ {v['uid'] for v in rough['windows']}), len(polygons))
cover, small, large = (np.fromfile(p, 'u1') for p in (index.with_suffix('.bin'), work / 'landform.bin', work / 'coarse.bin'))
years = len(px['years']); wrong = dict.fromkeys(('cover', 'small', 'large'), 0); inside = [0, 0]
for v in px['windows']:
    size = len(v['ground']) * v['width']; place = crossings(polygons[v['uid']], grid, shape); inside[0] += int(place[2].sum())
    for k, y in enumerate(px['years']): wrong['cover'] += differ(v, cover[v['at'] + k * size:][:size], *place, maps[y])
    wrong['small'] += differ(v, small[v['at'] // years:][:size], *place, fine)
for v in rough['windows']:
    size = len(v['ground']) * v['width']; place = crossings(polygons[v['uid']], coarse_grid, form.shape); inside[1] += int(place[2].sum())
    wrong['large'] += differ(v, large[v['at']:][:size], *place, clean)
report('land cover at 10 m, nine years', wrong['cover'], inside[0] * years)
report('landform at 10 m', wrong['small'], inside[0]); report('landform at 30 m', wrong['large'], inside[1])
report('sizes of the files', sum((len(cover) != years * len(small), len(large) != sum(len(v['ground']) * v['width'] for v in rough['windows']))), 2)

for name, j, t in (('10 m', px, grid), ('30 m', rough, coarse_grid)):
    rows = [(v['row'] + k, a) for v in j['windows'] for k, a in enumerate(v['ground'])]
    exact = {r: row_area(t, r) for r in {r for r, _ in rows}}
    report(f'area of a {name} pixel, by row', sum(a != int(exact[r].to_integral_value()) for r, a in rows), len(rows))
    print(f'  nearest to where rounding turns: {float(min(abs(x % 1 - Decimal("0.5")) for x in exact.values())):.6f} cm2')

# The centres, from the text of the checkout run as Python, without its imports.
def run(path, name):
    text = (checkout / 'computing' / path).read_text(); start = text.index(f'\n{name} = ') + 1
    end = min((e for e in (text.find('\n\n', start), text.find('\n)\n', start) + 2, text.find('\n}\n', start) + 2) if e > start + 10), default=len(text))
    env = {'np': np}; exec(text[start:end], env); return env[name]
table = json.loads((work / 'centres.json').read_text())
whole = lambda v: [int((Decimal(repr(float(x))) * 10_000).to_integral_value()) for x in v]
pairs = [(table['terrain'], run('local_compute_helper.py', 'TERRAIN_CLUSTER_CENTROIDS').tolist())]
for zone, sides in run('lulc_X_terrain/utils.py', 'aez_lulcXterrain_cluster_centroids').items():
    pairs += [(table['zones'][zone[3:]][s], [t[str(k)]['cluster_vector'] for k in range(len(t))]) for s, t in sides.items()]
report('centres of the terrain and of every zone', sum(
    a['whole'] != [whole(v) for v in b] or [[float(x) for x in v] for v in a['exact']] != [[float(x) for x in v] for v in b] for a, b in pairs), len(pairs))
print('no fault' if not faults else f'{faults} checks failed'); sys.exit(bool(faults))
