"""Small made-up rasters and polygons with a known answer, for what the published data never holds.

usage: edges.py CLASS_AREAS LAYER_ZIP     (needs numpy, geopandas and shapely; the zip only gives the projection)
"""
import json, os, struct, subprocess, sys, tempfile, zipfile, zlib
import geopandas as gpd, numpy as np, pandas as pd
from shapely.geometry import MultiPolygon, Polygon, mapping
program, layer = map(os.path.abspath, sys.argv[1:])
prj = zipfile.ZipFile(layer); prj = prj.read([n for n in prj.namelist() if n.endswith('.prj')][0])
X, Y, D = 77.0, 13.0, 2 ** -13

def tif(path, a):
    """The one kind of GeoTIFF that wcs.ml reads: one tile, big-endian, 0 for no data."""
    h, w = a.shape; t = np.zeros((512, 512), 'u1'); t[:h, :w] = a; tile = zlib.compress(t.tobytes())
    s = lambda k, v: (k, 3, 1, struct.pack('>HH', v, 0))
    tags = [s(256, w), s(257, h), s(258, 8), s(259, 8), s(262, 1), s(277, 1), s(322, 512), s(323, 512),
            (324, 4, 1, None), (325, 4, 1, struct.pack('>I', len(tile))),
            (34264, 12, 16, struct.pack('>16d', D, 0, 0, X, 0, -D, 0, Y, *[0] * 7, 1)),
            (34735, 3, 16, struct.pack('>16H', 1, 1, 2, 3, 1024, 0, 1, 2, 1025, 0, 1, 1, 2048, 0, 1, 4326)),
            (42113, 2, 4, b'0.0\0')]
    at = 8 + 2 + 12 * len(tags) + 4; head = b''; extra = b''
    size = sum(len(v) for *_, v in tags if v and len(v) > 4)
    for k, ty, n, v in tags:
        if v is None: v = struct.pack('>I', at + size)
        if len(v) > 4: head += struct.pack('>HHII', k, ty, n, at + len(extra)); extra += v
        else: head += struct.pack('>HHI', k, ty, n) + v
    open(path, 'wb').write(b'MM\0*' + struct.pack('>IH', 8, len(tags)) + head + b'\0' * 4 + extra + tile)

def areas(a, zones, same=None):
    with tempfile.TemporaryDirectory() as d:
        tif(f'{d}/2017.tif', a)
        gpd.GeoDataFrame(dict(uid=[same or u for u in zones]), geometry=list(zones.values()), crs=4326).to_file(f'{d}/l.shp')
        json.dump(dict(type='FeatureCollection', features=[dict(type='Feature', properties=dict(uid=same or u),
            geometry=mapping(p)) for u, p in zones.items()]), open(f'{d}/w.json', 'w'))
        with zipfile.ZipFile(f'{d}/l.zip', 'w') as z:
            for e in ('shp', 'dbf', 'shx'): z.write(f'{d}/l.{e}', f'l.{e}')
            z.writestr('l.prj', prj)
        subprocess.run([program, 'sphere', d, f'{d}/w.json', f'{d}/l.zip', '2017', f'{d}/o.csv'], check=True)
        t = pd.read_csv(f'{d}/o.csv', dtype=dict(uid=str)).set_index('uid').drop(columns='year')
    return (t / one).round(2)

at = lambda i, j: (X + i * D, Y - j * D)
ring = lambda i, j, k, l: [at(i, j), at(k, j), at(k, l), at(i, l)]
box = lambda *q: Polygon(ring(*q))
one = 1.0; ones = np.ones((40, 40), 'u1')
one = areas(ones, dict(a=box(2, 2, 12, 12))).total['a'] / 100          # the area of a pixel
wrong = 0
def check(name, got, want):
    global wrong; ok = abs(got - want) < 0.5; wrong += not ok
    print('ok   ' if ok else 'WRONG', name, got, want)
half = ones.copy(); half[:20] = 0; half[30:] = 13
t = areas(half, {'empty': box(2, 2, 12, 12), 'half': box(2, 15, 12, 25), 'last': box(0, 30, 5, 35)})
for z, k, n in (('empty', 'missing', 100), ('empty', 'class_1', 0), ('half', 'missing', 50), ('half', 'class_1', 50), ('last', 'class_13', 25)):
    check(f'{z}, {k}', t[k][z], n)
t = areas(ones, {'hole': Polygon(ring(2, 2, 12, 12), [ring(4, 4, 8, 8)]),
    'parts': MultiPolygon([box(2, 2, 5, 5), box(20, 20, 25, 25)]),
    'overlapping parts': MultiPolygon([box(2, 2, 12, 12), box(6, 6, 16, 16)]),
    'half a pixel off': box(2.5, 2.5, 12.5, 12.5), 'beyond the west edge': box(-10, 2, 10, 12),
    'beyond a corner': box(35, 35, 60, 60), 'larger than the raster': box(-5, -5, 45, 45),
    'smaller than a pixel': box(5.1, 5.1, 5.3, 5.3), 'outside': box(100, 100, 110, 110)})
for z, n, m in (('hole', 84, 0), ('parts', 34, 0), ('overlapping parts', 164, 0), ('half a pixel off', 100, 0),
    ('beyond the west edge', 100, 100), ('beyond a corner', 25, 600), ('larger than the raster', 1600, 900),
    ('smaller than a pixel', 0, 0), ('outside', 0, 100)):
    check(f'{z}, class_1', t.class_1[z], n); check(f'{z}, missing', t.missing[z], m)
# The direction in which a ring is drawn does not matter.
t = areas(ones, {'hole drawn like its outer ring': Polygon(ring(2, 2, 12, 12), [ring(4, 4, 8, 8)]),
    'hole drawn the other way': Polygon(ring(2, 2, 12, 12), [ring(4, 4, 8, 8)[::-1]]),
    'one part reversed': MultiPolygon([Polygon(ring(2, 2, 5, 5)), Polygon(ring(20, 20, 25, 25)[::-1])])}).class_1
for z, n in (('hole drawn like its outer ring', 84), ('hole drawn the other way', 84), ('one part reversed', 34)):
    check(z, t[z], n)
# A watershed that is listed twice is refused, so it cannot be counted twice.
try: areas(ones, dict(a=box(2, 2, 12, 12), b=box(20, 20, 25, 25)), same='a'); refused = 0
except subprocess.CalledProcessError: refused = 1
check('a watershed listed twice is refused', refused, 1)
# Two polygons that share a slanted edge through pixel centres: no pixel in both, none in neither.
rng = np.random.default_rng(1); zones = {}
for i in range(300):
    a, b, c, d = map(int, rng.integers(1, 39, 4))
    if b == d: continue
    p, q = sorted([at(a + .5, b + .5), at(c + .5, d + .5)], key=lambda v: -v[1])
    west, east = at(0, 0)[0], at(40, 0)[0]
    zones[f'{i}w'] = Polygon([(west, p[1]), p, q, (west, q[1])])
    zones[f'{i}e'] = Polygon([(east, p[1]), (east, q[1]), q, p])
    zones[f'{i}b'] = Polygon([(west, p[1]), (east, p[1]), (east, q[1]), (west, q[1])])
t = areas(ones, zones).total; n = {z[:-1] for z in zones}
check(f'{len(n)} shared edges, pairs with a pixel in both or in neither', sum(abs(t[i + 'w'] + t[i + 'e'] - t[i + 'b']) > 0.5 for i in n), 0)
sys.exit(wrong > 0)
