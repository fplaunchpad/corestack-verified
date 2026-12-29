"""The exact mean of entry 155 beside that of Earth Engine, on the pixels kept in found.json for watershed 3_7453 and 21 January 2023 (made from 1 July 2017 in years of 364 days). Asks nothing. Needs shapely and rasterio: $PY after places_env.sh.
It counts pixels of 30 m in degrees in one watershed."""
import json, pathlib, collections
import numpy as np, rasterio
from shapely.geometry import shape, box, Point
from shapely.prepared import prep
HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parents[4]; UID = '3_7453'; F = json.loads((HERE / 'found.json').read_text())
W = shape([f for f in json.loads((ROOT / 'native/build/india/watersheds.json').read_text())['features'] if f['properties']['uid'] == UID][0]['geometry']); P = prep(W)
P30 = 30 / 111319.49079327358; rows = F[f'155 {UID} the pixels, and 50 m around']['answer']['list']; ee_ = {k: F[f'155 {UID} {k}']['answer'] for k in ('mean', 'sum', 'count')}
with rasterio.open(ROOT / 'native/build/india/2022.tif') as r: v3 = r.read(1); back = ~r.transform
D = '2023-01-21'; CROP = {8, 9, 10, 11}; TREE = {6, 13}
out = []
for lon, lat, v, c in rows:
    b = box(lon - P30 / 2, lat - P30 / 2, lon + P30 / 2, lat + P30 / 2); w = 1 if P.contains(b) else W.intersection(b).area / P30 ** 2; x, y = back * (lon, lat); block = v3[int(y) - 1:int(y) + 2, int(x) - 1:int(x) + 2]
    out.append((w, P.contains(Point(lon, lat)), None if v < -8 else v, int(c), int(v3[int(y), int(x)]), np.cos(np.radians(lat)), block))
print('pixels touched', sum(t[0] > 0 for t in out), 'with the centre inside', sum(t[1] for t in out), 'cut', sum(0 < t[0] < 1 for t in out), 'area in pixels', round(W.area / P30 ** 2, 2), 'found', round(sum(t[0] for t in out), 2), 'without NDVI', sum(t[2] is None for t in out))
def mean(p): p = [(w, v) for w, v in p if v is not None and w > 0]; return sum(w * v for w, v in p) / sum(w for w, _ in p), sum(w for w, _ in p), len(p)
for name, S in (('crop', CROP), ('tree', TREE), ('shrub', {12})):
    k = f'{name}_{D}'; print(name, 'Earth Engine', round(ee_['mean'][k], 6), 'weight', round(ee_['sum'][k] / ee_['mean'][k], 2), 'count', ee_['count'][k])
    for t, p in {'exact parts': [(w, v) for w, i, v, c, *_ in out if c in S], 'centres': [(float(i), v) for w, i, v, c, *_ in out if c in S], 'true area': [(w * a, v) for w, i, v, c, _, a, _ in out if c in S], 'classes of v3 in the middle': [(w, v) for w, i, v, _, c, *_ in out if c in S], 'v3, all nine fine pixels': [(w * np.isin(b, list(S)).mean(), v) for w, i, v, _, _, _, b in out]}.items(): m = mean(p); print('   ', t, round(m[0], 6), round(m[1], 2), m[2])
for name in ('crop', 'tree'):
    p = [f['properties'] for f in json.loads((ROOT / f'native/build/pipelines/B/ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_{name}.json').read_text())['features'] if f['properties']['uid'] == UID][0]; print('published', name, p[D])
print('all pixels', round(mean([(w, v) for w, i, v, *_ in out])[0], 6))
print('share of each class, v4 at 30 m beside v3 in the middle', {c: (sum(t[3] == c for t in out), sum(t[4] == c for t in out)) for c in range(14)}, 'the same', sum(t[3] == t[4] for t in out), 'of', len(out))
print('with the classes of v3 of another year, in the middle of the pixel: crop, tree')
for y in range(2017, 2026):
    with rasterio.open(ROOT / f'native/build/india/{y}.tif') as r: m = r.read(1)
    q = [m[int((back * (lon, lat))[1]), int((back * (lon, lat))[0])] for lon, lat, *_ in rows]; print('   ', y, [round(mean([(t[0], t[2]) for t, c in zip(out, q) if c in S])[0], 4) for S in (CROP, TREE)])
