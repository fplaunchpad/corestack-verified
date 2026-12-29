"""Water in the zones of influence, and the pixels behind the crop and tree series, in Chintamani, from the land cover maps v3 in native/build/india. Asks nothing; $PY after places_env.sh.
The first part counts water bodies, the second watersheds and years. A pixel of 10 m in degrees counts when its middle is inside."""
import json, math, pathlib, statistics as s
import numpy as np, rasterio
from rasterio.features import rasterize
from shapely.geometry import shape
ROOT = pathlib.Path(__file__).resolve().parents[5]; I = ROOT / 'native/build/india'
with rasterio.open(I / '2022.tif') as r: m = r.read(1); T = r.transform; back = ~T
H, WI = m.shape; rows = []
for f in json.loads((ROOT / 'native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json').read_text())['features']:
    g = shape(f['geometry']); A = float(f['properties']['area_ored'] or 0)
    if A <= 0: continue
    c = g.centroid; w = 1 / (1 + math.exp(-50 * (A - .2))); R = (1 - w) * (126.84 * math.log(A + .05) + 383.57) + round(w * (140 * math.log(A + .05) + 500))
    ky = 110650; kx = 111320 * math.cos(math.radians(c.y)) * 1.0002; x, y = back * (c.x, c.y); dx, dy = T.a * kx, -T.e * ky; n = int(R / dx) + 2; x0, x1, y0, y1 = max(0, int(x) - n), min(WI, int(x) + n + 1), max(0, int(y) - n), min(H, int(y) + n + 1)
    if x1 <= x0 or y1 <= y0: continue
    q = m[y0:y1, x0:x1]; d = ((np.arange(x0, x1) + .5 - x) * dx) ** 2 + ((np.arange(y0, y1)[:, None] + .5 - y) * dy) ** 2 <= R * R; k = q[d & (q != 0)]
    if k.size: rows.append((float(np.isin(k, (2, 3, 4)).mean()), float(np.isin(k, (8, 9, 10, 11)).mean()), A, int(k.size)))
rows.sort(); w = [r[0] for r in rows]; big = [r for r in rows if r[2] >= 5]
print('zones', len(rows), '| water, share of the known pixels: median', round(s.median(w), 4), 'above 5%', sum(x > .05 for x in w), 'above 10%', sum(x > .1 for x in w), 'largest', [round(t, 3) for t in rows[-1]], '| of bodies from 5 ha:', len(big), 'median', round(s.median(r[0] for r in big), 4), '| crops: median', round(s.median(r[1] for r in rows), 3), 'lowest', round(min(r[1] for r in rows), 3))
W = [f for f in json.loads((I / 'watersheds.json').read_text())['features']]; ids = rasterize(((shape(f['geometry']), k + 1) for k, f in enumerate(W)), m.shape, transform=T, dtype='uint8')
count = {}
for y in range(2017, 2025):
    with rasterio.open(I / f'{y}.tif') as r: q = r.read(1)
    for n, C in (('crop', (8, 9, 10, 11)), ('tree', (6, 13)), ('shrub', (12,))): count[n, y] = np.bincount(ids[np.isin(q, C)], minlength=115)[1:]
whole = np.bincount(ids.ravel(), minlength=115)[1:]
for n in ('crop', 'tree', 'shrub'):
    a = np.array([count[n, y] for y in range(2017, 2025)]); p = a / whole; f = a.max(0) / np.maximum(1, a.min(0)); k = np.unravel_index(p.argmin(), p.shape)
    print(n, 'share of the watershed: lowest', round(float(p.min()), 4), 'pixels', int(a[k]), W[k[1]]['properties']['uid'], 2017 + int(k[0]), 'median', round(float(np.median(p)), 3), 'highest', round(float(p.max()), 3), '| largest year over smallest: median', round(float(np.median(f)), 2), 'highest', round(float(f.max()), 1), W[int(f.argmax())]['properties']['uid'], a[:, int(f.argmax())].tolist(), '| below 1% in', int((p < .01).sum()), 'of', p.size)
