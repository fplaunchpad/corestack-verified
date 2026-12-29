"""Real Chintamani: which figures of sections 3 to 6 mislead. real.py PROGRAM   Outlines: published layers. Heights: FABDEM. Distances to a bank: made up, straight line to the town."""
import os
import json, subprocess, sys, tempfile, pathlib, collections
import numpy as np, rasterio, rasterio.features, geopandas as gpd
P = os.environ['REPO']+'/native/build/pipelines/'; M = -10**12
m = gpd.read_file(P + 'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json')[['uid', 'area_in_ha', 'geometry']].reset_index(drop=True)
v = gpd.read_file(P + 'C/panchayat_boundaries.chik_ballapur_chintamani.json')[['vill_ID', 'vill_name', 'geometry']]
m.geometry = m.geometry.make_valid(); v.geometry = v.geometry.make_valid(); m, v = m.to_crs(32643), v.to_crs(32643)
print('watersheds', len(m), 'outlines', len(v), 'with number 0:', (v.vill_ID == 0).sum(), 'different numbers above 0:', v.vill_ID[v.vill_ID > 0].nunique(), 'outlines above 0', (v.vill_ID > 0).sum())
zero = v[v.vill_ID == 0]; print('share of the tehsil without a number', round(zero.area.sum() / v.area.sum() * 100, 2), '%')
k = v[v.vill_ID > 0].dissolve('vill_ID').reset_index()
o = gpd.overlay(m.assign(w=m.index + 1), k, how='intersection', keep_geom_type=True); o['ha'] = o.area / 1e4; o['ws'] = o.ha / m.area.values[o.w - 1] * 1e4; o['vs'] = o.ha / (o.vill_ID.map(k.set_index('vill_ID').area) / 1e4)
print('pairs', len(o), 'below 1% of the watershed', (o.ws < .01).sum(), 'below 1 ha', (o.ha < 1).sum(), 'below 1% of the village', (o.vs < .01).sum()); print('villages per watershed: median', o.groupby('w').size().median(), 'max', o.groupby('w').size().max(), '; watersheds per village max', o.groupby('vill_ID').size().max(), 'median', o.groupby('vill_ID').size().median())
town = k[k.vill_name.str.contains('hintamani', na=False)]; c = (town.union_all() if len(town) else v.union_all()).centroid; print('town outlines', len(town))
d = k.set_index('vill_ID').centroid.distance(c).round().astype(int)
def run(q):
    with tempfile.TemporaryDirectory() as t:
        a, b = pathlib.Path(t) / 'a', pathlib.Path(t) / 'b'; a.write_text('\n'.join(' '.join(map(str, l)) for l in q) + '\n'); subprocess.run([sys.argv[1], a, b], check=True, capture_output=True); return [list(map(int, l.split())) for l in b.read_text().split('\n')[:-1]]
W = len(m); lists = [(w, list(map(int, g.vill_ID))) for w, g in o.groupby('w')]
flat = lambda ls: [n for w, l in ls for n in (w, len(l), *l)]
dist = [n for i, x in d.items() for n in (int(i), x, x, x, x)]
def bank(ls): r = run([[3, 0, 1, 1, W, W, *range(1, W + 1), 1, len(ls), *flat(ls), 1, len(d), *dist, 0, 0]])[0]; return [r[1 + 16 * i] for i in range(W)]
big = [(w, [int(x) for x, s in zip(g.vill_ID, g.ws) if s >= .01] or [int(g.vill_ID.iloc[0])]) for w, g in o.groupby('w')]
a, b = bank(lists), bank(big); diff = [(x - y) for x, y in zip(a, b)]
print('largest distance to the town: comes from a village with less than 1% of the watershed in', sum(x > 0 for x in diff), 'of', W, '; more by a median', np.median([x for x in diff if x > 0]) if any(diff) else 0, 'm, at most', max(diff), 'm')
for t in (.05, .1):
    b2 = bank([(w, [int(x) for x, s in zip(g.vill_ID, g.ws) if s >= t] or [int(g.vill_ID.iloc[g.ws.argmax()])]) for w, g in o.groupby('w')]); print(f'below {t:.0%}:', sum(x > y for x, y in zip(a, b2)), 'max', max(x - y for x, y in zip(a, b2)))
# heights
with rasterio.open(P + 'E/fabdem.tif') as s:
    z = s.read(1); g = m.to_crs(s.crs).geometry; r = rasterio.features.rasterize(((x, i + 1) for i, x in enumerate(g)), out_shape=z.shape, transform=s.transform, dtype='int32')
h = [(w, *(int(round(float(x) * 1000)) for x in (z[r == w].min(), z[r == w].max(), z[r == w].mean()))) for w in range(1, W + 1) if (r == w).any()]
ar = [n for i, x in enumerate(m.area_in_ha) for n in (i + 1, int(round(x * 1e8)))]
qs = [[5, 1, weigh, W, 1, len(h), *(n for x in h for n in x), 1, W, *ar] for weigh in (0, 1)]; e, f = run(qs)
print('mean of the tehsil, equal', e[1] / 1000, 'area', f[1] / 1000, 'k n', e[3:5]); rel = np.array([e[5 + 4 * i] for i in range(W)]) / 1000; re_, ra = (np.array([x[7 + 4 * i] for i in range(W)]) / 1000 for x in (e, f)); area = m.area_in_ha.values
print('sign of the relative height differs in', int((np.sign(re_) != np.sign(ra)).sum()), 'relief median', np.median(rel), 'min', rel.min(), 'max', rel.max()); print('rank correlation of relief with area', round(float(np.corrcoef(rel.argsort().argsort(), area.argsort().argsort())[0, 1]), 2), 'areas', area.min(), np.median(area), area.max())
gy, gx = np.gradient(z.astype(float)); slope = np.hypot(gy / 30.9, gx / 30.0) * 100; sl = np.array([slope[r == w].mean() for w in range(1, W + 1)])
rs, ss = rel.argsort().argsort(), sl.argsort().argsort(); print('rank correlation of relief with mean slope', round(float(np.corrcoef(rs, ss)[0, 1]), 2))
p95 = np.array([np.percentile(z[r == w], 97.5) - np.percentile(z[r == w], 2.5) for w in range(1, W + 1)]); print('relief above twice the range of the middle 95%:', int((rel > 2 * p95).sum()), 'of', W)
i = np.argmax(rel / p95); print('example', m.uid[i], 'relief', rel[i], 'middle 95%', round(float(p95[i]), 1), 'mean slope %', round(float(sl[i]), 1))
cut = m.geometry.intersection(v.union_all()).area / m.area; print('watersheds with less than half in the outlines', int((cut < .5).sum()), 'less than 10%', int((cut < .1).sum()))
# the part of a watershed that its list of villages covers
cov = o.groupby('w').ha.sum() / (m.area.values[o.groupby('w').size().index - 1] / 1e4); full_cov = np.zeros(W); full_cov[cov.index - 1] = cov.values
print('watersheds without a village with a number', int((full_cov == 0).sum()), '; the villages of the list cover less than 10% in', int(((full_cov > 0) & (full_cov < .1)).sum()), ', less than half in', int(((full_cov > 0) & (full_cov < .5)).sum()))
r1 = run([[3, 0, 1, 1, W, W, *range(1, W + 1), 1, len(lists), *flat(lists), 1, len(d), *dist, 0, 0]])[0]
low = [i for i in range(W) if 0 < full_cov[i] < .1]; print('of those below 10%, k = n in', sum(r1[3 + 16 * i] == r1[4 + 16 * i] for i in low)); i = low[0]; print('example', m.uid[i], 'cover', round(full_cov[i] * 100, 1), '%, answer', r1[1 + 16 * i:5 + 16 * i])
inside = rasterio.features.rasterize([v.to_crs('EPSG:4326').union_all()], out_shape=z.shape, transform=s.transform, dtype='uint8') == 1
print('mean height of the land in the outlines of the tehsil', round(float(z[inside].mean()), 1), 'm, of all land in the watersheds', round(float(z[r > 0].mean()), 1), 'm'); print('sign against the land of the tehsil differs from area-weighted in', int((np.sign(np.array([x[3] / 1000 for x in h]) - z[inside].mean()) != np.sign(ra)).sum()), 'watersheds')
