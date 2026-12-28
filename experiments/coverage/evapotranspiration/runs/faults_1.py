"""Runs behind faults.md for the water of a watershed.

1. The published annual ET of Chintamani, and the 0.1 degree cells that it comes from.
2. The source of ET depends on the other watersheds of the file."""
import json, math, sys, tempfile, datetime as dt
from pathlib import Path
sys.dont_write_bytecode = True
import numpy as np
import geopandas as gpd
from shapely.geometry import shape, box
import run_1 as T
ROOT = T.ROOT

d = json.load(open(ROOT + 'native/build/pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))
geo = [shape(f['geometry']) for f in d['features']]; props = [f['properties'] for f in d['features']]
b = np.array([g.bounds for g in geo]); W, N = math.floor(b[:, 0].min() * 10) / 10, math.ceil(b[:, 3].max() * 10) / 10
nx, ny = math.ceil((b[:, 2].max() - W) * 10), math.ceil((N - b[:, 1].min()) * 10)
sets, share = [], []
centres = 0
for g in geo:
    c, t = T.places(g, (ny, nx), W, N, .1); centres += bool(c)
    s = np.zeros(nx * ny); s[c or t] = 1 / len(c or t); sets.append(s)
    a = np.array([g.intersection(box(W + i % nx * .1, N - i // nx * .1 - .1, W + i % nx * .1 + .1, N - i // nx * .1)).area for i in range(nx * ny)]); share.append(a / a.sum())
A, B = np.array(sets), np.array(share)
print(f'1. {len(geo)} watersheds on {ny} x {nx} cells of 0.1 degree; {centres} contain the centre of a cell; cells used by one watershed: {sorted(set((A > 0).sum(1).tolist()))}')
years = sorted(k for k in props[0] if k[:2] == '20')
print('   year       spread of the cells (mm)   published against mean of the touched cells, largest   weighted by area: median, largest difference')
allv = []
for y in years:
    e = np.array([json.loads(p[y])['ET'] for p in props]); x, *_ = np.linalg.lstsq(A, e, rcond=None)
    used = A.sum(0) > 0; ok = B[:, ~used].sum(1) < 1e-9
    r = np.abs(A @ x - e); w = np.abs(B @ x - e)[ok]; allv += list(w)
    print(f'   {y}  {x[used].min():6.0f} to {x[used].max():4.0f}  {r.max():22.4f}  {np.median(w):30.1f} {w.max():8.1f}   rank {np.linalg.matrix_rank(A)} of {used.sum()}, {ok.sum()} watersheds')
allv = np.array(allv); print(f'   all years: {np.mean(allv > 20):.1%} of the figures move by more than 20 mm, {np.mean(allv > 50):.1%} by more than 50 mm')

print('2. A watershed at 21.05 N, daily raster from 20.995 N on with 3 mm a day, monthly raster with 4 mm a day')
with tempfile.TemporaryDirectory() as t:
    root = Path(t); first = dt.date(2019, 7, 1)
    for i in range(14): T.write(root / 'd' / 'daily' / f'{first + dt.timedelta(i):%Y%m%d}.tif', np.full((100, 100), 3 / 86400), 78, 21.995, .01)
    T.write(root / 'm' / 'monthly' / '201907.tif', np.full((20, 20), 4 / 86400), 77.5, 22.5, .1)
    a, c = box(78.3, 21.03, 78.34, 21.07), box(78.3, 20.95, 78.34, 21.01)
    for name, g in (('alone', [a]), ('with a neighbour that reaches 20.95 N', [a, c])):
        v, s = T.L._calculate_period_et(gpd.GeoDataFrame({'uid': list('ab')[:len(g)]}, geometry=g, crs='EPSG:4326'), [(first, first + dt.timedelta(14), 'x')], {2019: root})
        print(f'   {name}: {v["x"][0]:.1f} mm in 14 days, source {s}')
print('3. days that are not in the series, and an archive for no days')
s = {f'2020-07-{i:02d}T00:00:00': {'Rainfall': 10.0, 'Runoff': 1.0} for i in range(1, 15) if i not in (3, 4, 5)}
print('  ', T.L._aggregate_rainfall_runoff(s, [(dt.date(2020, 7, 1), dt.date(2020, 7, 15), 'x')]))
y = np.array([float(p['weighted_avg_yeild']) for p in props]); w = allv.reshape(len(years), -1) / 1000 / y
print(f'4. weighting by area moves the published well depth by {np.median(w):.2f} m in the median, {w.max():.2f} m at most; the median size of it is {np.median([abs(json.loads(p[k])["WellDepth"]) for p in props for k in years]):.2f} m')
