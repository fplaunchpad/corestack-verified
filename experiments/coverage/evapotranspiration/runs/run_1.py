"""CoRE Stack's local water code against rule_1.py: rainfall archive, daily means, ET of a period, well depth.

Needs rasterio, geopandas and shapely. Stand-ins for Django, CuPy, xarray and zarr are below."""
import csv, datetime as dt, importlib, json, os, random, sys, tempfile, types
from pathlib import Path
from unittest.mock import MagicMock
sys.dont_write_bytecode = True
import geopandas as gpd
import numpy as np
import pandas as pd
import rasterio
from rasterio.features import geometry_mask
from rasterio.transform import from_origin
from shapely.geometry import Point, box
import rule_1 as Q

ROOT = '/Users/kc/corestack-verified/'
CO = ROOT + '.tools/core-stack-backend'
M = Q.M
rng = random.Random(3)


def stub(name, **k):
    m = MagicMock(name=name); m.__path__ = []; m.__name__ = name; m.__spec__ = None
    for a, b in k.items(): setattr(m, a, b)
    sys.modules[name] = m
    return m


class Gpu(np.ndarray):
    def get(self): return np.asarray(self)


def gpu(f): return lambda *a, **k: (lambda r: tuple(np.asarray(x).view(Gpu) for x in r) if isinstance(r, tuple) else np.asarray(r).view(Gpu))(f(*a, **k))


cp = stub('cupy', **{n: gpu(getattr(np, n)) for n in 'asarray count_nonzero isfinite bincount nonzero unique zeros zeros_like concatenate array where maximum minimum'.split()}, int32=np.int32, float32=np.float32, nan=np.nan)
for n in ('computing', 'computing.mws', 'computing.hydrology_gpu', 'computing.hydrology_gpu.algorithms'):
    m = types.ModuleType(n); m.__path__ = [CO + '/' + n.replace('.', '/')]; sys.modules[n] = m
for n in ('xarray', 'zarr', 'tqdm', 'computing.path_utils', 'computing.local_compute_helper', 'computing.misc', 'computing.misc.aquifer_vector_local', 'computing.mws.runoff_gpu', 'computing.mws.et_download',
          'computing.mws.hydrology_records', 'computing.utils', 'computing.config_loader', 'utilities', 'utilities.gee_utils', 'utilities.geoserver_sync_gate', 'nrm_app', 'nrm_app.celery', 'computing.hydrology_gpu.downloads', 'computing.hydrology_gpu.config'): stub(n)
sys.modules['computing.hydrology_gpu'].config = sys.modules['computing.hydrology_gpu.config']
stub('computing.hydrology_gpu.et_download', FLDAS_CA_DAILY_PATCH_FILLED_SOURCE='d_filled', FLDAS_CA_DAILY_SOURCE='d', FLDAS_GLOBAL_MONTHLY_PATCH_FILLED_SOURCE='m_filled', FLDAS_GLOBAL_MONTHLY_SOURCE='m')
L = importlib.import_module('computing.mws.generate_hydrology_local')
A = importlib.import_module('computing.hydrology_gpu.rainfall_archive')


def write(path, a, west, north, res, nodata=-9999.0):
    path.parent.mkdir(parents=True, exist_ok=True)
    with rasterio.open(path, 'w', driver='GTiff', height=a.shape[0], width=a.shape[1], count=1, dtype='float64', crs='EPSG:4326', transform=from_origin(west, north, res, res), nodata=nodata) as f: f.write(a, 1)


def places(g, shape, west, north, res):
    t = from_origin(west, north, res, res)
    return tuple([int(i) for i in np.flatnonzero(geometry_mask([g], shape, t, invert=True, all_touched=a))] for a in (False, True))


def grid(shape, gap, neg):
    return [M if rng.random() < gap else -rng.randint(1, 10**6) if rng.random() < neg else rng.randint(0, 9 * 10**7) for _ in range(shape[0] * shape[1])]


def raster(g, shape): return np.array([-9999.0 if v == M else v / 1e12 for v in g]).reshape(shape)


def et(rounds=25):
    worst = asked = lost = 0
    for k in range(rounds):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d) / 'et'
            shapes = [Point(78 + rng.random(), 13 + rng.random()).buffer(rng.choice([.004, .02, .06, .2])) for _ in range(12)]
            ws = gpd.GeoDataFrame({'uid': [str(i) for i in range(12)]}, geometry=shapes, crs='EPSG:4326')
            first = dt.date(2019, 7, 1) + dt.timedelta(rng.randint(0, 340)); last = min(dt.date(2020, 7, 1), first + dt.timedelta(rng.choice([14, 14, 30])))
            fine, coarse = (90, 90), (16, 16)
            wide = rng.random() < .7
            west = 77.7 if wide else 78.5
            use = wide or all(s.bounds[0] >= west for s in shapes)
            daily, monthly = {}, {}
            for i in range((last - first).days):
                q = first + dt.timedelta(i); mo = (q.year, q.month)
                if rng.random() < .8:
                    daily[q] = grid(fine, .15, .05); write(root / 'd' / 'daily' / f'{q:%Y%m%d}.tif', raster(daily[q], fine), west, 14.3, .02)
                if mo not in monthly:
                    monthly[mo] = grid(coarse, .1, .1); write(root / 'm' / 'monthly' / f'{q:%Y%m}.tif', raster(monthly[mo], coarse), 77.6, 14.4, .1)
            if not daily: use = False
            rule = [Q.period_et(first, last, daily, monthly, places(s, fine, west, 14.3, .02), places(s, coarse, 77.6, 14.4, .1), use) for s in shapes]
            for path in ('direct', 'cached'):
                try:
                    if path == 'direct': v = L._calculate_period_et(ws, [(first, last, 'x')], {2019: root})[0]['x']
                    else: v = L._calculate_period_et_from_aggregates(ws, [(first, last, 'x')], L._ensure_period_et_aggregate_rasters(periods=[(first, last, 'x')], et_roots_by_year={2019: root}, aggregate_root=Path(d) / 'agg'))[0]['x']
                except ValueError as e:
                    assert M in rule, e; lost += 1; continue
                assert M not in rule
                for a, b in zip(v, rule): worst = max(worst, abs(a * 1000 - b)); asked += 1
    print(f'ET of a period: {asked} figures, largest difference {worst:.3f} um; {lost} runs refused by both')


def rain_means():
    src = Path(CO, 'computing/hydrology_gpu/algorithms/tiled_timeseries.py'), Path(CO, 'computing/hydrology_gpu/algorithms/timeseries.py')
    ns = []
    for p, name in zip(src, ('per_watershed_sum_count', 'per_watershed_avg')):   # the functions alone, without the imports of the file
        import ast
        node = [n for n in ast.parse(p.read_text()).body if isinstance(n, ast.FunctionDef) and n.name == name]
        e = {'cp': cp}; exec(compile(ast.Module(node, []), str(p), 'exec'), e); ns.append(e[name])
    worst = asked = 0
    for _ in range(300):
        n = rng.randint(1, 400); ids = [rng.randint(0, 6) for _ in range(n)]; v = [M if rng.random() < .3 else rng.randint(0, 300000) for _ in range(n)]
        s, c = {}, {}
        cut = rng.randint(0, n)
        for a, b in ((0, cut), (cut, n)):
            i, x, y = ns[0](np.array(ids[a:b], int), np.array([np.nan if q == M else q / 1000 for q in v[a:b]]))
            for w, p, q in zip(i, x, y): s[int(w)] = s.get(int(w), 0) + float(p); c[int(w)] = c.get(int(w), 0) + int(q)
        for w in range(1, 7):
            r = Q.daily_mean(ids, v, w); assert (r == M) == (w not in s)
            if r != M: worst = max(worst, abs(s[w] / c[w] * 1000 - r)); asked += 1
    print(f'daily means, two tiles: {asked} figures, largest difference {worst:.3f} um')
    print('one pixel of three without a value, tiled', [x.tolist() for x in map(np.asarray, ns[0](np.array([1, 1, 1]), np.array([10., np.nan, 20.])))], 'not tiled', ns[1](np.array([1, 1, 1]), np.array([10., np.nan, 20.]))[0])


def archives():
    n = 0
    seen = set()
    for _ in range(4000):
        want = [dt.date(2020, 7, 1) + dt.timedelta(i) for i in range(rng.randint(1, 5))]
        have = want if rng.random() < .8 else want[1:]
        nx, ny = rng.randint(2, 4), rng.randint(2, 4)
        rain = [[M if rng.random() < .2 else rng.choice([0, 0, 0, 5]) for _ in range(nx * ny)] for _ in have]
        marked = rng.random() < .4
        g = (780, 140, 10, 10, nx, ny); area = (780 + rng.choice([0, 0, 0, -1, 3]), 140 - 10 * ny + rng.choice([0, 0, -1]), 780 + 10 * nx - rng.choice([0, 0, 0, -1]), 140)
        class DS:
            time = types.SimpleNamespace(values=np.array(have, 'datetime64[ns]')); x = types.SimpleNamespace(values=np.array([785. + 10 * i for i in range(nx)])); y = types.SimpleNamespace(values=np.array([135. - 10 * i for i in range(ny)]))
            precipitation = types.SimpleNamespace(max=lambda dim: types.SimpleNamespace(values=np.array([max((v for v in d if v != M), default=np.nan) for d in rain], float)))
            def __enter__(s): return s
            def __exit__(s, *a): pass
        A.xr.open_zarr = lambda *a, **k: DS(); A.zarr.open_group = lambda *a, **k: types.SimpleNamespace(attrs={'download_complete': True} if marked else {})
        r = Q.archive(rain, have, want, marked, g, area); seen.add(r)
        ok, why = A.archive_covers('/', want[0], want[-1] + dt.timedelta(1), area)
        assert ok == (r == 0), (ok, why, r); n += 1
    print(f'archive: {n} made-up archives agree, answers seen {sorted(seen)}')


def published():
    d = json.load(open(ROOT + 'native/build/pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))
    worst = [0, 0, 0]; n = [0, 0]
    for f in d['features']:
        p = f['properties']; ys = sorted(k for k in p if k[:2] == '20'); y = R6(p['weighted_avg_yeild'])
        v = [json.loads(p[k]) for k in ys]; w = []
        for x in v:
            c = Q.change(*(Q.R(int(round(x[k] * 1e6)), 1000) for k in ('Precipitation', 'RunOff', 'ET')))
            worst[0] = max(worst[0], abs(c - x['DeltaG'] * 1000)); w.append(Q.well(c, y, 10000)); worst[1] = max(worst[1], abs(w[-1] - x['WellDepth'] * 1e6)); n[0] += 1
        for i in range(len(ys) - 4):
            worst[2] = max(worst[2], abs(Q.net(w, i) - p[f'Net{ys[i][:4]}_{ys[i + 4][-2:]}'] * 1e6)); n[1] += 1
    print(f'published layer, {n[0]} years and {n[1]} nets of 114 watersheds: largest difference, um: change {worst[0]:.2f}, well depth {worst[1]:.1f}, net {worst[2]:.1f}')


def R6(x): return round(float(x) * 1e9)


def wells():
    cols = [f'{y}_{y + 1}' for y in range(2017, 2024)]; n = 0
    for _ in range(300):
        ds = [rng.randint(-10**6, 10**6) for _ in cols]; y = rng.choice([M, 0, 15000000, 20000000, 137000000]); known = rng.choice([0, 4999, 5000, 10000])
        g = gpd.GeoDataFrame({'uid': ['a'], **{c: [json.dumps({'DeltaG': x / 1000})] for c, x in zip(cols, ds)}}, geometry=[box(0, 0, 1, 1)])
        cache = pd.DataFrame({'weighted_avg_yeild': [np.nan if y == M else y / 1e9], 'yield_known_share': [known / 1e4]}, index=['a'])
        r = L._add_annual_well_depth(g, cols, None, aquifer_cache=cache).iloc[0]
        w = [Q.well(x, y, known) for x in ds]
        got = [json.loads(r[c])['WellDepth'] for c in cols] + [r[f'Net{2017 + i}_{22 + i}'] for i in range(3)]
        for a, b in zip(got, w + [Q.net(w, i) for i in range(3)]):
            missing = a is None or a != a; assert missing == (b == M); n += 1
            assert missing or abs(a * 1e6 - b) <= 3
    print(f'well depth and net: {n} figures agree')


if __name__ == '__main__':
    archives(); rain_means(); wells(); published(); et()
