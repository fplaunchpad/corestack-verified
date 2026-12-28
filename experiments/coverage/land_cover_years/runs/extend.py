"""One year more: what happens to maps that are there already. The tasks run with the stand-in for Earth Engine."""
import datetime, itertools, types, contextlib, io, sys
import numpy as np, project as P, rule as R
# --- v3 of a river basin: 2017-2022 first, then 2017-2023
h = list(itertools.product((1, 2, 6, 7, 8, 12), repeat=7)); y = np.array(h).T; c = np.random.default_rng(3).integers(8, 12, y.shape)
first, span = P.v3_code('basin', y[:6], c[:6]); first = dict(first)
second, _ = P.v3_code('basin', y, c, kept=first); print('second run exports', len(second), 'map(s):', *second)
kept = np.stack([{**first, **second}[f'v3/7_x_{span(i)}'].a for i in range(7)]); fresh = P.v3_years('basin', y, c)
d = kept != fresh; print('histories', len(h), 'whose stored maps differ from one run over all years', int(d.any(0).sum()), 'by year', d.sum(1).tolist())
for want in ((8, 8, 8, 8, 8, 12, 8), (6, 6, 6, 6, 6, 1, 6)):
    i = h.index(want); print('  ', want, 'stored', kept[:, i].tolist(), 'in one run', fresh[:, i].tolist())
# --- clipping v4 to a tehsil after the all-India maps have got later years
def clip_module():
    P.load('tehsil_level/lulc_v3.py')
    g = sys.modules['utilities.gee_utils']; g.__getattr__ = lambda n: P.Any(); u = sys.modules['utilities.constants']; u.PAN_INDIA_LULC_V4_DATASET = 'v4/'; u.__getattr__ = lambda n: P.Any()
    k = sys.modules['computing.utils']; k.__getattr__ = lambda n: P.Any()
    k.get_layer_object = lambda *a, **q: DB[0]; k.save_layer_info_to_db = lambda *a, **q: DB.__setitem__(0, types.SimpleNamespace(misc=q['misc'])) or 1
    s = P.importlib.util.spec_from_file_location('clip', P.LULC / 'clip_lulc.py'); m = P.importlib.util.module_from_spec(s); s.loader.exec_module(m)
    m.get_layer_object, m.save_layer_info_to_db = k.get_layer_object, k.save_layer_info_to_db
    m.time = types.SimpleNamespace(sleep=lambda *_: None); return m
A = P.STATE; DB = [None]
P.ee.data = types.SimpleNamespace(copyAsset=lambda a, b: A['assets'].__setitem__(b, A['assets'][a]), deleteAsset=lambda a: A['assets'].pop(a))
def india(last, y):
    o, _ = R.history(y[:last - 2016], [8] * (last - 2016)); return {f'v4/{2017+i}_{2018+i}': P.Image(np.array([v])) for i, v in enumerate(o)}
y = [6, 6, 6, 6, 6, 7, 6, 6]
m = clip_module()
def clip(last):
    with contextlib.redirect_stdout(io.StringIO()): m.clip_lulc(None, 's', 'd', 't', 2017, last, 'a')
    return [int(next(v for k, v in A['assets'].items() if k.endswith(f'{q}-07-01_{q+1}-06-30_LULCmap_10m')).a[0]) for q in range(2017, last + 1)]
for steps in ((2022, 2023, 2024), (2022, 2024)):
    DB[0] = None; A.clear(); A.update(assets={}, out={}, shape=(1,)); print('raw', y, 'tehsil asked up to', steps)
    for last in steps:
        A['assets'].update(india(last, y)); got = clip(last); print('   up to', last, 'all India', [int(A['assets'][f'v4/{q}_{q+1}'].a[0]) for q in range(2017, last + 1)], 'tehsil', got)
