"""CoRE Stack's own functions, loaded from the checkout. Earth Engine is replaced by arrays: only the
operations on classes that the land cover code uses, with the rule that `where` leaves a pixel alone when it, the test or the
value is masked. Images that satellites or classifiers give are put in by the caller."""
import contextlib, importlib.util, io, pathlib, sys, types
from datetime import datetime
import numpy as np
ROOT = pathlib.Path(__file__).resolve().parents[4]
CHECKOUT = ROOT / '.tools/core-stack-backend'
LULC = CHECKOUT / 'computing/lulc'
sys.dont_write_bytecode = True


class Image:
    def __init__(s, a, m=None):
        if isinstance(a, str): a, m = STATE['assets'][a].a, STATE['assets'][a].m
        s.a = np.asarray(a); s.m = np.ones(s.a.shape, bool) if m is None else m
    @staticmethod
    def constant(c): return Image(np.full(STATE['shape'], c))
    def _two(s, o, f):
        o = o if isinstance(o, Image) else Image(np.asarray(o))
        return Image(f(s.a, o.a).astype(int), s.m & o.m)
    def eq(s, o): return s._two(o, np.equal)
    def neq(s, o): return s._two(o, np.not_equal)
    def gte(s, o): return s._two(o, np.greater_equal)
    def lte(s, o): return s._two(o, np.less_equal)
    def And(s, o): return s._two(o, lambda a, b: (a != 0) & (b != 0))
    def Or(s, o): return s._two(o, lambda a, b: (a != 0) | (b != 0))
    def add(s, o): return s._two(o, np.add)
    def where(s, t, v):
        v = v if isinstance(v, Image) else Image(np.asarray(v))
        return Image(np.where(s.m & t.m & v.m & (t.a != 0), v.a, s.a), s.m)
    def remap(s, a, b, other, band):
        out = np.full(s.a.shape, other)
        for x, y in zip(a, b): out[s.a == x] = y
        return Image(out, s.m)
    def same(s, *_): return s
    clip = select = rename = same
    def geometry(s): return None


class Any:
    def __getattr__(s, n): return Any()
    def __call__(s, *a, **k): return Any()
    def __add__(s, o): return 'x' + o
    def __radd__(s, o): return o + 'x'


STATE = {}
class Collection:
    def __init__(s, x): s.x = x
    def filterBounds(s, *_): return s
    filterDate = select = filterBounds
    def mode(s):
        if isinstance(s.x, str): return STATE['usual'][STATE['year']]
        v = np.stack([i.a for i in s.x]); n = np.stack([(v == c).sum(0) for c in range(14)])
        return Image(n.argmax(0))


def to_asset(image, assetId, **_):
    def start(): STATE['out'][assetId] = image; STATE['assets'][assetId] = image
    return types.SimpleNamespace(start=start, status=lambda: {'id': 'x'})


def module(name, **k):
    m = types.ModuleType(name); m.__dict__.update(k); sys.modules[name] = m; return m


ee = module('ee', Image=Image, ImageCollection=Collection, FeatureCollection=lambda *_: Any(), Filter=Any(),
            Feature=Any(), Date=Any(), batch=types.SimpleNamespace(Export=types.SimpleNamespace(image=types.SimpleNamespace(toAsset=to_asset))))
class App:
    def task(s, **_): return lambda f: f
gee = dict(ee_initialize=lambda *a, **k: None, valid_gee_text=str, get_gee_asset_path=lambda *a: 'gee/',
           is_gee_asset_exists=lambda a: a in STATE['assets'], check_task_status=lambda t: t, make_asset_public=lambda *a: None,
           sync_raster_to_gcs=lambda *a: 'x', sync_raster_gcs_to_geoserver=lambda *a: True,
           export_raster_asset_to_gee=lambda image, description, asset_id, **k: to_asset(image, asset_id).start())
def year(d): return int(str(d)[:4])
def given(name):
    def f(*a):
        y = [x for x in a if isinstance(x, str)][0]; STATE['year'] = year(y); return STATE[name][year(y)]
    return f


def load(path, fake=True):
    for n in ('computing', 'computing.lulc', 'computing.lulc.utils', 'nrm_app', 'utilities'): module(n, __path__=[])
    module('nrm_app.celery', app=App()); module('utilities.gee_utils', **gee)
    module('utilities.constants', CGWB_BASIN='b', LULC_V3_OUTPUT_ASSET_PATH='v3/', LULC_V2_RIVER_BASIN_OUTPUT_PATH='v2/', CRS_4326='x',
           GEE_DATASET_PATH='d', LAND_COVER_CLASSIFICATION_10_METER='dw')
    module('computing.utils', update_layer_sync_status=lambda **k: None, save_layer_info_to_db=lambda *a, **k: 1)
    common = dict(ee=ee, datetime=datetime)
    module('computing.lulc.utils.cropping_frequency', get_cropping_frequency=given('crop'), **common)
    module('computing.lulc.utils.built_up', get_builtup_prediction=given('built'), **common)
    module('computing.lulc.utils.water_body', get_water_prediction=given('water'), **common)
    module('computing.lulc.utils.cropland', get_cropland_prediction=given('plant'), **common)
    s = importlib.util.spec_from_file_location('misc', LULC / 'misc.py'); misc = importlib.util.module_from_spec(s); s.loader.exec_module(misc)
    if fake: misc.get_barrenland_prediction = given('bare')
    def clean(roi, img, a, b):
        STATE['year'] = year(a); return shrub(roi, img, a, b)
    shrub = misc.dw_based_shrub_cleaning; misc.dw_based_shrub_cleaning = clean
    sys.modules['computing.lulc.misc'] = misc
    s = importlib.util.spec_from_file_location('m' + path.replace('/', '_')[:-3], LULC / path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
    return m


def run(f, *a, **state):
    """Run a task with the given images; the exported arrays by name."""
    STATE.clear(); STATE.update(assets={}, out={}, **state)
    with contextlib.redirect_stdout(io.StringIO()): f(None, *a)
    return STATE['out']


V3 = {'tehsil': ('tehsil_level/lulc_v3.py', 'generate_lulc_v3_tehsil'), 'basin': ('river_basin_lulc/lulc_v3_river_basin_using_v2.py', 'lulc_river_basin_v3'),
      'old': ('utils/temporal_correction.py', 'lulc_temporal_correction')}


def v3_code(which, y, crop, kept=None):
    """y, crop: years x pixels, from 2017; y -1 and crop 0 are masked. kept: assets that are already there."""
    path, name = V3[which]; f = getattr(load(path), name); n = len(y)
    span = lambda i: f'{2017 + i}-07-01_{2018 + i}-06-30_LULCmap_10m'
    pre = {'tehsil': 'gee/d_t_', 'basin': 'v2/7_x_', 'old': 'gee/d_t_'}[which]
    assets = {f'{pre}{span(i)}_v2': Image(y[i], y[i] >= 0) for i in range(n)}
    STATE.clear(); STATE.update(assets={**assets, **(kept or {})}, out={}, shape=y[0].shape, crop={2017 + i: Image(crop[i], crop[i] > 0) for i in range(n)})
    # A string comparison of dates gives one year more than end_year - start_year.
    args = {'tehsil': ('s', 'd', 't', 2017, 2016 + n, 'a'), 'basin': (7, 2017, 2016 + n, 'a'), 'old': ('s', 'd', 't', 2017, 2016 + n)}[which]
    with contextlib.redirect_stdout(io.StringIO()): f(None, *args)
    return STATE['out'], span


def v3_years(which, y, crop):
    out, span = v3_code(which, y, crop)
    return np.stack([next(v.a for k, v in out.items() if k.endswith(span(i))) for i in range(len(y))])


def v4():
    s = importlib.util.spec_from_file_location('rules4', LULC / 'v4/temporal_correction/rules.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m


def runner():
    p = LULC / 'v4/temporal_correction'; module('v4tc', __path__=[str(p)])
    s = importlib.util.spec_from_file_location('v4tc.rules', p / 'rules.py'); r = importlib.util.module_from_spec(s); sys.modules['v4tc.rules'] = r; s.loader.exec_module(r)
    s = importlib.util.spec_from_file_location('v4tc.runner', p / 'runner.py'); m = importlib.util.module_from_spec(s); sys.modules['v4tc.runner'] = m; s.loader.exec_module(m); return m
