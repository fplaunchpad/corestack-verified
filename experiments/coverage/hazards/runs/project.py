"""Runs CoRE Stack's hazard code from the checkout on a stand-in for Earth Engine.

It adds to the stand-in of ../../evapotranspiration/runs. An asset that the code writes is kept in memory under its name.
Where Earth Engine decides (masks in `where`, division by 0, population standard deviation), this is our reading of its documentation.
"""
import importlib
import re
import sys
import types
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[4]
CO = ROOT / '.tools/core-stack-backend'
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'evapotranspiration/runs'))
import stand_in as s
from stand_in import DATA, Date, Image, ImageCollection, List, String, Value, plain

one = lambda f: lambda self: self.each(f)
Image.And = lambda a, b: a.two(b, lambda v, w: (v != 0) & (w != 0))
Image.Or = lambda a, b: a.two(b, lambda v, w: (v != 0) | (w != 0))
Image.Not, Image.abs, Image.signum = one(lambda v: v == 0), one(np.abs), one(np.sign)
Image.tanh, Image.floor = one(np.tanh), one(np.floor)
Image.byte = Image.toInt16 = Image.toFloat = lambda self: self
Image.copyProperties = lambda self, o, names=None: self.new(self.b)
Image.addBands = lambda self, o: self.new({**self.b, **o.b})
mask_of = Image.mask
Image.mask = lambda self, o=None: mask_of(self) if o is None else self.updateMask(o)


def where(a, test, value):
    """Where test is not 0 and has data, and value has data, take value. The mask stays."""
    value = value if isinstance(value, Image) else Image.constant(value)
    (t, tm), (w, wm) = next(iter(test.b.values())), next(iter(value.b.values()))
    r = {}
    for n, (v, m) in a.b.items():
        v, m, t2, tm2, w2, wm2 = np.broadcast_arrays(v, m, t, tm, w, wm)
        r[n] = (np.where((t2 != 0) & tm2 & wm2, w2, v), m)
    return a.new(r)


def difference(a, names):
    (n, x), (r, y) = a.b[names[0]], a.b[names[1]]
    ok = (n >= 0) & (r >= 0) & (n + r != 0)
    return a.new({'nd': (np.where(ok, (n - r) / np.where(n + r == 0, 1, n + r), 0), x & y & ok)})


def select(a, names):
    names = [names] if isinstance(names, (str, String, int)) else plain(names)
    gone = (np.array(0.0), np.array(False))             # a band that a condition does not reach
    return a.new({str(plain(n)): a.b.get(str(plain(n)), gone) for n in names})


def bands(a, reducer):
    v = np.ma.stack([np.ma.array(np.broadcast_to(x, s.SHAPE), mask=~np.broadcast_to(m, s.SHAPE)) for x, m in a.b.values()])
    r = {'sum': v.sum, 'max': v.max}[reducer](0)
    return Image({reducer: (np.ma.filled(r, 0.0), ~np.ma.getmaskarray(r))})


Image.where, Image.normalizedDifference, Image.select, Image.reduce = where, difference, select, bands
constant = Image.constant
Image.constant = staticmethod(lambda c: constant([float(plain(x)) for x in c] if isinstance(c, list) else float(plain(c))))
old = Image.__init__


def new(self, x=None):
    if x is None: self.b, self.p = {'constant': (np.array(0.0), np.array(False))}, {}
    elif isinstance(x, (int, float, Value)): old(self, Image.constant(float(plain(x))))
    else: old(self, x)


Image.__init__ = new


def list_of(self, x): self.i = list(DATA.get(x, [])) if isinstance(x, str) else list(x.i if isinstance(x, ImageCollection) else plain(x))


ImageCollection.__init__ = list_of
ImageCollection.median = lambda self: self.reduce_(lambda v: np.ma.median(v, 0))
ImageCollection.sort = lambda self, k, up=True: ImageCollection(sorted(self.i, key=lambda i: i.p[k], reverse=not up))
ImageCollection.mosaic = lambda self: Image.cat(self.i)
ImageCollection.first = lambda self: self.i[0] if self.i else None


def reduce_images(self, reducer):
    if reducer == 'std': return self.reduce_(lambda v: v.std(0))
    f = lambda v: np.ma.masked_invalid(np.nanpercentile(v.astype(float).filled(np.nan), reducer, axis=0))
    return self.reduce_(f)


def iterate(self, f, state):
    for i in (self.i if isinstance(self, ImageCollection) else self.v): state = f(i, state)
    return state


def mode(self):
    if not self.i: return Image()
    return self.reduce_(lambda v: v.mean(0))             # enough where all images of a year agree


ImageCollection.reduce, ImageCollection.iterate, ImageCollection.mode, List.iterate = reduce_images, iterate, mode, iterate
List.get = lambda self, i: self.v[i]
List.remove = lambda self, x: List([i for i in self.v if str(plain(i)) != x])
List.sequence = staticmethod(lambda a, b: List([Value(i) for i in range(int(plain(a)), int(plain(b)) + 1)]))
List.getInfo = lambda self: [plain(i) for i in self.v]
for name, f in dict(lte=lambda a, b: int(a <= b), gte=lambda a, b: int(a >= b), lt=lambda a, b: int(a < b), multiply=lambda a, b: a * b,
                    divide=lambda a, b: a / b, max=max).items():
    setattr(Value, name, lambda self, o, f=f: Value(f(self.v, plain(o))))
Value.toInt = lambda self: Value(int(self.v))
Date.fromYMD = staticmethod(lambda y, m, d: Date(f'{int(plain(y)):04d}-{m:02d}-{d:02d}'))


class Areas:
    def __init__(self, *a): pass
    def filter(self, f): return self
    def geometry(self): return self


ee = types.ModuleType('ee')
for c in (Image, ImageCollection, Date, List, String): setattr(ee, c.__name__, c)
ee.Number, ee.FeatureCollection = Value, Areas
ee.Filter = types.SimpleNamespace(
    eq=lambda k, v: lambda i: i.p[k] == plain(v), neq=lambda k, v: lambda i: i.p[k] != plain(v),
    gte=lambda k, v: lambda i: i.p[k] >= plain(v), lte=lambda k, v: lambda i: i.p[k] <= plain(v),
    inList=lambda k, v: lambda i: i.p[k] in [plain(x) for x in plain(v)], And=lambda *f: lambda i: all(g(i) for g in f))
ee.Algorithms = types.SimpleNamespace(If=lambda c, a, b: a if (c is not None if isinstance(c, Image) or c is None else plain(c)) else b)
ee.Reducer = types.SimpleNamespace(stdDev=lambda: 'std', percentile=lambda p: p[0], sum=lambda: 'sum', max=lambda: 'max', mean=lambda: 'mean')
ee.Projection = object
sys.modules['ee'] = ee


def export(image, name, asset, scale=None, region=None):
    DATA[asset] = image
    return None


text = (CO / 'utilities/constants.py').read_text()
constants = types.ModuleType('utilities.constants')
for name in re.findall(r'^([A-Z0-9_]+) = \(?\s*"', text, re.M): setattr(constants, name, re.search(rf'^{name} = \(?\s*"([^"]*)"', text, re.M).group(1))
helpers = types.ModuleType('utilities.gee_utils')
helpers.export_raster_asset_to_gee, helpers.ee_initialize, helpers.is_gee_asset_exists = export, lambda *a: None, lambda x: x in DATA
sys.modules['utilities'] = types.ModuleType('utilities')
sys.modules.update({'utilities.constants': constants, 'utilities.gee_utils': helpers})
for name in ('computing', 'computing.hazards', 'computing.hazards.rainfall_sensitivity', 'computing.hazards.forestfire_sensitivity',
             'computing.hazards.high_wind_sensitivity', 'computing.hazards.drought_sensitivity', 'computing.hazards.generate_spei', 'computing.forest_fire'):
    m = types.ModuleType(name); m.__path__ = [str(CO / name.replace('.', '/'))]; sys.modules[name] = m
load = importlib.import_module
H = 'computing.hazards.'
mask = load(H + 'hybrid_tree_mask')
rain_index, rain = load(H + 'rainfall_sensitivity.export_rainfall_index'), load(H + 'rainfall_sensitivity.rainfall_resistance_resilience')
fire_index, fire = load(H + 'forestfire_sensitivity.export_fire_index'), load(H + 'forestfire_sensitivity.forest_fire_resistance_resilience')
wind, drought = load(H + 'high_wind_sensitivity.highwind_resistance_resilience'), load(H + 'drought_sensitivity.drought_resistance_resilience')
fire_images = load('computing.forest_fire.forest_fire_utils')
RUN = dict(rain=(rain.generate_rainfall_resilience, rain.classify_rainfall_metrics), fire=(fire.forest_fire_sensitivity, fire.classify_fire_metrics),
           wind=(wind.high_wind_sensitivity, wind.classify_wind_metrics), drought=(drought.generate_drought_resistance, drought.classify_drought_metrics))
FIRE = constants.FIRE_INDEX_OUTPUT_GEE_PATH + '/fire_index_FRP30_AEZ_1'
RAIN = constants.RAIN_INDEX_OUTPUT_GEE_PATH + '/rain_index_AEZ_1'
WIND = constants.WIND_INDEX_OUTPUT_GEE_PATH + '/wind_index_AEZ_1'
TREES = constants.HYBRID_TREE_MASK_GEE_PATH


def reset(pixels):
    DATA.clear(); s.SHAPE = (pixels,)


def on(image, year, month, day):
    image.p['system:time_start'] = Date(f'{year}-{month:02d}-{day:02d}').millis().v
    return image


def scene(k, clear, year, month, day):
    """A Landsat 7 scene with the kNDVI k where clear."""
    nd = np.sqrt(np.arctanh(np.asarray(k, float)))
    dn = lambda v: (np.broadcast_to(np.array(v, float), s.SHAPE) + 0.2) / 0.0000275, np.broadcast_to(np.array(clear, bool), s.SHAPE)
    v = {b: dn[0](0.1) for b in ('SR_B1', 'SR_B2', 'SR_B5', 'SR_B7')}
    v['SR_B3'], v['SR_B4'] = dn[0](0.2 * (1 - nd)), dn[0](0.2 * (1 + nd))
    image = Image({b: (x, np.ones(s.SHAPE, bool)) for b, x in v.items()})
    image.b['QA_PIXEL'] = (np.where(dn[1], 0, 8), np.ones(s.SHAPE, bool))
    DATA.setdefault('LANDSAT/LE07/C02/T1_L2', []).append(on(image, year, month, day))


def trees(glc, dw, sat, end):
    """glc by calendar year from 2003, dw from 2015 and sat from 2017 by agricultural year: 1 where trees."""
    DATA['projects/sat-io/open-datasets/GLC-FCS30D/annual'] = [Image.cat([Image.of(f'b{y - 1999}', np.where(v, 61, 10)) for y, v in glc.items()])]
    DATA['GOOGLE/DYNAMICWORLD/V1'] = [on(Image.of('label', np.where(v, 1, 4)), y, 11, 5) for y, v in dw.items()]
    for y, v in sat.items(): DATA[f'{constants.PAN_INDIA_LULC_V4_DATASET}{y}_{y + 1}'] = Image.of('predicted_label', np.where(v, 6, 8))
    return mask.generate_hybrid_tree_mask(1, end_year=end)[1]


def period(start, stop, end):
    """The forest period as given."""
    DATA[f'{TREES}1_2004_{end}'] = Image.cat([Image.of('length', np.where(np.array(stop) > 0, np.array(stop) - start + 1, 0)), Image.of('start_year', start), Image.of('end_year', stop)])


def band(image, name):
    v, m = image.b[name]
    return np.broadcast_to(v, s.SHAPE), np.broadcast_to(m, s.SHAPE)


def score(hazard, end):
    """The yearly image and the image of mean classes."""
    make, classify = RUN[hazard]
    yearly = make(1, start_year=2004, end_year=end)[1]
    before = set(DATA)
    classify(1, start_year=2004, end_year=end)
    return DATA[yearly], DATA[(set(DATA) - before).pop()]
