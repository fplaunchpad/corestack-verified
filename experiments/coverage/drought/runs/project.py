"""Loads CoRE Stack's drought code from the checkout, with stand-ins for what is not installed here.

`local(name)` gives a module of computing/drought/local. Libraries that are missing are replaced by empty
modules, so only functions that do not need them can run. `inner(names)` gives functions that are nested in the
Earth Engine code, run on a small stand-in for Earth Engine: one number for each day in place of an image, and
flat shapes in degrees. It is our reading of Earth Engine, not a check of it."""
import ast, datetime as dt, importlib, pathlib, sys, types
import numpy as np
sys.dont_write_bytecode = True
root = pathlib.Path(__file__).resolve().parents[4]
checkout = root / '.tools/core-stack-backend'


def nearest_cell(blank, return_indices=True):
    """In place of scipy where it is not installed: distances to the nearest False, ties to the first in the order of rows."""
    r, c = np.nonzero(~blank); a, b = np.indices(blank.shape)
    k = ((a[..., None] - r) ** 2 + (b[..., None] - c) ** 2).argmin(-1)
    return None, np.stack([r[k], c[k]])


def _install():
    def fake(name, **content):
        try: importlib.import_module(name)
        except ImportError:
            m = types.ModuleType(name); m.__path__ = []
            for k, v in content.items(): setattr(m, k, v)
            sys.modules[name] = m
            if '.' in name: setattr(sys.modules[name.rsplit('.', 1)[0]], name.rsplit('.', 1)[1], m)
    for n, content in (('scipy', {}), ('scipy.ndimage', dict(distance_transform_edt=nearest_cell, uniform_filter=None)),
                       ('scipy.special', dict(gammainc=None, ndtri=None)), ('scipy.sparse', {}), ('fiona', {}), ('rasterio', {}),
                       ('rasterio.features', dict(geometry_mask=None, rasterize=None)), ('rasterio.transform', dict(Affine=None)),
                       ('rasterio.windows', dict(Window=None, transform=None)), ('rasterio.crs', dict(CRS=types.SimpleNamespace(from_proj4=lambda s: None, from_wkt=lambda s: None))),
                       ('rasterio.errors', dict(NotGeoreferencedWarning=Warning)),
                       ('rasterio.warp', dict(Resampling=None, calculate_default_transform=None, reproject=None)),
                       ('requests', {}), ('requests.adapters', dict(HTTPAdapter=object)), ('urllib3', {}), ('urllib3.util', {}), ('urllib3.util.retry', dict(Retry=object))):
        fake(n, **content)
    if not hasattr(sys.modules['requests'], 'Session'): sys.modules['requests'].Session = object
    for name, path in (('computing', 'computing'), ('computing.drought', 'computing/drought'), ('computing.drought.local', 'computing/drought/local')):
        m = types.ModuleType(name); m.__path__ = [str(checkout / path)]; sys.modules[name] = m
    m = types.ModuleType('computing.config_loader'); sys.modules[m.__name__] = m
    for n in ('DATA_DIR', 'LULC_BASE_DIR'): setattr(m, n, pathlib.Path('/nowhere'))
    m.LULC_VERSION = 'v4'


_install()


def local(name): return importlib.import_module('computing.drought.local.' + name)


def script():
    """The older script for the causes, with what it imports from Django and the libraries left out."""
    for n in ('matplotlib', 'matplotlib.ticker', 'geojson', 'ee', 'gee_computing', 'gee_computing.models', 'nrm_app', 'nrm_app.celery', 'utilities', 'utilities.gee_utils',
              'utilities.constants', 'computing.utils', 'computing.local_compute_helper'):
        if n not in sys.modules: sys.modules[n] = types.ModuleType(n); sys.modules[n].__path__ = []
    sys.modules['matplotlib'].ticker = sys.modules['matplotlib.ticker']
    sys.modules['nrm_app.celery'].app = types.SimpleNamespace(task=lambda **k: lambda f: f)
    sys.modules['gee_computing.models'].GEEAccount = None
    sys.modules['computing.config_loader'].LOCAL_DROUGHT_CAUSALITY_OUTPUT = None
    for m, names in (('computing.local_compute_helper', ['build_output_vector_path']), ('computing.utils', ['push_shape_to_geoserver', 'save_layer_info_to_db', 'update_layer_sync_status']),
                     ('utilities.gee_utils', ['ee_initialize', 'valid_gee_text', 'get_gee_asset_path']), ('utilities.constants', ['GEE_HELPER_PATH', 'GEE_PATHS'])):
        for n in names: setattr(sys.modules[m], n, None)
    return importlib.import_module('computing.drought.drought_causality')


# ---- the stand-in for Earth Engine

def v(x): return x.v if isinstance(x, Num) else x


class Num:
    def __init__(self, x): self.v = v(x)
    add = lambda s, o: Num(s.v + v(o)); subtract = lambda s, o: Num(s.v - v(o)); multiply = lambda s, o: Num(s.v * v(o))
    divide = lambda s, o: Num(s.v / v(o)); gte = lambda s, o: Num(int(s.v >= v(o))); gt = lambda s, o: Num(int(s.v > v(o)))
    lte = lambda s, o: Num(int(s.v <= v(o))); lt = lambda s, o: Num(int(s.v < v(o))); eq = lambda s, o: Num(int(s.v == v(o)))
    format = lambda s: str(int(s.v))


class Arr:
    def __init__(self, x): self.a = [v(i) for i in (x.l if isinstance(x, Lst) else x)]
    def gt(self, o): return Arr([int(i > o) for i in self.a])
    def argmax(self): return Lst([Num(int(np.argmax(self.a)))])


class Lst:
    def __init__(self, x): self.l = list(x.l if isinstance(x, Lst) else x)
    @staticmethod
    def sequence(a, b, step=1):
        a, b = v(a), v(b); return Lst([Num(a + i * step) for i in range(int((b - a) // step) + 1)])
    def zip(self, o): return Lst([Lst(p) for p in zip(self.l, o.l)])
    def map(self, f): return Lst([f(x) for x in self.l])
    def get(self, i): return self.l[int(v(i))]
    def slice(self, a, b=None): return Lst(self.l[a:b])
    def size(self): return Num(len(self.l))
    def filter(self, f): return Lst([x for x in self.l if f(v(x))])
    def reduce(self, f): return Num(f([v(x) for x in self.l]))
    def iterate(self, f, first):
        for x in self.l: first = f(x, first)
        return first
    def add(self, x): return Lst(self.l + [x])


class Date:
    def __init__(self, d): self.d = d.d if isinstance(d, Date) else d
    @staticmethod
    def fromYMD(y, m, d): return Date(dt.date(int(v(y)), m, d))
    def advance(self, n, unit): return Date(self.d + dt.timedelta(days=int(v(n))))


class Feature:
    def __init__(self, x=None): self.g, self.p = (x.g, dict(x.p)) if isinstance(x, Feature) else (x, {})
    def set(self, k, x): r = Feature(self); r.p[k] = x; return r
    def get(self, k): return self.p.get(k)
    def geometry(self): return Shape(self.g)


class Shape:
    def __init__(self, g): self.g = g.g if isinstance(g, Shape) else g
    @staticmethod
    def Polygon(rings, *a):
        import shapely; return Shape(shapely.Polygon(rings[0]))
    def intersection(self, o, margin): return Shape(self.g.intersection(o.g))
    def area(self): return Num(self.g.area)


class Day:
    """An image: one number for a day."""
    def __init__(self, x, day=None): self.x, self.day, self.p = x, day, {}
    def set(self, p): self.p = p; return self
    def reduceRegion(self, *a): return types.SimpleNamespace(get=lambda band: Num(self.x))


class Days:
    def __init__(self, l): self.l = list(l.l if isinstance(l, (Days, Lst)) else l)
    fromImages = staticmethod(lambda l: Days(l))
    def filterDate(self, a, b): return Days([i for i in self.l if a.d <= i.day < b.d])
    def filter(self, f): return Days([i for i in self.l if f(i)])
    def map(self, f): return Days([f(i) for i in self.l])
    def sum(self): return Day(sum(i.x for i in self.l))
    def aggregate_array(self, k): return Lst([i.get(k) for i in self.l])


def percentile(p, rank):
    """`line`: between the two neighbours. `step`: the lowest value with p percent at or below it. Which one Earth Engine takes we do not know."""
    return lambda x: float(np.percentile(np.array(x, float), p, method='linear' if rank == 'line' else 'inverted_cdf'))


def stand_in(rank='line'):
    ee = types.ModuleType('ee')
    ee.Number, ee.List, ee.Array, ee.Date, ee.Feature, ee.ImageCollection = Num, Lst, Arr, Date, Feature, Days
    ee.Geometry = Shape; ee.FeatureCollection = Days; ee.ErrorMargin = lambda x: None
    ee.Dictionary = lambda d: types.SimpleNamespace(get=lambda k: d[k])
    ee.Reducer = types.SimpleNamespace(sum=lambda: sum, percentile=lambda p: percentile(p[0], rank))
    ee.Filter = types.SimpleNamespace(calendarRange=lambda a, b, f: lambda i: v(a) <= i.day.timetuple().tm_yday <= v(b),
        eq=lambda k, x: lambda i: i == v(x), gte=lambda k, x: lambda i: i >= v(x))
    ee.Algorithms = types.SimpleNamespace(If=lambda c, a, b: a if v(c) else b)
    ee.String = lambda s: s if isinstance(s, Text) else Text(s)
    ee.String.encodeJSON = lambda l: Text(str([v(x) for x in l.l]))
    return ee


class Text:
    def __init__(self, s): self.s = s
    def decodeJSON(self): return Lst([Num(int(x)) for x in self.s.strip('[]').split(',') if x.strip()])


def inner(names, **context):
    """Functions nested in the Earth Engine code, by name, with the names that they use from around them."""
    tree = ast.parse((checkout / 'computing/drought/generate_layers.py').read_text())
    for n in ast.walk(tree):
        if isinstance(n, ast.FunctionDef) and n.name in names: exec(compile(ast.Module([n], []), 'generate_layers.py', 'exec'), context)
    return [context[n] for n in names]
