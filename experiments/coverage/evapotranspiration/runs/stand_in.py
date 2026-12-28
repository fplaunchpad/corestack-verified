"""A small stand-in for Earth Engine on numpy arrays, enough to run CoRE Stack's 30 m code.

An image is a set of bands, each with values in float64 and a mask. float() rounds to float32.
Division by 0 gives 0, as the documentation of Earth Engine says. All images share one grid, so
moving to another grid does nothing. It is our reading of Earth Engine, not a check of it.
"""
import calendar
import datetime as dt
import sys
import types

import numpy as np

DATA = {}   # collection or asset id -> list of images, or one image


def plain(x):
    return x.v if isinstance(x, Value) else x


class Value:
    def __init__(self, v): self.v = plain(v)
    def add(self, o): return Value(self.v + plain(o))
    def subtract(self, o): return Value(self.v - plain(o))
    def eq(self, o): return Value(int(self.v == plain(o)))
    def gt(self, o): return Value(int(self.v > plain(o)))
    def format(self, f): return String(f % int(self.v))


class String(Value):
    def cat(self, o): return String(str(self.v) + str(plain(o)))
    def split(self, s): return List([String(x) for x in str(self.v).split(s)])


class List(Value):
    def __init__(self, v): self.v = list(plain(v))
    @staticmethod
    def sequence(a, b): return List([Value(i) for i in range(a, b + 1)])
    def map(self, f): return List([f(x if isinstance(x, Value) else String(x) if isinstance(x, str) else x) for x in self.v])
    def slice(self, a): return List(self.v[a:])
    def join(self, s): return String(s.join(str(plain(x)) for x in self.v))
    def contains(self, x): return Value(plain(x) in [plain(y) for y in self.v])


class Date:
    def __init__(self, v):
        v = plain(v)
        if isinstance(v, Date): self.d = v.d
        elif isinstance(v, str): self.d = dt.datetime.fromisoformat(v)
        else: self.d = dt.datetime(1970, 1, 1) + dt.timedelta(milliseconds=v)
    @staticmethod
    def fromYMD(y, m, d): return Date(f'{y:04d}-{m:02d}-{d:02d}')
    def advance(self, n, unit):
        n = int(plain(n))
        if unit == 'month':
            k = self.d.year * 12 + self.d.month - 1 + n
            y, m = k // 12, k % 12 + 1
            r = self.d.replace(year=y, month=m, day=min(self.d.day, calendar.monthrange(y, m)[1]))
        else:
            r = self.d + dt.timedelta(**{unit + 's': n})
        return Date((r - dt.datetime(1970, 1, 1)).total_seconds() * 1000)
    def millis(self): return Value((self.d - dt.datetime(1970, 1, 1)).total_seconds() * 1000)
    def get(self, u): return Value(getattr(self.d, u))


class Image:
    def __init__(self, x):
        if isinstance(x, Image): self.b, self.p = dict(x.b), dict(x.p)
        elif isinstance(x, str):
            i = DATA[x]; self.b, self.p = dict(i.b), dict(i.p)
        else: self.b, self.p = x, {}
    @staticmethod
    def of(name, values, mask=None):
        v = np.array(values, float)
        return Image({name: (v, np.ones(v.shape, bool) if mask is None else np.array(mask, bool))})
    @staticmethod
    def constant(c):
        c = c if isinstance(c, list) else [c]
        return Image({'constant' if len(c) == 1 else f'constant_{i}': (np.array(float(x)), np.array(True)) for i, x in enumerate(c)})
    @staticmethod
    def cat(images):
        r = Image({})
        for i in images: r.b.update(i.b)
        return r
    def new(self, b):
        r = Image(b); r.p = dict(self.p); return r
    def each(self, f): return self.new({k: (np.asarray(f(v), float), m) for k, (v, m) in self.b.items()})
    def two(self, o, f):
        if not isinstance(o, Image): o = Image.constant(o)
        names, others = list(self.b), list(o.b)
        if len(others) == 1: others *= len(names)
        r = {}
        for n, q in zip(names, others):
            (v, m), (w, k) = self.b[n], o.b[q]
            v, w, m, k = np.broadcast_arrays(v, w, m, k)
            r[n] = (np.asarray(f(v, w), float), m & k)
        return self.new(r)
    def add(self, o): return self.two(o, np.add)
    def subtract(self, o): return self.two(o, np.subtract)
    def multiply(self, o): return self.two(o, np.multiply)
    def divide(self, o): return self.two(o, lambda a, b: np.where(b == 0, 0.0, a / np.where(b == 0, 1, b)))
    def max(self, o): return self.two(o, np.maximum)
    def pow(self, o): return self.two(o, np.power)
    def gt(self, o): return self.two(o, np.greater)
    def gte(self, o): return self.two(o, np.greater_equal)
    def lt(self, o): return self.two(o, np.less)
    def lte(self, o): return self.two(o, np.less_equal)
    def eq(self, o): return self.two(o, np.equal)
    def neq(self, o): return self.two(o, np.not_equal)
    def bitwiseAnd(self, o): return self.each(lambda v: v.astype(int) & int(o))
    def exp(self): return self.each(np.exp)
    def clamp(self, a, b): return self.each(lambda v: np.clip(v, a, b))
    def float(self): return self.each(lambda v: np.asarray(v).astype(np.float32))
    def cast(self, types_, names=None): return self.float()
    def mask(self): return self.new({k: (m.astype(float), np.ones(m.shape, bool)) for k, (v, m) in self.b.items()})
    def updateMask(self, o): return self.two(o, lambda a, b: a).new({k: (v, m & (w[0] != 0)) for (k, (v, m)), w in zip(self.two(o, lambda a, b: a).b.items(), self.two(o, lambda a, b: b).b.values())})
    def unmask(self, o=0):
        if not isinstance(o, Image): o = Image.constant(o)
        w, k = next(iter(o.b.values()))
        r = {}
        for n, (v, m) in self.b.items():
            v, m, x, y = np.broadcast_arrays(v, m, w, k)
            r[n] = (np.where(m, v, x), m | y)
        return self.new(r)
    def remap(self, a, b, defaultValue=None):
        t = dict(zip(a, b))
        return self.new({k: (np.vectorize(lambda x: float(t.get(int(x), defaultValue)))(v), m) for k, (v, m) in self.b.items()})
    def select(self, names):
        names = [names] if isinstance(names, str) else names
        return self.new({n: self.b[n] for n in names})
    def rename(self, names):
        names = plain(names)
        names = [names] if isinstance(names, str) else [plain(n) for n in names]
        assert len(names) == len(self.b), (names, list(self.b))
        return self.new(dict(zip(names, self.b.values())))
    def addBands(self, o): return Image.cat([self, o]) if not isinstance(o, list) else Image.cat([self] + o)
    def bandNames(self): return List([String(x) for x in self.b])
    def set(self, k, v): r = self.new(self.b); r.p[k] = plain(v); return r
    def get(self, k): return Value(self.p.get(k))
    def same(self, *a, **k): return self
    clip = setDefaultProjection = resample = reproject = same
    def projection(self): return None


class ImageCollection:
    def __init__(self, x): self.i = list(DATA.get(x, [])) if isinstance(x, str) else list(x.i if isinstance(x, ImageCollection) else x)
    @staticmethod
    def fromImages(x): return ImageCollection([Image(i) for i in (x.v if isinstance(x, List) else x)])
    def map(self, f): return ImageCollection([f(i) for i in self.i])
    def select(self, n): return self.map(lambda i: i.select(n))
    def filterBounds(self, r): return self
    def filterDate(self, a, b):
        a, b = Date(a).millis().v, Date(b).millis().v
        return ImageCollection([i for i in self.i if a <= i.p['system:time_start'] < b])
    def filter(self, f): return ImageCollection([i for i in self.i if f(i)])
    def sort(self, k): return ImageCollection(sorted(self.i, key=lambda i: i.p[k]))
    def merge(self, o): return ImageCollection(self.i + o.i)
    def size(self): return Value(len(self.i))
    def first(self): return self.i[0]
    def reduce_(self, f):
        r = {}
        for n in self.i[0].b:
            v = np.ma.stack([np.ma.array(np.broadcast_to(i.b[n][0], SHAPE), mask=~np.broadcast_to(i.b[n][1], SHAPE)) for i in self.i])
            s = f(v)
            r[n] = (np.ma.filled(s, 0.0).astype(float), ~np.ma.getmaskarray(s))
        return Image(r)
    def mean(self): return self.reduce_(lambda v: v.mean(0))
    def sum(self): return self.reduce_(lambda v: v.sum(0))
    def min(self): return self.reduce_(lambda v: v.min(0))
    def max(self): return self.reduce_(lambda v: v.max(0))
    def toBands(self): return Image.cat([i.rename([f'{k}_{n}' for n in i.b]) for k, i in enumerate(self.i)])


SHAPE = (1,)


def install(checkout):
    """Put the stand-in in place of `ee` and return the project's 30 m modules."""
    ee = types.ModuleType('ee')
    for c in (Image, ImageCollection, Date, List, String): setattr(ee, c.__name__, c)
    ee.Number = Value
    ee.Filter = types.SimpleNamespace(
        gte=lambda k, v: lambda i: i.p[k] >= plain(v), lte=lambda k, v: lambda i: i.p[k] <= plain(v),
        lt=lambda k, v: lambda i: i.p[k] < plain(v), eq=lambda k, v: lambda i: i.p[k] == plain(v))
    ee.Algorithms = types.SimpleNamespace(If=lambda c, a, b: a if plain(c) else b)
    ee.PixelType = types.SimpleNamespace(float=lambda: None)
    ee.Geometry = ee.Projection = ee.Classifier = object
    sys.modules['ee'] = ee
    sys.dont_write_bytecode = True
    for name, path in (('computing', '/computing'), ('computing.et_downscale', '/computing/et_downscale')):
        m = types.ModuleType(name); m.__path__ = [checkout + path]; sys.modules[name] = m
    import importlib
    return [importlib.import_module('computing.et_downscale.' + n) for n in ('helper', 'gpp', 'mai', 'rwdi', 'wue', 'cwsi')]
