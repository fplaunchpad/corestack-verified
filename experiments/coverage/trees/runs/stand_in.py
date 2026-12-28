"""A small stand-in for Earth Engine: arrays with a mask on one grid, and shapes on a flat plane in metres.

It is our reading of the documentation, not a check of Earth Engine. All images lie on one grid, so moving to another grid
does nothing. A pixel is in a shape when its centre is. A circle holds the pixels whose centres are at most the radius away,
in metres of this plane. The most frequent value is the smallest at a tie, and values without data do not count."""
import types
import numpy as np
import shapely
from shapely.ops import unary_union
import rule

G = {'shape': (1, 1), 'w': 30.0, 'h': 30.0}; ASSET = {}; EXPORTS = []
un = lambda x: x.v if isinstance(x, Number) else x


def centres():
    H, D = G['shape']; return (np.arange(D) + .5) * G['w'], -(np.arange(H) + .5) * G['h']
def inside(g):
    x, y = np.meshgrid(*centres()); return shapely.contains_xy(g, x, y)
def offsets(radius):
    w, h = G['w'], G['h']; a, b = int(radius // h), int(radius // w)
    return [(i, j) for i in range(-a, a + 1) for j in range(-b, b + 1) if (i * h) ** 2 + (j * w) ** 2 <= radius ** 2]
def around(v, radius):
    p = 1 + int(radius // min(G['w'], G['h'])); q = np.pad(v, p); H, D = v.shape
    return [q[p + i:p + i + H, p + j:p + j + D] for i, j in offsets(radius)]


class Number:
    def __init__(s, v): s.v = un(v)
    def op(s, o, f): o = un(o); return Number(None if s.v is None or o is None else f(s.v, o))
    def multiply(s, o): return s.op(o, lambda a, b: a * b)
    def eq(s, o): return s.op(o, lambda a, b: int(a == b))
    def format(s, _): return f'{int(s.v):04d}'
    @staticmethod
    def parse(t): return Number(int(t))


class Geometry:
    def __init__(s, g): s.g = g
    def geometry(s): return s
    def area(s, *_): return Number(s.g.area)
    def buffer(s, d, *_): return Geometry(s.g.buffer(d, quad_segs=64))
    def difference(s, o, *_): return Geometry(s.g.difference(o.g))
    def intersection(s, o, *_): return Geometry(s.g.intersection(o.g))


class Feature:
    def __init__(s, g, p=None): s.g, s.p = g, dict(p or {})
    def geometry(s): return s.g
    def get(s, k): return s.p.get(k)
    def set(s, d): return Feature(s.g, {**s.p, **{k: un(v) for k, v in d.items()}})


class Features:
    def __init__(s, f): s.f = f.f if isinstance(f, Features) else f
    def map(s, f): return Features([f(x) for x in s.f])
    def filter(s, t): return Features([x for x in s.f if t(x)])
    def geometry(s): return Geometry(unary_union([x.g.g for x in s.f]) if s.f else shapely.Polygon())
    def select(s, names): return s


class Image:
    def __init__(s, v, m=True):
        if isinstance(v, str): v = ASSET[v]
        if isinstance(v, Image): v, m = v.v, v.m
        s.v, s.m = np.broadcast_to(np.asarray(v, float), G['shape']), np.broadcast_to(np.asarray(m, bool), G['shape'])
    constant = staticmethod(lambda c: Image(c))
    pixelArea = staticmethod(lambda: Image(G['w'] * G['h']))
    def two(s, o, f): o = o if isinstance(o, Image) else Image(un(o)); return Image(f(s.v, o.v), s.m & o.m)
    def eq(s, o): return s.two(o, np.equal)
    def neq(s, o): return s.two(o, np.not_equal)
    def gt(s, o): return s.two(o, np.greater)
    def gte(s, o): return s.two(o, np.greater_equal)
    def lte(s, o): return s.two(o, np.less_equal)
    def divide(s, o): return s.two(o, lambda a, b: np.where(b == 0, 0, a / np.where(b == 0, 1, b)))
    def Or(s, o): return s.two(o, lambda a, b: (a != 0) | (b != 0))
    def And(s, o): return s.two(o, lambda a, b: (a != 0) & (b != 0))
    def updateMask(s, o): return Image(s.v, s.m & o.m & (o.v != 0))
    def selfMask(s): return s.updateMask(s)
    def unmask(s, x=0): return Image(np.where(s.m, s.v, x))
    def clip(s, g): return Image(s.v, s.m & inside(g.geometry().g))
    def paint(s, *_): return s
    def where(s, t, v):
        v = v if isinstance(v, Image) else Image(v); return Image(np.where(s.m & t.m & v.m & (t.v != 0), v.v, s.v), s.m)
    def remap(s, a, b, other=None):
        a, b = list(a), list(b); out, ok = np.full(s.v.shape, 0. if other is None else other), np.zeros(s.v.shape, bool)
        for x, y in zip(a, b): out[s.v == x] = y; ok |= s.v == x
        return Image(out, s.m & (ok | (other is not None)))
    def same(s, *a, **k): return s
    select = rename = toInt = reproject = set = same
    def bandNames(s): return None
    def reduceNeighborhood(s, _, kernel): return Image(sum(around(np.where(s.m, s.v, 0), kernel)), s.m)
    def focal_max(s, radius, units): return Image(np.max(around(np.where(s.m, s.v, 0), radius), 0), s.m)
    def reduceRegion(s, _, g, *a, **k): m = s.m & inside(g.geometry().g); return {'area': float(s.v[m].sum())}
    def reduceToVectors(s, geometry, eightConnected, **_):
        lab, n = rule.label(np.where(s.m, 1, 0), 8 if eightConnected else 4); out = []; w, h = G['w'], G['h']
        for k in range(1, n + 1): out.append(Feature(Geometry(unary_union([shapely.box(c * w, -(r + 1) * h, (c + 1) * w, -r * h) for r, c in np.argwhere(lab == k)]))))
        return Features(out)


class Images:
    def __init__(s, x): s.i = ASSET[x] if isinstance(x, str) else list(x)
    fromImages = staticmethod(lambda x: Images(x))
    def filterBounds(s, *_): return s
    def map(s, f): return Images([f(i) for i in s.i])
    def filter(s, y): return Images([s.i[y - 2000]])
    def first(s): return s.i[0]
    def mosaic(s): return s.i[0]
    def mean(s):
        v, m = np.stack([i.v for i in s.i]), np.stack([i.m for i in s.i]); n = m.sum(0); return Image((v * m).sum(0) / np.maximum(n, 1), n > 0)
    def reduce(s, _):
        v, m = np.stack([i.v for i in s.i]), np.stack([i.m for i in s.i]); c = np.unique(v); n = np.stack([((v == x) & m).sum(0) for x in c])
        return Image(c[n.argmax(0)], m.any(0))


class List(list):
    sequence = staticmethod(lambda a, b: List(range(a, un(b) + 1)))
    repeat = staticmethod(lambda x, n: List([x] * n))
    def length(s): return Number(len(s))
    def map(s, f): return List([f(x) for x in s])


ee = types.ModuleType('ee')
ee.Image, ee.ImageCollection, ee.Feature, ee.FeatureCollection, ee.Number, ee.List = Image, Images, Feature, Features, Number, List
ee.Reducer = types.SimpleNamespace(mode=lambda: 'mode', sum=lambda: 'sum'); ee.Kernel = types.SimpleNamespace(circle=lambda r, u: r)
ee.Filter = types.SimpleNamespace(area=lambda a, b: lambda x: a <= x.g.g.area <= b, eq=lambda k, v: v)
ee.Algorithms = types.SimpleNamespace(If=lambda c, a, b: a if un(c) else b)
ee.Date = types.SimpleNamespace(fromYMD=lambda *a: types.SimpleNamespace(millis=lambda: 0))
ee.Geometry = Geometry
ee.image = types.SimpleNamespace(Image=Image)
