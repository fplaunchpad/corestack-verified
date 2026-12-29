"""Against shapely, on a small grid: borders in common, holes, parts that touch, thin tongues, corners on borders."""
from real import *
import random, collections
from shapely.geometry import Polygon, MultiPolygon, Point
from shapely.ops import unary_union
r = random.Random(7); n = collections.Counter(); bad = []
def poly():
    while True:
        k = r.randint(3, 9); c = [(r.randint(0, 6), r.randint(0, 6)) for _ in range(k)]
        if r.random() < .3: c = [(0, 0), (6, 0), (6, 1), (1, 1), (1, 6), (0, 6)] if r.random() < .5 else [(0, 0), (6, 0), (6, 6), (0, 6)]; d = r.randint(-6, 6); c = [(x + d, y) for x, y in c]
        h = []
        if len(c) == 4 and r.random() < .6: x = c[0][0]; h = [[(x + 2, 2), (x + 4, 2), (x + 4, 4), (x + 2, 4)]]
        p = Polygon(c, h)
        if p.is_valid and p.area > 0: return p
def shape():
    p = poly()
    if r.random() < .4:
        for _ in range(20):
            m = MultiPolygon([p, poly()])
            if m.is_valid: return m
    return p
G = 10**13
def o(g): return [[[(int(x) * G, int(y) * G) for x, y in list(q.coords)[:-1]] for q in [p.exterior, *p.interiors]] for p in (g.geoms if hasattr(g, 'geoms') else [g])]
A = ['a']*3
for i in range(1500):
    a, b, c = shape(), shape(), shape()
    t, _ = go(((3, 1, 0), dict(asked=A, one=[(None, A, o(a))], two=[(1, [], o(b)), (2, [], o(c))]))); want = [k for k, s in ((1, b), (2, c)) if a.intersects(s)]; n['touch', len(want)] += 1
    if [int(x[0]) for x in t[2:]] != want: bad.append(('touch', a.wkt, b.wkt, c.wkt, t))
    t, _ = go(((4, 0), dict(one=[(1, [], o(b)), (2, [], o(c))], two=[(None, [], o(a))]))); x, y = a.intersection(b).area, a.intersection(c).area; m = [k for k, s in ((1, b), (2, c)) if a.intersects(s)]
    if max(x, y) < 1e-9: w = None   # what only touches has no watershed with `largest`
    else: w = 2 if y > x + 1e-9 else 1
    got = t[1]; n['site', w] += 1
    if (got[0] == '1') != (w is not None) or w and (int(got[1]) != w or abs(int(got[2]) - 1e6 * (x, y)[w - 1] / a.area) > .51 or int(got[3]) != sum(v > 1e-9 for k, v in ((1, x), (2, y)) if k != w)): bad.append(('site', a.wkt, b.wkt, c.wkt, t, w))
    t, _ = go(((7,), dict(one=[(None, [], o(a))]))); q = Point(int(t[1][0]) / G, int(t[1][1]) / G); s = a.representative_point(); n['same point', abs(q.x - s.x) + abs(q.y - s.y) < 1e-9] += 1
    if a.boundary.distance(q) < 1e-9 or not a.contains(q): bad.append(('point', a.wkt, t))
print(n, len(bad)); [print(b) for b in bad[:4]]
