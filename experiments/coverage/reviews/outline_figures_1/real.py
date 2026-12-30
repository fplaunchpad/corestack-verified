"""The 114 watersheds of Chintamani: writes real.txt (stored and drawn, then the region with places round its centre), and says what the code's formula gives."""
import json, math
from fractions import Fraction as F
import mine
from shapely.geometry import shape, box, Polygon
from shapely.ops import unary_union
W = json.load(open(__import__('pathlib').Path(__file__).resolve().parents[4] / 'native/build/india/watersheds.json'))['features']
def outl(g): return [[[(round(F(repr(x))*mine.U), round(F(repr(y))*mine.U)) for x, y in r.coords] for r in (p.exterior, *p.interiors)] for p in (g.geoms if g.geom_type != 'Polygon' else [g])]
O = [outl(shape(f['geometry'])) for f in W]; qs = []
for o, f in zip(O, W): a = round(F(repr(round(f['properties']['area_in_ha'], 2)))*10**8); qs += [(3, 0, o, a), (3, 1, o, 'M')]
c = mine.centre([p for o in O for p in o]); pl = [(int(c[0]) + i, int(c[1]) + j) for i in (-10**13, 0, 1, 10**13) for j in (-10**13, 0, 1, 10**13)]
qs += [(2, 0, O, pl), (2, 1, O, pl)]; open('real.txt', 'w').write('\n'.join(map(mine.text, qs)) + '\n')
A = [mine.answer(q) for q in qs[:-2]]; ks = sorted(a[1] for a in A[1::2]); d = []
for f, a in zip(W, A[::2]):
    R = 6378137; g = shape(f['geometry']); from_ = lambda x, y: (math.radians(x)*R, math.log(math.tan(math.pi/4 + math.radians(y)/2))*R)
    L = sum(math.dist(from_(*p), from_(*q)) for r in outl(g) for ring in r for p, q in zip([(x/1e15, y/1e15) for x, y in ring], [(x/1e15, y/1e15) for x, y in ring[1:] + ring[:1]]))/1000
    d.append(round(100*round(L/(.2*math.sqrt(math.pi*round(f['properties']['area_in_ha'], 2))), 2)) - a[1])
print(len(W), 'watersheds; drawn k from', ks[0], 'to', ks[-1], 'middle', ks[57], '; code less rule, stored:', min(d), 'to', max(d), '; stored and drawn k differ in', sum(x[1] != y[1] for x, y in zip(A[::2], A[1::2])))
print('several parts or a hole', sum(len(o) > 1 or any(len(p) > 1 for p in o) for o in O), '; corners at most', max(sum(len(r) for p in o for r in p) for o in O))
# a region in two pieces, the first with a hole: what the code does with its boundary
r = [box(0, 0, 1, 1).difference(box(.1, .1, .5, .9)), box(3, 0, 4, 1)]; w = unary_union([g.buffer(.005) for g in r]); first = Polygon(w.geoms[0].exterior)
print('two pieces: centre of the first piece', w.geoms[0].centroid.x, 'and as the code has it, without its hole', first.centroid.x)
