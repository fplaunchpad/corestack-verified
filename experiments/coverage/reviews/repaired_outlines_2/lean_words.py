"""Which changes in the words of shape_spec.ml, edge_spec.ml and edge_plain.ml make a statement of Asked.lean with written-out edges false: condition 1 and the order, at chosen points. No proof: the words are worked out here."""
from fractions import Fraction as F
T = F(3, 2); H = F(1, 2)
hole = [[[(0, 0), (3, 0), (3, 3), (0, 3)], [(1, 1), (2, 1), (2, 2), (1, 2)]]]
HE = [((0,0),(3,0)), ((3,0),(3,3)), ((1,1),(1,2)), ((2,1),(1,1)), ((1,2),(2,2)), ((2,2),(2,1)), ((0,3),(0,0)), ((3,3),(0,3))]
square = [[[(0, 0), (2, 0), (2, 2), (0, 2)]]]; SE = [((0,0),(2,0)), ((2,0),(2,2)), ((0,2),(0,0)), ((2,2),(0,2))]
W = dict(climb=1, still=lambda t: t == 0, odd=lambda l: sum(t % 2 for t in l) % 2 == 1, sign=-1, enough=lambda s: s >= 1, zero=-1, key=lambda e: (e[0][1], e[0][0], e[1][1], e[1][0]), swap=False)
def one(e, w, k):
    (a, b), (c, d) = e; x, y = w
    if (b > y) == (d > y) or not a + (y - b) * F(c - a) / (d - b) > x: return 0
    return k['climb'] * (1 if d > b else -1)
def turns(r, w, k): return sum(one(e, w, k) for e in zip(r, r[1:] + r[:1]))
def direction(r, k): s = sum(p[0] * q[1] - q[0] * p[1] for p, q in zip(r, r[1:] + r[:1])); return 1 if s > 0 else k['zero'] if s == 0 else -1
def inside(f, o, w, k):
    if f == 0: return any(k['odd']([turns(r, w, k) for r in p]) for p in o)
    if f == 1: return any(turns(p[0], w, k) != 0 and all(k['still'](turns(h, w, k)) for h in p[1:]) for p in o)
    return k['enough'](sum(direction(r, k) * turns(r, w, k) * (1 if i == 0 else k['sign']) for p in o for i, r in enumerate(p)))
def false(k):
    out = []
    for name, o, es, fills in (('hole_meets', hole, HE, (0, 1, 2)), ('square_meets', square, SE, (0,))):
        for f in fills:
            for w in ((T, T), (H, H), (F(5, 2), T), (5, 5)):
                l = [tuple((y, x) for x, y in e) for e in es] if k['swap'] else es
                if sum(one(e, w, k) for e in l) != inside(f, o, w, k): out.append(f'{name}, fill {f}, at {tuple(map(str, w))}: turns {sum(one(e, w, k) for e in l)}, in {inside(f, o, w, k)}'); break
        if [k['key'](e) for e in es] != sorted(k['key'](e) for e in es): out.append(name + ': not in order')
    return out
for name, c in (('as it is', {}), ('A19 round without holes', dict(still=lambda t: True)), ('A20 odd without holes', dict(odd=lambda l: l[0] % 2 == 1)), ('A21 odd, any ring', dict(odd=lambda l: any(t % 2 for t in l))), ('A22 side, holes added', dict(sign=1)), ('A24 side, any sum but 0', dict(enough=lambda s: s != 0)),
    ('A27 each edge the other way round', dict(climb=-1, zero=1)), ('A33 longitude first', dict(key=lambda e: (*e[0], *e[1]))), ('A34 the last first', dict(key=lambda e: tuple(-v for v in (e[0][1], e[0][0], e[1][1], e[1][0])))), ('A35 latitude before longitude', dict(swap=True)), ('A23 sum 0', dict(zero=1)), ('A26 round, hole with the clock', dict(still=lambda t: t <= 0)), ('A25b a third ring is left out', dict(odd=lambda l: sum(t % 2 for t in l[:2]) % 2 == 1))): print(name, '|', '; '.join(false({**W, **c})) or 'NO STATEMENT IS FALSE')
