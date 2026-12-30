"""Section 6 of the rule once more, in Python, written from its words and not from the Vox files. It is a second program to test against and no proof.
repaired_outlines(q) takes the numbers of a line, None for M, and gives the numbers of its answer. Each edge is cut where another one meets it. A piece stays when one of its two
sides is in the repaired outline and the other is not, and pieces are joined where nothing else meets them and the way is straight. Then one walks from edge to edge, at a corner
with several edges to the next one clockwise from where one came, and a loop that comes back to a corner is a ring. A hole belongs to the smallest outer ring around it."""
from functools import cmp_to_key
from fractions import Fraction as F
NOTHING, ARGUMENT, SIZE, RANGE = 2, 11, 12, 13
DEGREE = 10 ** 15
class NoQuestion(Exception): pass
class Words:
    def __init__(self, q): self.q = q; self.i = 0
    def value(self):
        if self.i == len(self.q): raise NoQuestion
        self.i += 1; return self.q[self.i - 1]
    def number(self):
        v = self.value()
        if v is None: raise NoQuestion
        return v
    def times(self, n, what):
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
    def many(self, what): return self.times(self.number(), what)
    def corner(self): return self.number(), self.number()
    def ring(self): return self.many(self.corner)
    def part(self): return self.many(self.ring)
    def outline(self):
        n = self.value(); return None if n is None else self.times(n, self.part)
def things(o): return sum(1 + sum(1 + len(r) for r in p) for p in o)
def off(c): return not (abs(c[0]) <= 180 * DEGREE and abs(c[1]) <= 60 * DEGREE)
def sides(r): return list(zip(r, r[1:] + r[:1]))

def cross(a, b, p): return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])
def turns(r, m, n):
    """How often the ring goes round the point that is a very little way from [m] in the direction [n]. A number and how it changes on that way are compared one after the other."""
    t = 0
    for a, b in sides(r):
        up = lambda c: (c[1] - m[1], -n[1]) > (0, 0)          # the corner is north of the point
        if up(a) == up(b): continue
        side = (cross(a, b, m), (b[0] - a[0]) * n[1] - (b[1] - a[1]) * n[0]) > (0, 0)     # the point is to the left of the edge
        if side == up(b): t += 1 if up(b) else -1
    return t
def against_the_clock(r): return sum(a[0] * b[1] - b[0] * a[1] for a, b in sides(r)) > 0
def is_in(fill, o, m, n):
    l = [[turns(r, m, n) for r in p] for p in o]
    if fill == 0: return any(sum(t) % 2 for t in l)
    if fill == 1: return any(t and t[0] and not any(t[1:]) for t in l)
    return sum((t if against_the_clock(r) else -t) * (1 if i == 0 else -1) for p, its in zip(o, l) for i, (r, t) in enumerate(zip(p, its))) > 0
def on(a, b, p): return cross(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
def cuts(a, b, l):
    """The points of the edge at which another one meets it, in their order."""
    s = {a, b}
    for c, d in l:
        if d[0] < a[0] or b[0] < c[0]: continue      # ends are in the order of their longitudes
        s |= {p for p in (c, d) if on(a, b, p)}; u, v = cross(a, b, c), cross(a, b, d)
        if (u < 0 < v or v < 0 < u) and (cross(c, d, a) > 0) != (cross(c, d, b) > 0): k = F(u, u - v); s.add((c[0] + k * (d[0] - c[0]), c[1] + k * (d[1] - c[1])))
    return sorted(s)
def border(fill, o):
    l = {tuple(sorted(e)) for p in o for r in p for e in sides(r) if e[0] != e[1]}; pieces = {x for a, b in l for c in [cuts(a, b, l)] for x in zip(c, c[1:])}; kept = set()
    for a, b in pieces:
        m = F(a[0] + b[0]) / 2, F(a[1] + b[1]) / 2; dx, dy = b[0] - a[0], b[1] - a[1]; left, right = is_in(fill, o, m, (-dy, dx)), is_in(fill, o, m, (dy, -dx))
        if left != right: kept.add((a, b) if left else (b, a))
    after, before = {}, {}
    for a, b in kept: after.setdefault(a, []).append(b); before.setdefault(b, []).append(a)
    for p in list(after):
        if len(after[p]) == len(before[p]) == 1 and cross(before[p][0], p, after[p][0]) == 0:
            (a,), (b,) = before.pop(p), after.pop(p); kept -= {(a, p), (p, b)}; kept.add((a, b)); after[a].remove(p); after[a].append(b); before[b].remove(p); before[b].append(a)
    return sorted(kept, key=order)
def order(e): return [v for x, y in e for v in (y, x)]
def clockwise(back, rays):
    """The first of the rays that one meets when one turns clockwise from [back]."""
    c = lambda u, v: u[0] * v[1] - u[1] * v[0]; third = lambda v: 0 if c(back, v) < 0 else 1 if c(back, v) == 0 else 2
    return min(rays, key=cmp_to_key(lambda u, v: third(u) - third(v) or c(u, v)))
def rings(edges):
    left = {}; l = []
    for a, b in edges: left.setdefault(a, set()).add(b)
    for a, b in edges:
        if b not in left.get(a, ()): continue
        left[a].remove(b); path = [a, b]
        while path:
            p, q = path[-2:]; i = path.index(q)
            if i < len(path) - 1:
                l.append(path[i:-1]); del path[i + 1:]
                if i == 0: break
            ways = {(x - q[0], y - q[1]): (x, y) for x, y in left[q]}; n = ways[clockwise((p[0] - q[0], p[1] - q[1]), ways)]; left[q].remove(n); path.append(n)
    return [r[i:] + r[:i] for r in l for i in [min(range(len(r)), key=lambda i: r[i][::-1])]]
def parts(edges):
    """Each part is a list of rings, with the outer one first."""
    l = sorted(rings(edges), key=lambda r: order(r[:2])); size = lambda r: sum(a[0] * b[1] - b[0] * a[1] for a, b in sides(r)); found = [[r] for r in l if size(r) > 0]
    for h in l:
        if size(h) < 0: (a, b), (c, d) = h[:2]; m = F(a + c) / 2, F(b + d) / 2; min((p for p in found if turns(p[0], m, (d - b, a - c))), key=lambda p: size(p[0])).append(h)
    return found
def fraction(v): v = F(v); return [v.numerator, v.denominator]
def repaired_outlines(q):
    try:
        w = Words(q)
        if w.number() != 6: raise NoQuestion
        fill = w.number(); l = w.many(w.outline)
        if w.i != len(q): raise NoQuestion
    except NoQuestion: return [NOTHING]
    if fill not in (0, 1, 2): return [ARGUMENT]
    there = [o for o in l if o is not None]
    if len(l) > 1_000_000 or sum(map(things, there)) > 100_000_000: return [SIZE]
    if any(off(c) for o in there for p in o for r in p for c in r): return [RANGE]
    out = [0]
    for o in l:
        k = [] if o is None else parts(border(fill, o)); out += [1 if o is None else 0 if k else 2, len(k)]
        for p in k: out += [len(p)] + [v for r in p for v in [len(r)] + [n for c in r for y in c for n in fraction(y)]]
    return out
