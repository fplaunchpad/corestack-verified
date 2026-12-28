"""The rule once more in Python, with fractions and with loops over all that there is. It is for the tests only, and slow.
second(line) gives the line that has to come out for a line of input."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from math import floor, isqrt
import re
getcontext().prec = 60
PI = D('3.14159265358979323846264338327950288419716939937510582097494')
class No(Exception): pass

def sine(v):
    total = term = v; n = 1
    while abs(term) > D(10) ** -55: term = -term * v * v / ((n + 1) * (n + 2)); n += 2; total += term
    return total
@lru_cache(None)
def scales(y):
    lat = PI * D(y.numerator) / D(y.denominator) / 180; f = 1 / D('298.257223563'); e2 = f * (2 - f); s = sine(lat); w = 1 - e2 * s * s; a = D(6378137000)
    exact = [PI / 180 * a * (1 - s * s).sqrt() / w.sqrt(), PI / 180 * a * (1 - e2) / (w * w.sqrt())]
    up = [floor(v + D('0.5')) for v in exact]
    return (*up, int(all(abs(v + D('0.5') - round(v + D('0.5'))) > D('1e-8') for v in exact)))
half_up = lambda v: floor(v + F(1, 2))
def root(q):   # the nearest whole number to the root of a fraction
    d = isqrt(floor(q))
    return d if 4 * q < (2 * d + 1) ** 2 else d + 1

# positions are fractions in degrees; a line is a list of parts, an outline a list of parts of rings
def pairs(ring): return [(ring[i - 1], ring[i]) for i in range(len(ring))]
def line_sides(l): return [s for p in l for s in ([(p[0], p[0])] if len(p) == 1 else list(zip(p, p[1:])))]
def sides(shape, kind): return line_sides(shape) if kind == 0 else [s for part in shape for r in part for s in pairs(r)]
def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
def on(p, s): a, b = s; return cross(p, a, b) == 0 and (p[0] - a[0]) * (p[0] - b[0]) <= 0 and (p[1] - a[1]) * (p[1] - b[1]) <= 0
def ray(p, s):
    (ax, ay), (bx, by) = s
    return (ay > p[1]) != (by > p[1]) and ax + F(p[1] - ay) * (bx - ax) / (by - ay) > p[0]
def in_part(p, part, border=True):
    every = [s for r in part for s in pairs(r)]
    return (border and any(on(p, s) for s in every)) or sum(ray(p, s) for s in every) % 2 == 1
def inside(p, o, border=True): return any(in_part(p, part, border) for part in o)
def corners(shape, kind): return [p for r in shape for p in r] if kind == 0 else [p for part in shape for r in part for p in r]
def to_side(p, s):
    a, b = s; dx, dy = b[0] - a[0], b[1] - a[1]; n = dx * dx + dy * dy
    t = 0 if n == 0 else min(1, max(0, F((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / n))
    return (a[0] + t * dx - p[0]) ** 2 + (a[1] + t * dy - p[1]) ** 2
def meet(s, r):
    if any(on(p, r) for p in s) or any(on(p, s) for p in r): return True
    return cross(*s, r[0]) * cross(*s, r[1]) < 0 and cross(*r, s[0]) * cross(*r, s[1]) < 0
def overlap(body, shape, kind): return any(inside(p, body) for p in corners(shape, kind)) or (kind == 1 and any(inside(p, shape) for p in corners(body, 1)))
def touch(body, shape, kind): return overlap(body, shape, kind) or any(meet(s, r) for s in sides(body, 1) for r in sides(shape, kind))
def gap(body, shape, kind, k):   # the square of the distance in millimetres
    if touch(body, shape, kind): return F(0)
    flat = lambda l: [tuple((x * k[0], y * k[1]) for x, y in s) for s in l]
    return min(min(to_side(s[0], r), to_side(s[1], r), to_side(r[0], s), to_side(r[1], s)) for s in flat(sides(body, 1)) for r in flat(sides(shape, kind)))

far = lambda p: abs(p[0]) > 180 or abs(p[1]) > 60
def body_wrong(o, wide=15):
    c = corners(o, 1)
    if not o or any(not part for part in o): return 12
    if any(len(r) < 3 for part in o for r in part): return 13
    if any(map(far, c)): return 14
    if wide and max(max(v) - min(v) for v in zip(*c)) > 2: return 15
    return 0
def centre(o):
    A = X = Y = F(0)
    for part in o:
        for n, r in enumerate(part):
            a = [(p[0] * q[1] - q[0] * p[1], p[0] + q[0], p[1] + q[1]) for p, q in pairs(r)]
            t = sum(v[0] for v in a); g = (t > 0) - (t < 0); g = g if n == 0 else -g
            A += g * t; X += g * sum(v[0] * v[1] for v in a); Y += g * sum(v[0] * v[2] for v in a)
    if A <= 0: return None
    return tuple(F(half_up(10 ** 9 * v / (3 * A)), 10 ** 9) for v in (X, Y))
def centred_wrong(o):
    w = body_wrong(o)
    if w: return w
    c = centre(o)
    return 16 if c is None else 14 if far(c) else 0
def shape_wrong(shape, kind):
    if kind: return {12: 20, 13: 21, 14: 19, 0: 0}[body_wrong(shape, 0)]
    return 18 if not shape or any(not p for p in shape) else 19 if any(map(far, corners(shape, 0))) else 0

class Read:
    def __init__(s, l): s.l = l; s.i = 0; s.u = 1
    def __call__(s, low=None, high=None):
        if s.i >= len(s.l): raise No
        v = s.l[s.i]; s.i += 1
        if (low is not None and v < low) or (high is not None and v > high): raise No
        return v
    def many(s, what, n=None):
        n = s(0) if n is None else n
        if n > len(s.l): raise No       # each item has a number of its own
        return [what() for _ in range(n)]
    def corner(s): return (s(), s())
    def run(s): return s.many(s.corner)
    def runs(s): return s.many(s.run)
    def outline(s): return s.many(s.runs)
    def feature(s): kind = s(0, 1); f = [s(), s(), s()]; return kind, f, s.outline() if kind else s.runs()
    def features(s):
        n = s(-1)
        return None if n < 0 else s.many(s.feature, n)
    def table(s, n):
        if n > len(s.l): raise No
        return [s() for _ in range(n)]
    def map(s): rows, cols = s(0), s(0); g = [s() for _ in range(4)]; mark = s() if s(0, 1) else None; return rows, cols, g, mark, s.table(rows * cols)
    def codes(s): rows, cols = s(0), s(0); return rows, cols, s.table(rows * cols)
    def body(s): return ('drawn', s.outline()) if s(0, 1) else ('pixels', s.many(s.corner))
    def shares(s): return [s.many(s) for _ in range(3)]

def scaled(u, o):
    return tuple(F(v, u) for v in o) if isinstance(o, tuple) else [scaled(u, v) for v in o]
def top(l):
    best = max([v for v in l if v is not None], default=0)
    return (l.index(best), best) if best > 0 else (-1, 0)
def answer(l):
    r = Read(l); what = r(1, 7); say = []
    def end():
        if r.i != len(l): raise No
    if what == 1:
        u = r(); lines = r.many(r.runs); bodies = r.many(r.outline); end()
        if u < 1: return [3]
        lines, bodies = scaled(u, lines), scaled(u, bodies); bad = next((w for x in lines if (w := shape_wrong(x, 0))), 0)
        for b in bodies: w = body_wrong(b) or bad; say += [w, -1] if w else [0, int(any(touch(b, x, 0) for x in lines))]
    if what == 2:
        u, limit = r(), r(); partial, pick, unnamed = r(0, 1), r(0, 1), r(0, 1); rivers, canals = r.features(), r.features(); bodies = r.many(r.outline); end()
        if u < 1: return [3]
        if not 0 <= limit <= 10_000: return [4]
        say = [int(rivers is not None), int(canals is not None)]; lists = [[(k, f, scaled(u, g)) for k, f, g in x or []] for x in (rivers, canals)]
        bad = next((w for x in lists for k, _, g in x if (w := shape_wrong(g, k))), 0)
        for b in scaled(u, bodies):
            w = centred_wrong(b) or bad
            if w: say += [w] + [-1] * 10; continue
            k = scales(centre(b)[1]); found = []
            for x in lists:
                near = [(d, i, f) for i, (kind, f, g) in enumerate(x) if not (unnamed and f[0] == f[1] == -1) and (d := gap(b, g, kind, k)) <= (1000 * limit) ** 2]
                found.append(None if not near else min(near, key=lambda m: m[1]) if pick else min(near, key=lambda m: m[:2]))
            if (rivers is None and canals is None) or (partial and rivers is None) or (partial and canals is None and not found[0]): t, m = 0, None
            elif found[0]: t, m = 1, found[0]
            elif found[1]: t, m = 2, found[1]
            else: t, m = 3, None
            say += [0, t] + ([-1] * 8 if m is None else [m[1], *(m[2] if t == 1 else [-1] * 3), *(m[2] if t == 2 else [-1] * 3), root(m[0])]) + [k[2]]
    if what == 3:
        u = r(); coarse = r(0, 1); g = [r() for _ in range(4)]; maps = [r.map(), r.map()]; bodies = r.many(r.body); end()
        if u < 1: return [3]
        if any(v[2] < 1 or v[3] < 1 for v in (g, maps[0][2], maps[1][2])): return [6]
        middle = lambda g, p: (g[0] + F(2 * p[1] + 1, 2) * g[2], g[1] - F(2 * p[0] + 1, 2) * g[3])
        def square(p): x, y = g[0] + p[1] * g[2], g[1] - p[0] * g[3]; return [[(x, y), (x + g[2], y), (x + g[2], y - g[3]), (x, y - g[3])]]
        for kind, b in bodies:
            o = b if kind == 'drawn' else [square(p) for p in b]; w = body_wrong(scaled(u, o)) or (17 if kind == 'drawn' and not coarse else 0)
            if w: say += [w, -1, -1, -1]; continue
            got = []
            for rows, cols, m, mark, values in maps:
                at = [(i, j) for i in range(rows) for j in range(cols) if inside(middle(m, (i, j)), o, False)] if coarse else [(floor((m[1] - y) / m[3]), floor((x - m[0]) / m[2])) for x, y in (middle(g, p) for p in b)]
                got.append(max([v for i, j in at if 0 <= i < rows and 0 <= j < cols and (v := values[i * cols + j]) not in (-1, mark)], default=None))
            n, c = got; say += [0, *(-1 if v is None else v for v in got), -1 if n is None or c is None or n < 1 else int(9 * 2 ** (n - 1) <= c)]
    if what == 4:
        total, votes = r(0, 1), r(0, 1); bodies = r.many(r.shares); end()
        if any(len({len(x) for x in b}) > 1 for b in bodies): return [10]
        if any(not -1 <= v <= 10_000 for b in bodies for x in b for v in x): return [11]
        best = []
        for k, kr, krz in bodies:
            clean = lambda x: [None if v < 0 else v for v in x]
            best.append(top([None if min(t) < 0 else sum(t) for t in zip(k, kr, krz)]) if total else next((t for x in (krz, kr, k) if (t := top(clean(x)))[1] > 0), (-1, 0)))
        years = [y for y, _ in best if y >= 0]
        say = [min(set(years), key=lambda y: (-years.count(y), y), default=-1) if votes else max(best, key=lambda b: b[1], default=(-1, 0))[0]]
        for y, s in best: say += [y, s if y >= 0 else -1]
    if what == 5:
        u = r(); first = r(0, 1); bodies = r.many(r.outline); end()
        if u < 1: return [3]
        for raw in bodies:
            b = scaled(u, raw); w = centred_wrong(b)
            if w: say += [w] + [-1] * 6; continue
            c = centre(b); k = scales(c[1]); every = [(((x - c[0]) * k[0]) ** 2 + ((y - c[1]) * k[1]) ** 2, -i, -j) for i, part in enumerate(b) if i == 0 or not first for j, (x, y) in enumerate(part[0])]
            d, i, j = max(every); say += [0, -i, -j, *raw[-i][0][-j], root(d), k[2]]
    if what == 6:
        u = r(); p = r.corner(); limit, need = r(), r(); g = [r() for _ in range(4)]; maps = r.many(r.codes); end()
        if u < 1: return [3]
        if not 0 <= limit <= 10_000: return [4]
        if far(scaled(u, p)): return [5]
        if g[2] < 1 or g[3] < 1: return [6]
        if not maps: return [7]
        if len({m[:2] for m in maps}) > 1: return [8]
        if not 1 <= need <= len(maps): return [9]
        rows, cols = maps[0][:2]; k = scales(F(p[1], u)); wet = lambda i, j: sum(m[2][i * cols + j] in (2, 3, 4) for m in maps) >= need; e, n = F(k[0], u), F(k[1], u); d = 1000 * limit
        reach = int(g[0] <= p[0] - d / e and p[0] + d / e <= g[0] + cols * g[2] and p[1] + d / n <= g[1] and g[1] - rows * g[3] <= p[1] - d / n)
        i, j = floor(F(g[1] - p[1], g[3])), floor(F(p[0] - g[0], g[2]))
        if 0 <= i < rows and 0 <= j < cols and wet(i, j): return [0, 1, reach, k[2], 0, i, j, 2 * p[0], 2 * p[1]]
        at = lambda i, j: (2 * g[0] + (2 * j + 1) * g[2], 2 * g[1] - (2 * i + 1) * g[3])
        near = [(q, i, j) for i in range(rows) for j in range(cols) if wet(i, j) and (q := ((F(at(i, j)[0], 2) - p[0]) * e) ** 2 + ((F(at(i, j)[1], 2) - p[1]) * n) ** 2) <= d * d]
        if not near: return [0, 0, reach, k[2]] + [-1] * 5
        q, i, j = min(near); return [0, 2, reach, k[2], root(q), i, j, *at(i, j)]
    if what == 7:
        u = r(); p = r.corner(); limit = r(); sheds = r.many(r.outline); end()
        if u < 1: return [3]
        if not 0 <= limit <= 10_000: return [4]
        p = scaled(u, p)
        if far(p): return [5]
        k = scales(p[1]); say = [k[2]]
        for i, o in enumerate(scaled(u, sheds)):
            w = body_wrong(o)
            if w: say += [i, w, -1]
            elif (d := gap(o, [[p]], 0, k)) <= (1000 * limit) ** 2: say += [i, 0, root(d)]
    return [0] + say
def second(line):
    words = line.replace('\t', ' ').replace('\r', ' ').split(' ')
    if not all(re.fullmatch('-?[0-9]+', w) for w in words if w): return '1'
    l = [int(w) for w in words if w]
    try: return ' '.join(map(str, answer(l)))
    except No: return '2'
