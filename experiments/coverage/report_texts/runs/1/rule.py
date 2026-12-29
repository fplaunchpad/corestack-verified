"""The calculations of rule_1.md in exact numbers, written from its words. Not verified. A cell is (value, reason)."""
import math
from fractions import Fraction as Q
from decimal import Decimal, getcontext
M = -10**12
getcontext().prec = 80
PI = Decimal('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899')
R = lambda a, b=1: math.floor(Q(a) / b + Q(1, 2))
OPS = {'=': lambda a, b: a == b, '!=': lambda a, b: a != b, '>': lambda a, b: a > b, '<': lambda a, b: a < b, '>=': lambda a, b: a >= b, '<=': lambda a, b: a <= b}
sign = lambda x: (x > 0) - (x < 0)
known = lambda x: (x, 0)
gone = lambda r: (M, r)
first = lambda cells: next((r for _, r in cells if r), 0)
cells = lambda v: [c if isinstance(c, tuple) else (c, 0) for c in v]


class Refused(Exception): pass
def need(ok, why):
    if not ok: raise Refused(why)
def check(cs, low, high):
    for v, r in cs: need(r in range(6) and ((v == M) == (r != 0)) and (r or low <= v <= high), 'Range')


def vote(members, op, limit, quorum, edge, gaps, absent=False):
    c, d = quorum
    need(op in OPS and abs(limit) <= 10**14 and 1 <= d <= 1000 and 0 <= c <= d and edge in ('at_least', 'above') and gaps in ('strict', 'skip'), 'Argument')
    if absent: return dict(n=gone(1), k=gone(1), c=gone(1), share=gone(1), flag=gone(1))
    m = cells(members); need(len(m) <= 10**7, 'Size'); check(m, -10**14, 10**14)
    k = [v for v, r in m if not r]; h = sum(OPS[op](v, limit) for v in k)
    why = first(m) if gaps == 'strict' or not k else 0
    if not m: why = 5
    if why: s = f = gone(why)
    else: s, f = known(R(10**6 * h, len(k))), known(int(OPS['>=' if edge == 'at_least' else '>'](h * d, c * len(k))))
    return dict(n=known(len(m)), k=known(len(k)), c=known(h), share=s, flag=f)


def compact(p, a):
    p, a = cells([p, a]); check([p], 0, 10**10); check([a], 0, 10**14)
    if first([p, a]): return gone(first([p, a]))
    if a[0] == 0: return gone(5)
    k = 0; lo, hi = 0, 10**13
    while lo < hi:
        k = (lo + hi + 1) // 2
        if (2 * k - 1)**2 * PI * a[0] <= 100 * p[0]**2: lo = k
        else: hi = k - 1
    return known(lo)


def position(cx, cy, x, y, axis):
    need(axis in ('centre', 'single'), 'Argument')
    c = cells([cx, cy, x, y]); check([c[0], c[2]], -180 * 10**9, 180 * 10**9); check([c[1], c[3]], -90 * 10**9, 90 * 10**9)
    if first(c): return gone(first(c))
    n, e = sign(c[3][0] - c[1][0]), sign(c[2][0] - c[0][0])
    if axis == 'centre' and not (n and e): n = e = 0
    return known({(0, 0): 0, (1, 0): 1, (1, 1): 2, (0, 1): 3, (-1, 1): 4, (-1, 0): 5, (-1, -1): 6, (0, -1): 7, (1, -1): 8}[n, e])


def largest(areas, least, top, absent=False):
    need(0 <= least <= 10**14 and 0 <= top <= 10**6, 'Argument')
    if absent: return 1
    a = cells(areas); need(len(a) <= 10**6, 'Size'); check(a, 0, 10**14)
    big = sorted(((-v, i + 1) for i, (v, r) in enumerate(a) if not r and v >= least))
    cut = sum(-v == -big[top][0] for v, _ in big[:top]) if len(big) > top > 0 and big[top - 1][0] == big[top][0] else 0
    return dict(n=len(a), big=len(big), missing=sum(r > 0 for _, r in a), list=[i for _, i in big[:top]], cut=int(cut > 0))


def mix(own, all_, on, t):
    need(on in ('distance', 'divergence') and 0 <= t <= 1000, 'Argument')
    p, q = cells(own), cells(all_); need(len(p) == 5 == len(q), 'Size'); check(p + q, 0, 10**6)
    def pair(c):
        why = first(c) or 5 * (sum(v for v, _ in c) == 0)
        if why: return [gone(why)] * 3
        o = sorted(range(5), key=lambda i: (-c[i][0], i))[:2]
        return [known(o[0] + 1), known(o[1] + 1), known(sum(c[i][0] == c[o[0]][0] for i in range(5)))]
    why = first(p + q) or 5 * (sum(v for v, _ in p) == 0 or sum(v for v, _ in q) == 0)
    if why: return gone(why), pair(p), pair(q), None
    sp, sq = sum(v for v, _ in p), sum(v for v, _ in q); d = Decimal(0)
    for (a, _), (b, _) in zip(p, q):
        a, b = Q(a, sp), Q(b, sq); m = (a + b) / 2
        for x in (a, b):
            if x: z = x / m; d += Decimal(x.numerator) / x.denominator * (Decimal(z.numerator) / z.denominator).ln() / 2
    lim = Decimal(t) / 1000
    if p and [a * sq for a, _ in p] == [b * sp for b, _ in q]: d = Decimal(0)
    return known(int(d > (lim * lim if on == 'distance' else lim))), pair(p), pair(q), d


def parts(p, whole, op, limit):
    need(op in OPS and 0 <= limit <= 10**16, 'Argument')
    p, w = cells(p), cells([whole])[0]; need(1 <= len(p) <= 100, 'Size'); check(p + [w], 0, 10**14)
    why = first(p); s = sum(v for v, _ in p); both = why or w[1]
    share = lambda x, r: gone(r) if r else gone(5) if w[0] == 0 else known(R(10**6 * x, w[0]))
    return dict(sum=gone(why) if why else known(s), flag=gone(why) if why else known(int(OPS[op](s, limit))), rest=gone(both) if both else known(max(0, w[0] - s)), over=gone(both) if both else known(int(s > w[0])),
                shares=[share(v, r or w[1]) for v, r in p], sum_share=share(s, both), rest_share=share(max(0, w[0] - s), both))


def years(lines, weeks, edge, gaps, limit, ratio, on):
    """lines: (moderate, severe, a, b) for each year"""
    need(0 <= weeks <= 100 and edge in ('at_least', 'above') and gaps in ('strict', 'skip') and 0 <= limit <= 10**14 and ratio in ('sums', 'years') and on in ('percent', 'amount'), 'Argument')
    L = [cells(l) for l in lines]; need(len(L) <= 200, 'Size'); check([c for l in L for c in l[:2]], 0, 100); check([c for l in L for c in l[2:]], -10**14, 10**14)
    G = [None if first(l[:2]) else int(l[0][0] + l[1][0] > weeks or (edge == 'at_least' and l[0][0] + l[1][0] == weeks)) for l in L]
    lost = first([c for l in L for c in l[:2]]) if gaps == 'strict' else 0
    def fig(g, cols, f):
        Y = [l for l, h in zip(L, G) if h == g]; c = [x for l in Y for x in [l[i] for i in cols]]
        use = [l for l in Y if not first([l[i] for i in cols])]
        why = lost or (first(c) if gaps == 'strict' or not use else 0) or 5 * (not Y)
        if why: return gone(why), len(use)
        v = f(use); return (gone(5) if v is None else known(v)), len(use)
    S = lambda u, i: sum(l[i][0] for l in u)
    def part(u):
        if ratio == 'sums': return Q(S(u, 3), S(u, 2)) if S(u, 2) > 0 else None
        r = [Q(l[3][0], l[2][0]) for l in u if l[2][0] > 0]; return sum(r) / len(r) if r else None
    exact = {}
    for g in (1, 0):
        exact[g] = dict(a=fig(g, [2], lambda u: Q(S(u, 2), len(u))), b=fig(g, [3], lambda u: Q(S(u, 3), len(u))), part=fig(g, [2, 3], part),
                        drop=fig(g, [2, 3], lambda u: Q(S(u, 2) - S(u, 3), S(u, 2)) if S(u, 2) > 0 else None), amount=fig(g, [2, 3], lambda u: Q(S(u, 2) - S(u, 3), len(u))))
    out = {g: dict(n=sum(h == g for h in G), **{k: ((known(R(v[0] * (10**6 if k in ('part', 'drop') else 1))) if not v[1] else v), n) for k, (v, n) in e.items()}, sign=known(sign(e['a'][0][0])) if not e['a'][0][1] else e['a'][0]) for g, e in exact.items()}
    d, o = exact[1]['a'][0], exact[0]['a'][0]; why = d[1] or o[1]; diff = o[0] - d[0]
    out['less'] = gone(why) if why else known(R(diff)); out['flag'] = gone(why) if why else known(int(diff > limit))
    out['percent'] = gone(why) if why else gone(5) if o[0] <= 0 else known(R(10**6 * diff, o[0]))
    k = 'drop' if on == 'percent' else 'amount'; d, o = exact[1][k][0], exact[0][k][0]
    out['harder'] = gone(d[1] or o[1]) if d[1] or o[1] else known(sign(d[0] - o[0])); out['unknown'] = sum(h is None for h in G)
    return out


def status(balance, trend, zero, flat, aquifer, stage):
    need(zero in ('plus', 'own') and flat in ('falling', 'own'), 'Argument')
    b, t, a, c = cells([balance, trend, aquifer, stage]); check([b], -10**14, 10**14); check([t], -1, 1); check([a], 0, 1); check([c], 0, 4)
    s = 1 if b[0] == 0 and zero == 'plus' else sign(b[0]); u = -1 if t[0] == 0 and flat == 'falling' else t[0]
    state = gone(b[1] or t[1]) if b[1] or t[1] else known(3 * (1 - s) + (1 - u) + 1)
    text = gone(a[1]) if a[1] else known(0) if a[0] == 0 else gone(c[1]) if c[1] else gone(5) if c[0] == 4 else known(c[0] + 1)
    return state, text


def latest(table, w, sums, filled, together):
    """table[i][f][y]: watershed i, field f, year y"""
    need(filled in ('nonzero', 'known') and together in ('own', 'common'), 'Argument')
    W, F, Y = len(table), len(table[0]), len(table[0][0]); need(1 <= w <= W and all(1 <= j <= F for s in sums for j in s) and all(s and len(set(s)) == len(s) for s in sums), 'Argument')
    T = [[cells(f) for f in r] for r in table]; check([c for r in T for f in r for c in f], -10**14, 10**14)
    full = lambda f, y: any(not r[f][y][1] and (filled == 'known' or r[f][y][0] != 0) for r in T)
    pick = [max((y for y in range(Y) if full(f, y)), default=None) for f in range(F)]
    if together == 'common': pick = [max((y for y in range(Y) if all(full(f, y) for f in range(F))), default=None)] * F
    out = []
    for f in range(F):
        no = 1 if all(c[1] == 1 for r in T for c in r[f]) else 5
        out.append((pick[f] + 1 if pick[f] is not None else 0, T[w - 1][f][pick[f]] if pick[f] is not None else gone(no)))
    v = [c for _, c in out]
    return out, [gone(first([v[j - 1] for j in s])) if first([v[j - 1] for j in s]) else known(sum(v[j - 1][0] for j in s)) for s in sums]


def patterns(P, facts, unknown):
    """P: (counted, [(figure, op, limit)]). facts[w][f]: a cell, or a list of cells, or gone(r) for an absent list."""
    need(unknown in ('open', 'fails'), 'Argument'); out = []
    for row in facts:
        def one(f, op, lim):
            x = row[f]
            if not isinstance(x, list): x = [x]
            c = cells(x)
            if any(not r and OPS[op](v, lim) for v, r in c): return 1, 0
            r = first(c); return (M, r) if r and unknown == 'open' else (0, 0)
        states, hold = [], []
        for counted, cs in P:
            s = [one(*c) for c in cs]; hold.append(sum(v == 1 for v, _ in s))
            states.append((0, 0) if (0, 0) in s else gone(first(s)) if first(s) else (1, 0))
        out.append((states, hold, sum(s == (1, 0) for s, p in zip(states, P) if p[0]), sum(s[1] > 0 for s, p in zip(states, P) if p[0])))
    return out
