"""My own reading of rule_6.md, from its words. mine.py PROGRAM COUNT SEED"""
import random, subprocess, sys, collections
from fractions import Fraction as F
from math import floor
D = 86_400_000; M = None; T = 10**13; P = 10**15; G = 10**9
near = lambda v: floor(F(v) + F(1, 2))
def med(l):
    l = sorted(l); k = len(l); return F(l[k // 2] + l[(k - 1) // 2]) / 2
def fit(p):
    n = len(p); sx = sum((x for x, _ in p), F(0)); sy = sum((y for _, y in p), F(0)); E = n * sum((x * x for x, _ in p), F(0)) - sx * sx
    if E == 0: return None
    C = n * sum(x * y for x, y in p) - sx * sy; H = n * sum(y * y for _, y in p) - sy * sy; m = C / E; return m, (sy - m * sx) / n, (C * C / (E * H) if H else None)
bad = lambda lo, hi, *v: any(x is not None and (x < lo or x > hi) for x in v)
def series(A, B, S, L, cut, bf, af, worst, ft, least, zero, a, b, own, mod):
    if bad(0, 84005, A, B) or bad(1, 366, S, L) or bad(0, 366, bf, af) or B < A: return [11]
    ds = []; d = A
    while d <= B and len(ds) < 402: ds.append(d); d += S
    if len(ds) > 400 or len(own) > 10000 or len(mod) > 10000: return [12]
    if any(bad(0, T, x[0]) for x in own + mod): return [13]
    if any(bad(-P, P, x[1], x[2]) for x in own) or any(bad(-G, G, x[1]) for x in mod): return [14]
    if any(bad(0, 3, x[2]) for x in mod) or bad(0, 3, ft): return [15]
    if bad(2, 400, least): return [16]
    if bad(1, G, a, b): return [17]
    r = []
    for d in ds:
        e = min(d + L, B) if cut else d + L; v = []
        for t, p, q in own:
            if d * D <= t < e * D and p is not M and q is not M and p >= 0 and q >= 0:
                if p + q: v.append(F(p - q, p + q))
                elif zero: v.append(F(0))
        w = [x for x in mod if (d - bf) * D <= x[0] < (d + af) * D]; g = [x[2] for x in w if x[2] is not M]; x = [x[1] for x in w if x[1] is not M]
        r.append((med(v) if v else M, len(v), med(x) if x else M, 3 if not g else max(g) if worst else med(g)))
    p = [(x, y) for y, _, x, g in r if x is not M and y is not M and g <= ft]; f = fit(p); why = 1 if len(p) < least else 2 if f is None else 0
    o = [0, len(p), why] + ([M, M] if why else [(f[0] > 0) - (f[0] < 0), M if f[2] is None else near(f[2] * 10**6)])
    for y, n, x, g in r:
        if y is not M: o += [near(y * a / b), 0, 10, n]
        elif x is M: o += [M, 2, M, 0]
        elif why: o += [M, 3, M, 0]
        else: o += [near((f[0] * x + f[1]) * a / b), 1, {0: 8, 1: 5}.get(g, 2 if g >= 2 else 10), 0]
    return o
def smooth(y, g):
    """by the discrete orthogonal polynomials of the rule"""
    n = len(y); p0 = [F(0)] * n; p1 = [F(1)] * n; s = [F(0)] * n
    for k in range(g + 1):
        c = sum(u * v for u, v in zip(p1, y)) / sum(u * u for u in p1); s = [u + c * v for u, v in zip(s, p1)]
        z = F(k * k * (n * n - k * k), 4 * (4 * k * k - 1)) if k else 0; p0, p1 = p1, [(i - F(n - 1, 2)) * p1[i] - z * p0[i] for i in range(n)]
    return s
def rings(th, deg, st, inn, ap, a, b, l):
    if bad(4, 64, len(l)): return [12]
    if bad(-P, P, *l): return [14]
    if bad(1, P, th): return [18]
    if bad(0, 12, deg): return [19]
    if bad(0, 10**6, inn) or bad(1, 10**6, ap): return [20]
    if bad(1, G, a, b): return [17]
    if M in l: return [0, M, 1, M, M]
    n = len(l); s = smooth(l, min(deg, n - 1)); m = []; i = 0
    while i < n - 1: e = min(i + 3, n - 1); m.append(fit([(F(j - i), s[j]) for j in range(i, e + 1)])[0]); i = e
    J = len(m); sc = lambda k, j: -sum(m[k:j + 1])
    fl = int(any(sc(k, j) >= th for k in range(3) for j in range(k + 2, k + 6) if j < J)); best = None
    for k in ([0], [2], [0, 1, 2])[st]:
        for j in range(k, J - 1):
            v = sc(k, j)
            if v >= th and (best is None or v > best[0] or (v == best[0] and k == best[1])): best = (v, k, j)
    return [0, M, 2, fl, M] if best is None else [0, inn + 3 * ap * (best[2] + 1), 0, fl, near(best[0] * a / b)]
def cells(cell, least, ra, rb, aa, ab, p):
    if bad(1, 1000, len(p)): return [12]
    if any(bad(-P, P, *x) for x in p): return [14]
    if bad(1, 10**18, cell): return [21]
    if bad(2, 1000, least): return [16]
    if bad(1, G, ra, rb, aa, ab): return [17]
    err = med([abs(x - y) for x, y in p]); f = fit([(F(x), F(y)) for x, y in p]); why = 1 if len(p) < least else 2 if len({x for x, _ in p}) == 1 else 0; o = [0]
    if why: o += [M, why] * 5
    else:
        t = med([F(p[j][1] - p[i][1], p[j][0] - p[i][0]) for i in range(len(p)) for j in range(i) if p[i][0] != p[j][0]]); mo = med([y for _, y in p]) - t * med([x for x, _ in p])
        for v, a, b in ((f[0], ra, rb), (f[1], aa, ab), (f[2], ra, rb), (t, ra, rb), (mo, aa, ab)): o += [M, 3] if v is None else [near(v * a / b), 0]
    return o + [near(err * aa / ab), 0, near(10000 * err / cell), 0]
def made(r):
    c = r.choice; ab = lambda: (c((1, 10**6, 7, G, r.randint(1, G))), c((1, 1, 2, 3, G, r.randint(1, G)))); k = r.randrange(3); q = None
    if k == 0:
        A = c((0, 1, 30, 84005 - 40)); S = c((1, 3, 14, 16)); L = c((1, 2, 16, S, S + 1)); B = min(84005, A + S * r.randint(0, 9) + r.randint(0, 2)); bf, af = c((0, 0, 1, 8)), c((0, 1, 8, 8)); u = c((2, 4, 9, P))
        tm = lambda: max(0, c((A, B, A + S * r.randint(0, 9), r.randint(A, B))) * D + c((0, 0, L * D, -bf * D, af * D)) + c((0, -1, 1, 0, 40000)))
        bd = lambda: c((M,) + tuple(r.randint(-1, u) for _ in range(9))); v = c((2, 9, G))
        q = [1, A, B, S, L, r.randrange(2), bf, af, r.randrange(2), r.randrange(4), c((2, 2, 3, 5)), r.randrange(2), *ab(), [(tm(), bd(), bd()) for _ in range(r.randint(0, 25))], [(tm(), c((M, r.randint(-v, v), r.randint(-v, v), r.randint(0, v))), c((M, 0, 1, 2, 3, 0))) for _ in range(r.randint(0, 25))]]
    elif k == 1:
        n = c((4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 26, 29, 29, 64)); u = c((1, 2, 9, 1000, P)); sl = c((0, 0, 1, 3)); l = [r.randint(-u, u) for _ in range(n)] if c((0, 1)) else [max(-P, min(P, u - sl * i + (c((0, 0, -3)) if i > n // 2 else 0))) for i in range(n)]
        if c(range(12)) == 0: l[c(range(n))] = M
        q = [2, c((1, 1, 2, 3, 10, max(1, u // 2), P)), c(range(13)), r.randrange(3), c((0, 100, 10**6)), c((1, 50, 10**6)), *ab(), l]
    else:
        n = c((1, 2, 3, 4, 7, 12)); u = c((1, 3, 50, P)); q = [3, c((1, 100, 10**18)), c((2, 3, 4)), *ab(), *ab(), [(r.randint(-u, u), r.randint(-u, u)) for _ in range(n)]]
    if c(range(4)) == 0:    # one or two faults
        for _ in range(c((1, 2, 2))):
            i = r.randrange(1, len(q))
            if isinstance(q[i], list):
                if q[i]:
                    j = r.randrange(len(q[i])); x = q[i][j]; big = c((P + 1, -P - 1, G + 1, -G - 1, 4, -1, T + 1, T, P, 3))
                    if isinstance(x, tuple): h = r.randrange(len(x)); q[i][j] = x[:h] + (big,) + x[h + 1:]
                    else: q[i][j] = big
            elif not (k == 0 and i in (5, 8, 11) or k == 1 and i == 3): q[i] = c((0, -1, G + 1, 367, 366, 13, 401, 400, 84006, 10**6 + 1, 1001, 10**18 + 1, P + 1))
    return q
def words(q):
    f = [x for x in q if not isinstance(x, list)]; l = [x for x in q if isinstance(x, list)]; f += [len(x) for x in l]
    return ' '.join('M' if v is None else str(v) for v in f + [v for x in l for y in x for v in (y if isinstance(y, tuple) else (y,))])
if __name__ == '__main__':
    r = random.Random(int(sys.argv[3])); qs = [made(r) for _ in range(int(sys.argv[2]))]; d = sys.argv[4]
    open(d + '/mi', 'w').write(''.join(words(q) + '\n' for q in qs)); subprocess.run([sys.argv[1], d + '/mi', d + '/mo'], check=True, stdout=-3); n = 0; seen = collections.Counter()
    for q, g in zip(qs, open(d + '/mo'), strict=True):
        w = ' '.join('M' if v is None else str(v) for v in (series, rings, cells)[q[0] - 1](*q[1:])); seen[(q[0], w.split()[0])] += 1
        if q[0] == 2 and w[0:2] == '0 ': seen['profile reason ' + w.split()[2] + ' flag ' + w.split()[3]] += 1
        if w != g.strip(): n += 1; n < 6 and print('DIFFER', words(q)[:400], '\n mine', w[:200], '\n prog', g[:200])
    print(n, 'differ', dict(seen))
