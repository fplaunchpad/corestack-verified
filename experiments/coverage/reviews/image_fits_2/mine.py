"""Rule 6 once more, from the words alone, by the second reviewer. Fractions of Python; nothing of the folder is used.
mine.py PROGRAM COUNT SEED asks questions made by chance, with ends, ties, M and two faults at once, and compares."""
import random, subprocess, sys, tempfile, os
from fractions import Fraction as Q
from itertools import combinations
M = None; DAY = 86_400_000
def near(v, a=1, b=1): v = Q(v) * a / b + Q(1, 2); return v.numerator // v.denominator
def med(l):
    l = sorted(l); k = len(l); return Q(l[(k - 1) // 2] + l[k // 2]) / 2
def solve(a, b):
    n = len(a); m = [[Q(x) for x in r] + [Q(y)] for r, y in zip(a, b)]
    for i in range(n):
        p = next(r for r in range(i, n) if m[r][i]); m[i], m[p] = m[p], m[i]; m[i] = [x / m[i][i] for x in m[i]]
        for r in range(n):
            if r != i and m[r][i]: f = m[r][i]; m[r] = [x - f * y for x, y in zip(m[r], m[i])]
    return [r[-1] for r in m]
def line(ps):
    """slope, offset, square; from the means"""
    n = len(ps)
    if len({x for x, _ in ps}) < 2: return None
    mx, my = Q(sum(x for x, _ in ps)) / n, Q(sum(y for _, y in ps)) / n
    xx, yy, xy = sum((x - mx) ** 2 for x, _ in ps), sum((y - my) ** 2 for _, y in ps), sum((x - mx) * (y - my) for x, y in ps)
    return xy / xx, my - xy / xx * mx, (xy * xy / (xx * yy) if yy else M)
ok = lambda lo, v, hi: v is M or lo <= v <= hi
scale = lambda a, b: 1 <= a <= 10**9 and 1 <= b <= 10**9
def series(w):
    A, B, S, L, cut, bef, aft, worst, fit, least, zero, a, b, n, m, *r = w
    if M in (A, B, S, L, bef, aft, fit, least, a, b, n, m) or cut not in (0, 1) or worst not in (0, 1) or zero not in (0, 1) or n < 0 or m < 0 or len(r) != 3 * (n + m): return [2]
    r = [r[i:i + 3] for i in range(0, len(r), 3)]; own, mod = r[:n], r[n:]
    if any(x[0] is M for x in r): return [2]
    if not (0 <= A <= B <= 84005 and 1 <= S <= 366 and 1 <= L <= 366 and 0 <= bef <= 366 and 0 <= aft <= 366): return [11]
    days = range(A, B + 1, S)
    if len(days) > 400 or n > 10**4 or m > 10**4: return [12]
    if any(not 0 <= x[0] <= 10**13 for x in r): return [13]
    if any(not ok(-10**40, v, 10**40) for x in own for v in x[1:]) or any(not ok(-10**9, x[1], 10**9) for x in mod): return [14]
    if any(not ok(0, x[2], 3) for x in mod) or not 0 <= fit <= 3: return [15]
    if not 2 <= least <= 400: return [16]
    if not scale(a, b): return [17]
    got = []
    for d in days:
        e = min(d + L, B) if cut else d + L; vs = []
        for t, p, q in own:
            if d <= t // DAY < e and p is not M and q is not M and p >= 0 and q >= 0:
                if p + q: vs.append(Q(p - q, p + q))
                elif zero: vs.append(Q(0))
        w = [x for x in mod if d - bef <= x[0] // DAY < d + aft]; g = [x[1] for x in w if x[1] is not M]; c = [x[2] for x in w if x[2] is not M]
        got.append((med(vs) if vs else M, len(vs), med(g) if g else M, (max(c) if worst else med(c)) if c else 3))
    ps = [(x, y) for y, _, x, c in got if x is not M and y is not M and c <= fit]; f = line(ps)
    why = 1 if len(ps) < least else 2 if f is None else 0
    out = [0, len(ps), why] + ([M, M] if why else [(f[0] > 0) - (f[0] < 0), M if f[2] is M else near(f[2] * 10**6)])
    for y, k, x, c in got:
        out += [near(y, a, b), 0, 10, k] if y is not M else [M, 2, M, 0] if x is M else [M, 3, M, 0] if why else [near(f[0] * x + f[1], a, b), 1, 2 if c >= 2 else {0: 8, 1: 5}.get(c, 10), 0]
    return out
def rings(w):
    thr, deg, start, inner, apart, a, b, n, *r = w
    if M in (thr, deg, inner, apart, a, b, n) or start not in (0, 1, 2) or len(r) != n: return [2]
    if not 4 <= n <= 64: return [12]
    if any(not ok(-10**15, v, 10**15) for v in r): return [14]
    if not 1 <= thr <= 10**15: return [18]
    if not 0 <= deg <= 12: return [19]
    if not (0 <= inner <= 10**6 and 1 <= apart <= 10**6): return [20]
    if not scale(a, b): return [17]
    if M in r: return [0, M, 1, M, M]
    g = min(deg, n - 1); pw = [sum(i ** k for i in range(n)) for k in range(2 * g + 1)]
    c = solve([[pw[i + j] for j in range(g + 1)] for i in range(g + 1)], [sum(v * i ** k for i, v in enumerate(r)) for k in range(g + 1)])
    s = [sum(x * i ** k for k, x in enumerate(c)) for i in range(n)]; J = -(-(n - 1) // 3)
    m = [line(list(enumerate(s[3 * j:3 * j + 4])))[0] for j in range(J)]
    score = lambda k, j: -sum(m[k:j + 1])
    flag = int(any(score(k, j) >= thr for k in range(3) for j in range(k + 2, min(k + 6, J))))
    best = [(score(k, j), -k, j) for k in {0: [0], 1: [2], 2: [0, 1, 2]}[start] for j in range(k, J - 1) if score(k, j) >= thr]
    if not best: return [0, M, 2, flag, M]
    x = max(best); return [0, inner + 3 * apart * (x[2] + 1), 0, flag, near(x[0], a, b)]
def cells(w):
    cell, least, ra, rb, aa, ab, n, *r = w
    if M in w or n * 2 != len(r): return [2]
    if not 1 <= n <= 1000: return [12]
    if any(not ok(-10**15, v, 10**15) for v in r): return [14]
    if not 1 <= cell <= 10**18: return [21]
    if not 2 <= least <= 1000: return [16]
    if not (scale(ra, rb) and scale(aa, ab)): return [17]
    ps = list(zip(r[::2], r[1::2])); e = med([abs(x - y) for x, y in ps]); f = line(ps); why = 1 if n < least else 2 if f is None else 0
    if why: out = [M, why] * 5
    else:
        t = med([Q(q[1] - p[1], q[0] - p[0]) for p, q in combinations(ps, 2) if p[0] != q[0]])
        out = [near(f[0], ra, rb), 0, near(f[1], aa, ab), 0, *((M, 3) if f[2] is M else (near(f[2], ra, rb), 0)), near(t, ra, rb), 0, near(med([y for _, y in ps]) - t * med([x for x, _ in ps]), aa, ab), 0]
    return [0, *out, near(e, aa, ab), 0, near(10000 * e / cell), 0]
def reply(l): return {1: (series, 15), 2: (rings, 8), 3: (cells, 7)}[l[0]][0](l[1:]) if l and l[0] in (1, 2, 3) and len(l) > {1: 15, 2: 8, 3: 7}[l[0]] else [2]
def make(r):
    c, i = r.choice, r.randint; kind = i(1, 3); sc = lambda: [c([1, 1, 2, 7, 10**6, 10**9]), c([1, 1, 2, 3, 10**9])]
    if kind == 1:
        A = c([0, 0, 5, 84005 - 40, i(0, 80000)]); S = c([1, 7, 14, 16, 366]); B = min(84005, A + S * i(0, 5) + c([0, 0, 1])); L = c([1, 16, S, 366]); bef, aft = c([(8, 8), (0, 0), (0, 1), (i(0, 366), i(0, 366))])
        def t():
            d = A + S * i(0, 5) + c([0, L, -bef, aft, i(-20, 20), B - A]); return min(10**13, max(0, d * DAY + c([0, 0, -1, 1, i(0, DAY - 1)])))
        top = c([2, 3, 50, 10**6, 10**40]); v = lambda: M if r.random() < .1 else c([0, i(0, top), i(0, top), i(-1, 3), top])
        g = c([2, 3, 10**4, 10**9]); gr = lambda: M if r.random() < .1 else c([i(-g, g), i(0, 3), g, -g])
        own = [[t(), v(), v()] for _ in range(i(0, 12))]; mod = [[t(), gr(), c([0, 0, 1, 2, 3, M])] for _ in range(i(0, 12))]
        q = [1, A, B, S, L, i(0, 1), bef, aft, i(0, 1), i(0, 3), c([2, 2, 3, 6]), i(0, 1), *sc(), len(own), len(mod)] + sum(own, []) + sum(mod, [])
    elif kind == 2:
        n = c([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 26, 29, 64, i(4, 64)]); top = c([1, 2, 30, 10**6, 10**15]); how = i(0, 3)
        l = [i(-top, top) for _ in range(n)] if how == 0 else sorted((i(-top, top) for _ in range(n)), reverse=True) if how == 1 else [-top + (i * 7) % 5 for i in range(n)] if how == 2 else [max(-top, top - (k // 3) * max(1, top // 9)) for k in range(n)]
        if r.random() < .08: l[i(0, n - 1)] = M
        q = [2, c([1, 1, 2, top, i(1, 2 * top) if top < 10**15 else 10**15]), c([0, 1, 2, 3, 8, 12]), i(0, 2), c([0, 100, 10**6]), c([1, 50, 10**6]), *sc(), n, *l]
    else:
        n = c([1, 2, 3, 4, 5, 8, 20]); top = c([1, 2, 5, 1000, 10**15]); q = [3, c([1, 2, 7, 10**8, 10**18]), c([2, 2, 3, n + 1, max(2, n)]), *sc(), *sc(), n] + [i(-top if r.random() < .3 else 0, top) for _ in range(2 * n)]
    for _ in range(c([0, 0, 0, 0, 1, 2, 2])):
        k = i(1, len(q) - 1); v = q[k]; q[k] = c([M, 0, -1, 2, 3, 4, 5, 1001, 367, 401, 65, 13, 84006, 10**6 + 1, 10**9 + 1, 10**13 + 1, 10**15 + 1, 10**18 + 1, 10**40 + 1, -10**40 - 1, -10**15 - 1, -10**9 - 1, (v or 0) + 1, (v or 0) - 1])
    if r.random() < .01: q.pop()
    return q
if __name__ == '__main__':
    prog, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); qs = [make(r) for _ in range(count)]; t = lambda l: ' '.join('M' if v is M else str(v) for v in l)
    with tempfile.TemporaryDirectory() as d:
        a, b = os.path.join(d, 'i'), os.path.join(d, 'o'); open(a, 'w').write(''.join(t(q) + '\n' for q in qs)); subprocess.run([prog, a, b], check=True, stdout=subprocess.DEVNULL); got = open(b).read().split('\n')[:-1]
    bad, kinds = [], {}
    for q, g in zip(qs, got, strict=True):
        w = t(reply(q)); kinds[(q[0], w.split()[0])] = kinds.get((q[0], w.split()[0]), 0) + 1
        if w != g: bad.append((t(q)[:400], g[:200], w[:200]))
    print(len(qs), 'questions,', len(bad), 'differ', *bad[:5], sorted(kinds.items(), key=str), sep='\n')
