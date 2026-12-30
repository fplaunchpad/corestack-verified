#!/usr/bin/env python3
"""A program for sections 2 and 3 of experiments/coverage/chains/rule_3.md, written from the words of the rule with exact fractions, and questions for it.
own.py PROGRAM SEED COUNT        asks PROGRAM as many questions made by chance and says which answers differ
own.py PROGRAM limits            asks the questions at the limits"""
import random, subprocess, sys, tempfile, os
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from functools import lru_cache
getcontext().prec = 80
U = 10 ** 15
def arctan_inv(n):
    s = t = D(1) / n; k = 1
    while abs(t) > D(10) ** -90: t = -t / (n * n); k += 2; s += t / k
    return s
PI = 4 * (4 * arctan_inv(5) - arctan_inv(239))
def sin(x):
    s = t = x; k = 1
    while abs(t) > D(10) ** -78: t = -t * x * x / ((k + 1) * (k + 2)); k += 2; s += t
    return s
def cos(x):
    s = t = D(1); k = 0
    while abs(t) > D(10) ** -78: t = -t * x * x / ((k + 1) * (k + 2)); k += 2; s += t
    return s
FL = 1 / D('298.257223563'); E2 = FL * (2 - FL); E = E2.sqrt()
def nearest(v): v = F(v) + F(1, 2); return v.numerator // v.denominator
def dnear(v): return nearest(F(v))
def rad(y9): return PI * D(y9) / D(180) / D(10 ** 9)
@lru_cache(None)
def scales(y9):
    f = rad(y9); w = 1 - E2 * sin(f) ** 2; a = D(6378137000)
    return dnear(PI / 180 * a * cos(f) / w.sqrt()), dnear(PI / 180 * a * (1 - E2) / (w * w.sqrt()))
def z(t): return (t / (1 - E2 * t * t) + ((1 + E * t) / (1 - E * t)).ln() / 2 / E) / 2
@lru_cache(None)
def cell(j): return dnear(D(10 ** 4) * PI / 180000 * D(6378137) ** 2 * (1 - E2) * (z(sin(PI * (j + 1) / 18000)) - z(sin(PI * j / 18000))))
def pairs(r): return [(r[i], r[(i + 1) % len(r)]) for i in range(len(r))]
def sums(outlines):
    tot = [0, 0, 0]
    for o in outlines:
        for p in o:
            for i, r in enumerate(p):
                s = [0, 0, 0]
                for (x, y), (u, v) in pairs(r):
                    t = x * v - u * y; s[0] += t; s[1] += (x + u) * t; s[2] += (y + v) * t
                g = (s[0] > 0) - (s[0] < 0); g = g if i == 0 else -g
                for k in range(3): tot[k] += g * s[k]
    return tot
def in_range(c): return abs(c[0]) <= 180 * U and abs(c[1]) <= 60 * U
def corners(o): return [c for p in o for r in p for c in r]
def size(o): return sum(1 + sum(1 + len(r) for r in p) for p in o)
def drawn(o):
    edges = []
    for n, p in enumerate(o):
        for r in p:
            for a, b in pairs(r):
                if a[1] != b[1]: edges.append((n,) + ((a, b) if a[1] < b[1] else (b, a)))
    if not edges: return F(0)
    h = 10 ** 13; low = min(e[1][1] for e in edges); top = max(e[2][1] for e in edges)
    cuts = {F(low), F(top)} | {F(e[k][1]) for e in edges for k in (1, 2)}
    j = low // h + 1
    while j * h < top: cuts.add(F(j * h)); j += 1
    def x_at(e, y): (a, b), (c, d) = e[1], e[2]; return a + F(c - a, d - b) * (y - b)
    for i, e in enumerate(edges):
        for f in edges[:i]:
            lo = max(e[1][1], f[1][1]); hi = min(e[2][1], f[2][1])
            if lo >= hi: continue
            p = x_at(e, lo) - x_at(f, lo); q = x_at(e, hi) - x_at(f, hi)
            if p * q < 0: cuts.add(lo + (hi - lo) * p / (p - q))
    cuts = sorted(cuts); total = F(0)
    for a, b in zip(cuts, cuts[1:]):
        m = (a + b) / 2; here = sorted((x_at(e, m), e[0]) for e in edges if e[1][1] < m < e[2][1])
        odd = set(); long = F(0); before = None
        for x, n in here:
            if odd: long += x - before
            before = x; odd ^= {n}
        assert not odd
        total += long * (b - a) * cell(a.numerator // a.denominator // h)
    return total * 100000 / U ** 2
def isqrt_len(q):      # q an exact fraction of mm^2 ; nearest whole thousandth of a mm to the root
    import math
    v = 10 ** 6 * q; d = math.isqrt(4 * v.numerator // v.denominator)    # floor of twice the root
    d = (d + 1) // 2
    assert (d == 0 or (2 * d - 1) ** 2 <= 4 * v) and 4 * v < (2 * d + 1) ** 2
    return d
def way(o, kx, ky): return sum(isqrt_len(F(((c - a) * kx) ** 2 + ((d - b) * ky) ** 2, U * U)) for p in o for r in p for (a, b), (c, d) in pairs(r))
def compact(p, a):
    import math
    k = 0
    for pi in (PI * (1 - D(10) ** -70), PI * (1 + D(10) ** -70)):
        v = F(100 * p * p) / (F(pi) * a * 10 ** 6); r = math.isqrt(v.numerator // v.denominator); new = (r + 1) // 2 if r else 0
        assert k in (0, new) or pi == 0; k = new
    return k
def ask2(axis, region, places):
    if axis not in (0, 1): return [11]
    if not 1 <= len(region) <= 10 ** 6 or len(places) > 10 ** 6 or sum(map(size, region)) > 10 ** 8: return [12]
    if not all(in_range(c) for o in region for c in corners(o)) or not all(p is None or in_range(p) for p in places): return [13]
    a, x, y = sums(region); out = [0]
    for p in places:
        if a <= 0: out += ['M', 5]
        elif p is None: out += ['M', 4]
        else:
            cx = F(x, 3 * a); cy = F(y, 3 * a); ew = (p[0] > cx) - (p[0] < cx); ns = (p[1] > cy) - (p[1] < cy)
            out += [0 if axis == 0 and (ew == 0 or ns == 0) else {(0, 0): 0, (0, 1): 1, (1, 1): 2, (1, 0): 3, (1, -1): 4, (0, -1): 5, (-1, -1): 6, (-1, 0): 7, (-1, 1): 8}[ew, ns], 0]
    return out + (['M', 'M'] if a <= 0 else [nearest(F(x, 3 * a * 10 ** 6)), nearest(F(y, 3 * a * 10 ** 6))])
def ask3(area, o, stored):
    if area not in (0, 1): return [11]
    if size(o) > 10 ** 8: return [12]
    if not all(in_range(c) for c in corners(o)) or not (stored is None or 0 <= stored <= 10 ** 14): return [13]
    a, x, y = sums([o])
    if a <= 0: return [14]
    cx = nearest(F(x, 3 * a * 10 ** 6)); cy = nearest(F(y, 3 * a * 10 ** 6)); c = corners(o)
    if abs(cx) > 180 * 10 ** 9 or abs(cy) > 60 * 10 ** 9 or any(max(q[i] for q in c) - min(q[i] for q in c) > 2 * U for i in (0, 1)): return [14]
    kx, ky = scales(cy); p = way(o, kx, ky); s = nearest(drawn(o)) if area else stored
    k = ['M', 4] if s is None else ['M', 5] if s == 0 else [compact(p, s), 0]
    return [0, *k, nearest(F(p, 1000)), 'M' if s is None else s, cx, cy, kx, ky]
def put(o): return [len(o)] + [w for p in o for w in [len(p)] + [v for r in p for v in [len(r)] + [t for c in r for t in c]]]
def line2(axis, region, places): return ' '.join(map(str, [2, axis, len(region)] + [w for o in region for w in put(o)] + [len(places)] + [w for p in places for w in (['M'] if p is None else p)]))
def line3(area, o, stored): return ' '.join(map(str, [3, area] + put(o) + ['M' if stored is None else stored]))
def run(program, lines):
    with tempfile.TemporaryDirectory() as d:
        open(d + '/in', 'w').write('\n'.join(lines) + '\n'); r = subprocess.run([program, d + '/in', d + '/out'], capture_output=True, text=True)
        assert r.returncode == 0, r; return open(d + '/out').read().split('\n')[:-1]
# ---- questions by chance
R = random.Random()
def base():
    k = R.random()
    if k < .05: return R.choice([-180, 179, 180]) * U, R.choice([-60, 58, 59, 60, 0]) * U
    return R.randint(-179, 178) * U + R.randrange(U), R.randint(-59, 58) * U + R.randrange(U)
SPANS = [1, 2, 3, 5, 10, 1000, 10 ** 6, 10 ** 9, 10 ** 11, 10 ** 12, 10 ** 13, 3 * 10 ** 13, 10 ** 14, 5 * 10 ** 14, 2 * U]
def ring(cx, cy, s, n=None):
    kind = R.randrange(7); at = lambda: (cx + R.randint(0, s), cy + R.randint(0, s))
    if kind == 0:
        a, b = at(), at(); w, e = sorted((a[0], b[0])); q, t = sorted((a[1], b[1])); r = [(w, q), (e, q), (e, t), (w, t)]
    elif kind == 1: g = [(cx + s * i // 3, cy + s * j // 3) for i in range(4) for j in range(4)]; r = [R.choice(g) for _ in range(R.randint(3, 8))]
    elif kind == 2: r = [at() for _ in range(R.choice([0, 1, 2]))]
    elif kind == 3: a, b, c, d = [at() for _ in range(4)]; r = [a, b, c, d, a, b]
    else: r = [at() for _ in range(n or R.randint(3, 7))]
    if r and R.random() < .2: r.append(r[0])
    if r and R.random() < .2: i = R.randrange(len(r)); r[i:i] = [r[i]] * R.randint(1, 3)
    if R.random() < .5: r.reverse()
    return r
def part(cx, cy, s):
    p = [ring(cx, cy, s)]
    for _ in range(R.choice([0, 0, 0, 1, 1, 2, 3])): p.append(ring(cx + R.randint(0, s // 2), cy + R.randint(0, s // 2), max(1, s // R.choice([2, 3, 4]))))
    if R.random() < .08: p.append(list(p[-1]))
    if R.random() < .03: p = []
    return p
def outline(wide=False, small=None):
    s = small or R.choice(SPANS); x, y = base(); m = R.choice([1, 1, 2, 3, 5]); o = []
    for _ in range(m):
        o.append(part(x + (R.randint(-s, s) if R.random() < .5 else R.choice([-1, 0, 1]) * s), y + (R.randint(-s, s) if R.random() < .5 else 0), s) if m > 1 else part(x, y, s))
    if R.random() < .08 and o: o.append([list(r) for r in o[0]])
    if R.random() < .03: o = []
    return o
def clip(o): return [[[(max(-180 * U, min(180 * U, a)), max(-60 * U, min(60 * U, b))) for a, b in r] for r in p] for p in o]
def question():
    if R.random() < .45:
        axis = R.choice([0, 1, 1, 0, 1, 0, 1, 0, 1, R.choice([-1, 2, 0])]); region = []
        for _ in range(R.choice([1, 1, 2, 3, 4])):
            o = outline(); region.append(clip(o) if R.random() < .97 else o)
        if R.random() < .5:
            s = R.choice(SPANS); x, y = base(); region = [clip([part(x + R.randint(-s, s), y + R.randint(-s, s), s) for _ in range(R.randint(0, 3))]) for _ in region]
        if R.random() < .02: region = []
        a, x, y = sums(region); places = []
        for _ in range(R.randint(0, 6)):
            k = R.random()
            if k < .15: places.append(None)
            elif k < .75 and a > 0: places.append((x // (3 * a) + R.randint(-1, 2), y // (3 * a) + R.randint(-1, 2)))
            elif k < .8: places.append((R.choice([-180, 180]) * U + R.choice([-1, 0, 0, 0, 1]), R.choice([-60, 60]) * U + R.choice([-1, 0, 0, 0, 1])))
            else: places.append(base())
        if R.random() < .1 and places: places += places
        return line2(axis, region, places), lambda: ask2(axis, region, places)
    s = R.choice(SPANS); area = R.choice([0, 1, 1, 1] * 6 + [2, -1]); o = clip(outline(small=s)) if R.random() < .98 else outline()
    if R.random() < .1: x, y = base(); d = R.choice([-1, 0, 1]); w, h = R.choice([(2 * U + d, U), (U, 2 * U + d), (2 * U, 2 * U)]); x = min(x, 180 * U - w); y = min(y, 60 * U - h); o = [[[(x, y), (x + w, y), (x + w, y + h), (x, y + h)]]]
    if R.random() < .05 and o: x, y = R.choice(corners(o) or [(0, 0)]); o.append(R.choice([[[(x, min(60 * U, y + 2 * U + R.choice([-1, 0, 1])))]], [], [[]], [[], [(x, y)]]]))
    stored = R.choice([None, 0, 1, 2, 10 ** 14, 10 ** 14 + 1, -1] + [R.randint(1, 10 ** R.randint(1, 14)) for _ in range(9)])
    return line3(area, o, stored), lambda: ask3(area, o, stored)
if __name__ == '__main__':
    program = sys.argv[1]; seed, count = int(sys.argv[2]), int(sys.argv[3]); R.seed(seed)
    for y, k in (('0', (111319491, 110574276)), (13500000000, (108263475, 110634813)), (28600000000, (97811668, 110829194)), (60 * 10 ** 9, (55800002, 111412287))): assert scales(int(y)) == k
    assert [cell(j) for j in (0, -1, 1300, 1349, 2860, 5999)] == [1230907202, 1230907202, 1200148557, 1197795383, 1083988314, 621773913]
    asked = [question() for _ in range(count)]; got = run(program, [q for q, _ in asked]); bad = 0; kinds = {}
    assert len(got) == count
    for (q, f), g in zip(asked, got):
        w = ' '.join(map(str, f())); key = (q[0], w if len(w) < 3 else 'given' + (' M' if ' M' in w else '')); kinds[key] = kinds.get(key, 0) + 1
        if w != g: bad += 1; print('DIFFERS', q, '\n  own    ', w, '\n  program', g) if bad < 6 else None
    print(f'seed {seed}: {count} questions, {bad} differ, {sorted(kinds.items())}')
