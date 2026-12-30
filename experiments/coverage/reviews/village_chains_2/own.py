#!/usr/bin/env python3
"""own.py PROGRAM [N [SEED]]: my reading of the rule, sections 1, 5 to 9, written before model.py was opened. Questions of my own, compared with PROGRAM."""
import sys, random, subprocess, tempfile, os
from fractions import Fraction as Q
from math import floor
M = -10**12
def R(q): return floor(q + Q(1, 2))
def out(f): return [M, f[1]] if f[1] else [R(f[0]), 0]
def listfig(vals, gaps, comb):
    if not vals: return (None, 5)
    bad = [c for c in vals if c[1]]; good = [c[0] for c in vals if not c[1]]
    if (gaps == 0 and bad) or not good: return (None, bad[0][1])
    return (comb(good), 0)
def clean(s):
    r = [97 + c - 65 if 65 <= c <= 90 else 32 if c in (45, 95, 9, 10, 13) else c for c in s]
    t = []
    for c in r:
        if c == 32 and (not t or t[-1] == 32): continue
        t.append(c)
    while t and t[-1] == 32: t.pop()
    return tuple(t)
O = lambda s: tuple(map(ord, s))
def bynum(v, low, high, top): return 3 if v < low else 1 if v > high or (v == high and top == 0) else 2
PTS = {1: 100, 2: 66, 3: 33}
def cls(c): return [M, c[1], M] if c[1] else [c[0], 0, PTS[c[0]]]
def rng(cells, lo, hi): return all((1 <= r <= 5 and v == M) if r else lo <= v <= hi for v, r in cells)
def a324(q):
    gaps, ab, l1, h1, t1, l2, h2, t2, F = q['a']; V = q['v']
    if any(x not in (0, 1) for x in (gaps, ab, t1, t2)) or not (0 <= l1 <= h1 <= 10**9 and 0 <= l2 <= h2 <= 10**9): return [11]
    if not 1 <= F <= 1000 or not 1 <= len(V) <= 100000 or any(n is not None and len(n) > 1000 for _, _, _, n in V): return [12]
    if not all(rng([i, o], 0, 10**6) and rng(w, 0, 10**6) for i, o, w, n in V): return [13]
    r = [0]
    for i, o, w, n in V:
        c = clean(n) if n is not None else ()
        if c in ((), O('no data')): ir = (None, i[1]) if i[1] else (bynum(i[0], l1, h1, t1), 0)
        else: ir = ({O('high'): 1, O('medium'): 2, O('low'): 3}[c], 0) if c in (O('high'), O('medium'), O('low')) else (None, 6)
        w = [(0, 0) if x[1] == 2 and ab else x for x in w]
        t = listfig(w, gaps, sum); k = sum(x[1] == 0 for x in w)
        wc = (None, t[1]) if t[1] else (bynum(t[0], l2, h2, t2), 0)
        s = (None, o[1]) if o[1] else (None, wc[1]) if wc[1] else (Q(o[0] + 10000 * PTS[wc[0]], 2), 0)
        r += out(s) + cls(ir) + cls(wc) + out(t) + [k]
    return r
GR = [((1, 2, 3), 0), ((4, 5, 6), 1), ((7, 8), 0), ((9, 10, 11), 1), ((12, 13, 14, 15), 0), ((16, 17, 18, 19), 1), ((20, 21), 1), ((22,), 1), ((23,), 1), ((18,), 1)]
def a322(q):
    far, near, le, lh = q['a']; V = q['v']; top = 20015114000
    if far not in (0, 1) or near not in (0, 1) or not (0 <= le <= top and 0 <= lh <= top): return [11]
    if not 1 <= len(V) <= 100000 or any(len(v) != 23 for v in V): return [12]
    if not all(rng(v, 0, top) for v in V): return [13]
    r = [0]
    for v in V:
        d = [listfig([v[c - 1] for c in g], near if n else far, min if n else max) for g, n in GR]
        e, h = d[:2]
        c = (None, e[1]) if e[1] else (None, h[1]) if h[1] else (3 if e[0] > le and h[0] > lh else 1 if e[0] < le and h[0] < lh else 2, 0)
        for x in d: r += out(x)
        r += cls(c) + [sum(v[c - 1][1] == 0 for c in g) for g, _ in GR]
    return r
def a326(q):
    g = q['a'][0]; V = q['v']
    if g not in (0, 1): return [11]
    if len(V) > 10**6 or any(n is not None and len(n) > 1000 for s, t, _ in V for n in (s, t)): return [12]
    if not rng([x[2] for x in V], 0, 10**7): return [13]
    def key(n):
        c = clean(n) if n is not None else ()
        return (1, ()) if c in ((), O('na'), O('n/a'), O('no data')) else (0, c)
    G = {}
    for i, (s, t, h) in enumerate(V): G.setdefault((key(s), key(t)), []).append((i + 1, h))
    r = [0]
    for k in sorted(G):
        l = G[k]; r += [l[0][0], len(l)] + out(listfig([h for _, h in l], g, sum)) + [sum(h[1] == 0 for _, h in l)]
    return r
OPS = {1: lambda a, b: a == b, 2: lambda a, b: a != b, 3: lambda a, b: a > b, 4: lambda a, b: a < b, 5: lambda a, b: a >= b, 6: lambda a, b: a <= b}
def look(layer, key, f):
    if layer is None: return (None, 1)
    h = {f(x) for x in layer if x[0] == key}
    if not h: return (None, 2)
    if len(h) > 1: return (None, 3)
    v = h.pop(); return (None, 4) if v is None else (v, 0)
def a319(q):
    by, op, lim, gaps, un, ab, W, F = q['a']; A, L, D = q['asked'], q['lists'], q['data']
    if any(x not in (0, 1) for x in (by, gaps, un, ab)) or op not in OPS or abs(lim) > 10**14 or not 1 <= W <= 100000: return [11]
    if not 1 <= F <= 1000 or (by == 0 and F != 1) or len(set(A)) < len(A): return [12]
    lo, hi = (0, 10**6) if by else (-10**14, 10**14)
    if any(not 1 <= a <= 10**9 for a in A) or any(k < 1 for k, _ in (L or [])) or any(k < 1 for k, _ in (D or [])) or not all(rng([(M, 4) if x is None else (x, 0) for x in xs], lo, hi) for _, xs in (D or [])): return [13]
    test = lambda c: (None, c[1]) if c[1] else (int(OPS[op](c[0], lim)), 0)
    known, marks = [], []; memo = {}
    byk = {}
    for x in (D or []): byk.setdefault(x[0], []).append(x)
    lk = {}
    for x in (L or []): lk.setdefault(x[0], []).append(x)
    for w in range(1, W + 1):
        l = look(None if L is None else lk.get(w, []), w, lambda x: None if x[1] is None else tuple(x[1])); known.append(l)
        dat = lambda k, j: look(None if D is None else byk.get(k, []), k, lambda x: x[1][j])
        if by:
            c = [dat(w, j) for j in range(F)]
            c = [(0, 0) if x[1] == 2 and ab else x for x in c]; m = test(listfig(c, gaps, sum))
        elif l[1]: m = (None, l[1])
        else:
            ts = [test(dat(v, 0)) for v in dict.fromkeys(v for v in l[0] if v >= 1)]
            mis = [t for t in ts if t[1]]
            m = (1, 0) if (1, 0) in ts else mis[0] if mis and un == 0 else (0, 0)
        marks.append(m)
    sets = [set(l[0]) if not l[1] else set() for l in known]
    figs = []
    for a in A:
        p = [m for s, m in zip(sets, marks) if a in s]
        figs.append((listfig(p, gaps, max), sum(m[1] == 0 for m in p), len(p)))
    r = [0]
    for m in marks: r += out(m)
    r += [sum(f[0] == (1, 0) for f in figs), sum(f[0] == (0, 0) for f in figs), sum(f[0][1] > 0 for f in figs), sum(l[1] > 0 for l in known)]
    for f, k, n in figs: r += out(f) + [k, n]
    return r
cw = lambda cells: [x for v, r in cells for x in ((M if v is None else v), r)]
bag = lambda n: [M] if n is None else [len(n), *n]
def line(q):
    k = q['k']; h = {324: 5, 322: 6, 326: 7, 319: 8}[k]; w = [h, k, *q['a']]
    if k == 324:
        w += [1, len(q['v'])]
        for i, o, c, n in q['v']: w += cw([i, o, *c]) + bag(n)
    elif k == 322:
        w += [1, len(q['v'])]
        for v in q['v']: w += [2 * len(v)] + cw(v)
    elif k == 326:
        w += [0, 0, 0, 1, len(q['v'])]
        for s, t, _ in q['v']: w += bag(s) + bag(t)
        w += [1, len(q['v'])]
        for *_, h in q['v']: w += cw([h])
    else:
        w += [1, len(q['asked']), *q['asked']]
        if q['lists'] is None: w += [0]
        else:
            w += [1, len(q['lists'])]
            for key, l in q['lists']: w += [key] + bag(l)
        if q['data'] is None: w += [0]
        else:
            w += [1, len(q['data'])]
            for key, xs in q['data']: w += [key] + cw([(None, 4) if x is None else (x, 0) for x in xs])
    return ' '.join(map(str, w))
ANS = {324: a324, 322: a322, 326: a326, 319: a319}
r = random
def cell(vals, p=.25): return (M, r.randint(1, 5)) if r.random() < p else (r.choice(vals), 0)
def name(pool): return None if r.random() < .15 else O(''.join(r.choice([c.upper(), c]) for c in r.choice(pool)))
def pad(n): return n if n is None or r.random() < .6 else O(''.join(r.choice(' -_\t\n\r') for _ in range(r.randint(0, 3)))) + n + O(r.choice(['', ' ', '--', '\r', '\xa0', '\u2014']))
def g324(big):
    F = r.choice([1, 2, 3, 5, 12, 40] + ([200, 1000] if big else [])); lim = lambda: tuple(sorted(r.choice([0, 1, 5, 99, 100, 300, 330000, 660000, 10**6, 10**9]) for _ in '12'))
    a, b = lim(), lim(); p = r.choice([0, 0, .02, .25, .9, 1]); hi = r.choice([1, 3, 60, 10**6])
    near = lambda x: max(0, min(10**6, x + r.randint(-1, 1)))
    V = []
    for _ in range(r.choice([1, 1, 2, 5] + ([300] if big else []))):
        w = [cell([0, hi, r.randint(0, hi)], p) for _ in range(F)]
        if r.random() < .3: w = [(near(r.choice(b)), 0)] + [cell([0], p) for _ in range(F - 1)]
        V.append((cell([near(r.choice(a)), 0, 10**6]), cell([r.randint(0, 10**6), 0, 10**6, 333333], .15), w, pad(name(['high', 'medium', 'low', 'no data', 'na', 'n/a', 'good', '', 'no  data', 'highest', 'hi gh', 'no data x', 'lo']))))
    return dict(k=324, a=[r.randint(0, 1), r.randint(0, 1), *a, r.randint(0, 1), *b, r.randint(0, 1), F], v=V)
def g322(big):
    T = 20015114000; le, lh = [r.choice([0, 1, 5, 2000000, 8000000, 999000000, T]) for _ in '12']; pool = [max(0, min(T, x + d)) for x in (le, lh, 999000000, r.randint(0, T)) for d in (-1, 0, 1)] + [0, T]
    return dict(k=322, a=[r.randint(0, 1), r.randint(0, 1), le, lh], v=[[cell(pool, p) for _ in range(23)] for p in [r.choice([0, 0, .05, .3, .9])] for _ in range(r.choice([1, 2, 4] + ([500] if big else [])))])
def g326(big):
    P = ['asha', 'asha nagar', 'asha  nagar', 'as', 'aba', 'na', 'n/a', 'no data', '', 'nada', 'n a', 'zz', '\xe9', 'asha1', 'no data 1']; ty = ['pond', 'check-dam', 'check dam', 'na', '', 'p', 'pond2']
    n = r.choice([0, 1, 2, 4, 9, 20] + ([1000, 3000] if big else [])); p = r.choice([0, .05, .3, .95]); wells = r.random() < .4
    return dict(k=326, a=[r.randint(0, 1)], v=[(pad(name(P)), None if wells else pad(name(ty)), cell([0, 1, 7, 10**7, r.randint(0, 10**7)], p)) for _ in range(n)])
def g319(big):
    by = r.randint(0, 1); W = r.choice([1, 2, 4, 7] + ([150] if big else [])); F = r.choice([1, 2, 5] + ([60, 1000] if big else [])) if by else 1; nv = r.choice([3, 6] + ([400] if big else []))
    lim = r.choice([0, 1, 99, 100, 101] if by else [0, -5, 170000, M, 10**14, -10**14]); clip = (lambda x: max(0, min(10**6, x))) if by else (lambda x: max(-10**14, min(10**14, x)))
    val = lambda p: None if r.random() < p else clip(lim + r.randint(-1, 1)) if r.random() < .7 else r.choice([0, 0, 1])
    p = r.choice([0, .1, .4, 1]); L = D = None
    if r.random() < .95:
        L = [(r.randint(1, W + 1), None if r.random() < .1 else [r.choice([r.randint(1, nv), r.randint(1, nv), r.choice([0, -3, M, 2 * 10**9, 10**20])]) if r.random() < .3 else r.randint(1, nv) for _ in range(r.choice([0, 1, 2, 5] + ([60] if big else [])))]) for _ in range(r.randint(0, W + 1))] if r.random() < .5 else [(w, [r.randint(1, nv) for _ in range(r.choice([1, 3] + ([80] if big else [])))]) for w in range(1, W + 1)]
        if L and r.random() < .2: x = r.choice(L); L.append((x[0], x[1] and r.choice([x[1], x[1] + [x[1][-1]], x[1][::-1]])))
    if r.random() < .95:
        K = W + 1 if by else nv + 1; D = [(k, [val(p) for _ in range(F)]) for k in range(1, K + 1) if r.random() < .8]
        if by and r.random() < .5 and F > 1: D = [(k, [clip(lim + r.randint(-1, 1))] + [0 if r.random() > p else None for _ in range(F - 1)]) for k, _ in D]
        if D and r.random() < .35: k, x = r.choice(D); y = list(x); y[r.randrange(F)] = r.choice([None, 0, 1]); D.append((k, y))
        r.shuffle(D)
    A = r.sample(range(1, nv + 4), r.randint(0, min(nv + 3, 200)));
    if r.random() < .1: A.append(10**9)
    return dict(k=319, a=[by, r.randint(1, 6), lim, r.randint(0, 1), r.randint(0, 1), r.randint(0, 1), W, F], asked=A, lists=L, data=D)
GEN = {324: g324, 322: g322, 326: g326, 319: g319}
def spoil(q):
    for _ in range(r.choice([1, 1, 2, 3])):
        t = r.randrange(4)
        if t == 0: i = r.randrange(len(q['a'])); q['a'][i] = r.choice([-1, 2, 7, 10**9 + 1, 20015114001, 10**14 + 1, 0])
        elif q['k'] != 319 and q['v']:
            i = r.randrange(len(q['v'])); bad = r.choice([(M, 6), (M, 0), (5, 4), (-1, 0), (10**7 + 1, 0), (20015114001, 0), (10**6 + 1, 0), (M, 5)]); v = q['v'][i]
            if q['k'] == 322:
                v = list(v)
                if t == 1: v.pop()
                elif v: v[r.randrange(len(v))] = bad
                q['v'][i] = v
            elif q['k'] == 326: q['v'][i] = (O('x' * 1001) if t == 1 else v[0], v[1], bad if t > 1 else v[2])
            else:
                w = list(v[2])
                if t == 3: w[r.randrange(len(w))] = bad
                q['v'][i] = (bad if t == 2 else v[0], v[1], w, O(' ' * 1001) if t == 1 else v[3])
        elif q['k'] == 319:
            if t == 1 and q['asked']: q['asked'].append(q['asked'][0])
            if t == 2: q['asked'].append(r.choice([0, -1, 10**9 + 1]))
            if t == 3 and q['data']: i = r.randrange(len(q['data'])); q['data'][i] = r.choice([(0, q['data'][i][1]), (q['data'][i][0], [r.choice([-1, 10**6 + 1, 10**14 + 1])] * len(q['data'][i][1]))])
    return q
def ok_shape(q): return q['k'] != 324 or all(len(c) == q['a'][8] for _, _, c, _ in q['v'])
def ok_shape2(q): return q['k'] != 319 or q['data'] is None or all(len(x) == q['a'][7] for _, x in q['data'])
if __name__ == '__main__':
    prog = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 6000; r.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 77); qs = []
    while len(qs) < N:
        k = r.choice(list(GEN)); q = GEN[k](r.random() < .03)
        if r.random() < .15: q = spoil(q)
        if ok_shape(q) and ok_shape2(q): qs.append(q)
    with tempfile.TemporaryDirectory() as d:
        open(d + '/i', 'w').write(''.join(line(q) + '\n' for q in qs)); p = subprocess.run([prog, d + '/i', d + '/o'], timeout=400); print('rc', p.returncode)
        got = open(d + '/o').read().split('\n')
    bad = 0; tally = {}
    for q, g in zip(qs, got):
        w = ANS[q['k']](q); key = q['k'], w[0]; tally[key] = tally.get(key, 0) + 1
        if ' '.join(map(str, w)) != g.strip():
            bad += 1
            if bad <= 5: print('DIFF', line(q)[:600], '\n want', w[:60], '\n got ', g[:300])
    print(len(qs), 'questions', bad, 'differ', sorted(tally.items()))
