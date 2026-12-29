#!/usr/bin/env python3
"""own.py PROGRAM COUNT SEED: entries 297, 300, 306 from the words of rule_1.md, beside the proved program."""
import random, subprocess, sys, tempfile, os
from fractions import Fraction as F
from math import floor
M = None; T = 10**14
def R(x): return floor(F(x)+F(1, 2))
def known(c): return c[1] == 0
def gone(cells): return next((r for v, r in cells if r), 0)
def bad(c, lo, hi):
    v, r = c
    return r not in range(6) or (v is M) != (r != 0) or (v is not M and not lo <= v <= hi)
def fig(r, x=0): return [M, r] if r else [R(x), 0]
def used_rows(rows, gaps):
    """(reason, used rows) of a list of rows of cells, by section 2."""
    if not rows: return 5, []
    ok = [[v for v, _ in x] for x in rows if not gone(x)]
    miss = gone([c for x in rows for c in x])
    return (0 if gaps == 1 and ok else miss), ok
def ratio(rows, gaps, scale=10**6):
    r, ok = used_rows(rows, gaps); b = sum(y for _, y in ok)
    if not r and b == 0: r = 5
    return fig(r, 0 if r else F(scale*sum(x for x, _ in ok), b))
def mk(vals, gaps, crit):
    r, ok = used_rows([[v] for v in vals], gaps); v = [x for x, in ok]; k = len(v)
    if r: return r, 0
    if k < 5: return 5, 0
    S = sum((v[j] > v[i])-(v[j] < v[i]) for i in range(k) for j in range(i+1, k))
    V = k*(k-1)*(2*k+5)-sum((v.count(x)-1)*(2*v.count(x)+5) for x in v)
    return 0, 0 if S == 0 or 18*(abs(S)-1)**2*10**8 <= crit*V else (1 if S > 0 else -1)
def e297(W, Y, a, sheds):
    gaps, *lim = a
    if gaps not in (0, 1) or any(l is M or not 0 <= l <= T for l in lim): return [11]
    if not (1 <= W <= 10**5 and 1 <= Y <= 100): return [12]
    if any(bad(c, -T, T) for s in sheds for c in s): return [13]
    one, two = [], []
    for s in sheds:
        r, ok = used_rows([[c] for c in s], gaps); v = [x for x, in ok]
        m = 0 if r else F(sum(v), len(v)); one += fig(r, sum(l <= m for l in lim)); two += [*fig(r, m), len(v)]
    return [0]+one+two
def e300(W, Y, a, sheds):
    if any(x is M or not 0 <= x <= 10**6 for x in a[:3]) or a[3] not in (0, 1): return [11]
    if not 1 <= W <= 10**5 or Y != 0: return [12]
    if any(bad(c, 0, 3 if i == 6 else 10**6) for s in sheds for i, c in enumerate(s)): return [13]
    one, two = [], []
    for tr, sh, kh, nk, d, t, cl in sheds:
        crops = [kh, nk, d, t] if a[3] else [kh, d, t]; rf = gone(crops); f = 0 if rf else sum(v for v, _ in crops)
        for c, l in ((tr, a[0]), (sh, a[1])): one += fig(c[1], known(c) and c[0] > l)
        if known(cl) and cl[0] in (0, 2): adv = [0, 0]
        elif not rf and f <= a[2]: adv = [0, 0]
        elif cl[1]: adv = [M, cl[1]]
        elif rf: adv = [M, rf]
        else: adv = [1, 0]
        one += adv; two += fig(rf, f)+fig(rf, f > a[2])
    return [0]+one+two
def e306(W, Y, a, sheds):
    w, filled, gaps, weeks, edge, on, crit = a
    if any(x is M for x in a) or not 1 <= w <= W or filled not in (0, 1) or gaps not in (0, 1) or not 0 <= weeks <= 100 or edge not in (0, 1) or on not in (0, 1, 2) or not 0 <= crit <= 10**9: return [11]
    if not (1 <= W <= 10**5 and 1 <= Y <= 100): return [12]
    S = [(s[0], [s[1+6*y:7+6*y] for y in range(Y)]) for s in sheds]
    if any(bad(ar, 0, T) or any(bad(c, 0, T if i < 4 else 100) for y in ys for i, c in enumerate(y)) for ar, ys in S): return [13]
    area, ys = S[w-1]; full = [y+1 for y in range(Y) if any(known(s[1][y][3]) and (filled or s[1][y][3][0]) for s in S)]; year = max(full, default=0)
    if year: cell = ys[year-1][3]
    else: cell = (M, 1 if all(y[3][1] == 1 for _, z in S for y in z) else 5)
    out = [0, year, *cell]
    # A figure of a step names itself first and then the area.
    r = cell[1] or area[1] or (0 if area[0] else 5); out += fig(r, 0 if r else F(10**6*cell[0], area[0]))
    for i in (1, 2): out += ratio([(y[i], area) for y in ys], gaps)
    lead = gone([c for y in ys for c in y[4:6]]) if gaps == 0 else 0
    G = [[], [], []]
    for y in ys: G[2 if gone(y[4:6]) else 0 if (y[4][0]+y[5][0] > weeks or edge == 0 and y[4][0]+y[5][0] == weeks) else 1].append((y[0], y[1]))
    share, land = [], []
    for g in G[:2]:
        r, ok = used_rows(g, gaps); r = lead or r; n = len(ok); A = sum(x for x, _ in ok); B = sum(x for _, x in ok)
        rs = r or (0 if A > 0 else 5); share.append((rs, 0 if rs else F(A-B, A))); land.append((r, 0 if r else F(A-B, n))); out += [*fig(rs, share[-1][1]*10**6), n, *fig(*land[-1])]
    tr, tv = mk([y[0] for y in ys], gaps, crit)
    d, o = land if on == 1 or on == 2 and not tr and tv == 1 else share
    r = (tr if on == 2 else 0) or d[0] or o[0]; out += fig(r, (d[1] > o[1])-(d[1] < o[1])); out += fig(tr, tv)+[len(g) for g in G]
    for y in range(Y):
        for i in range(3): out += ratio([(s[1][y][i], s[1][y][3]) for s in S], gaps)
    return out
E = {297: (e297, 0, 1), 300: (e300, 7, 0), 306: (e306, 1, 6)}
def make(r):
    e = r.choice([297, 300, 306, 306]); W = r.choice([0, 1, 1, 2, 2, 3, 4]) if r.random() < .1 else r.randint(1, 4); Y = 0 if e == 300 else r.choice([1, 2, 3, 5, 6, 7, 8]); miss = r.choice([0, 0, .03, .15, .5, .9]); ones = r.random() < .1
    if r.random() < .02: Y = r.choice([0, 1, 101, 100])
    small = r.choice([2, 5, 12, 60]); slope = r.choice([0, 0, 1, 2, -1, -2]); f = lambda: r.randint(0, 1)
    def c(lo, hi, y=0):
        if r.random() < miss: return (M, 1 if ones else r.randint(1, 5))
        x = r.random()
        if x < .02: return (r.choice([lo, hi, lo+1, hi-1]), 0)
        if x < .1: return (0, 0)
        return (max(lo, min(hi, r.randint(0, small)+slope*y*8+(-3 if lo < 0 else 0)+(20 if slope < 0 else 0)*2)), 0)
    if e == 297:
        a = [f(), *[r.choice([r.randint(0, 9), r.randint(0, 60), 0, T]) for _ in range(4)]]; s = [[c(-T, T, y) for y in range(Y)] for _ in range(W)]
    elif e == 300:
        a = [r.choice([r.randint(0, small), r.randint(0, 3*small), 0, 10**6]) for _ in range(3)]+[f()]; s = [[*[c(0, 10**6) for _ in range(6)], (M, r.randint(1, 5)) if r.random() < max(miss, .1) else (r.randint(0, 3), 0)]*max(1, Y > 1) for _ in range(W)]
        if Y: s = [[*x] for x in s]
    else:
        a = [r.randint(1, max(W, 1)), f(), f(), r.randint(0, 12), f(), r.randint(0, 2), r.choice([384145882, 384145882, 0, 10**9, 2*10**8])]
        wk = lambda: (M, r.randint(1, 5)) if r.random() < miss else (r.randint(0, 6), 0)
        s = [[c(0, T)]+[x for y in range(Y) for x in (c(0, T, y), c(0, T, y), c(0, T), c(0, T, y), wk(), wk())] for _ in range(W)]
    for _ in range(r.choice([0]*12+[1, 1, 2, 2, 3])):  # faults, also two at once
        k = r.random()
        if k < .5: i = r.randrange(len(a)); a[i] = r.choice([-1, M, 2, 3, T+1, 10**6+1, 101, 10**9+1])
        elif s and s[0]:
            i = r.randrange(W); j = r.randrange(len(s[i])); s[i][j] = r.choice([(-1, 0), (M, 0), (M, 6), (1, 2), (T+1, 0), (-T-1, 0), (10**6+1, 0), (4, 0), (101, 0), (M, -1)])
    return e, W, Y, a, s
def main():
    prog, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); q = [make(r) for _ in range(n)]; t = lambda x: 'M' if x is None else str(int(x))
    with tempfile.TemporaryDirectory() as d:
        i, o = os.path.join(d, 'i'), os.path.join(d, 'o')
        want = []
        with open(i, 'w') as h:
            for e, W, Y, a, s in q:
                h.write(' '.join(map(t, [17, e, W, Y, *a, *[z for x in s for c in x for z in c]]))+'\n'); once, per = E[e][1:]
                want.append([2] if any(len(x) != once+Y*per for x in s) else E[e][0](W, Y, a, s))
        subprocess.run([prog, i, o], check=True, capture_output=True); got = open(o).read().split('\n')[:-1]
    assert len(got) == n; wrong = 0; count = {}
    for x, w, g in zip(q, want, got):
        w = ' '.join(map(t, w)); k = (x[0], w if ' ' not in w else 'answered'); count[k] = count.get(k, 0)+1
        if w != g:
            wrong += 1
            if wrong < 4: print(x, '\n own ', w, '\n they', g)
    print(sorted(count.items())); print(wrong, 'of', n, 'differ'); return wrong
if __name__ == '__main__': sys.exit(bool(main()))
