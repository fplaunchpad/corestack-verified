"""Compares fillnodata of rasterio, called as the project calls it, with the words of section 2 on fractions, without rounding to a scale."""
import numpy as np, random, math, sys
from rasterio.fill import fillnodata
r = random.Random(3); c = dict(plain=0, tied=0, last=0, last_twice_words=0, last_all=0, reach0=0, col1=0); bad = dict.fromkeys(c, 0); ex = None
def quarter(ok, v, i, j, R, own_right=False):
    H, W = ok.shape; out = []; tie = False
    for right, low in ((0,0),(0,1),(1,0),(1,1)):
        best = None
        for s in range(0, W+1):
            for x in ({i+s} if right else {i-s}):
                if right and s == 0 and not own_right: continue
                if right and own_right and s == 1: x = i
                elif right and s == 0: continue
                if not 0 <= x < W: continue
                ys = [y for y in range(H) if ok[y, x] and (y > j if low else y <= j)]
                if not ys: continue
                y = min(ys) if low else max(ys); n = (x-i)**2+(y-j)**2
                if best and n == best[0]: tie = True
                if best is None or n < best[1]: d = math.sqrt(n); best = (n, d*d, d, float(v[y, x]))
        out.append(best if best and best[0] <= R*R else None)
    return out, tie
def value(b):
    b = [x for x in b if x]; return sum(x[3]/x[2] for x in b)/sum(1/x[2] for x in b) if b else 0.0
for t in range(1500):
    W, H = r.randint(1, 14), r.randint(1, 14); f = r.choice([.03, .1, .3, .6]); v = np.array([[r.uniform(0, 9) for _ in range(W)] for _ in range(H)], 'float32')
    ok = np.array([[r.random() < f for _ in range(W)] for _ in range(H)])
    if not ok.any(): continue
    w = v.copy(); w[~ok] = 0; R = r.choice([max(W, H)]*2+[1, 2, 3, 5]); g = fillnodata(w, mask=ok.astype('uint8'), max_search_distance=float(R), smoothing_iterations=0)
    for j in range(H):
        for i in range(W):
            if ok[j, i]: assert g[j, i] == v[j, i]; continue
            b, tie = quarter(ok, v, i, j, R); e = value(b); same = lambda e: abs(g[j, i]-e) <= 2e-6*max(1, abs(e))
            if i == W-1 and W > 1:
                c['last'] += 1; bad['last'] += not same(e)
                b2, _ = quarter(ok, v, i, j, R, True); c['last_all'] += 1; bad['last_all'] += not same(value(b2))
                # as the words say it: the nearest cell above counts twice, and so does that below
                c['last_twice_words'] += 1; wd = value(b+[b[0], b[1]])
                if not same(wd):
                    bad['last_twice_words'] += 1

            else: k = 'col1' if W == 1 else 'tied' if tie else 'plain' if any(b) else 'reach0'; c[k] += 1; bad[k] += not same(e)
print(c, bad)
s = {}
for x in range(0, 301):
    for y in range(0, 301): s.setdefault(x*x+y*y, set()).add((x, y))
for name, pred in (('up to 300 each way', lambda n: True), ('n <= 300^2', lambda n: n <= 90000)):
    t = [n for n, l in s.items() if n and len(l) > 1 and pred(n)]; print(name, len(t), sum(math.sqrt(n)*math.sqrt(n) > n for n in t))
print({n: ('row' if math.sqrt(n)*math.sqrt(n) > n else 'column') for n in (1, 2, 4, 5, 9, 10, 13, 20, 40)})
