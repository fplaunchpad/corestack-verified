import json, numpy as np, pathlib
D = pathlib.Path(__import__('os').environ['REPO']+'/native/build/whole/data'); J = json.load(open(D/'pixels.json')); src = np.fromfile(D/'pixels.bin', np.uint8); Y = len(J['years'])
Z = []
for w in J['windows']:
    h, W = len(w['ground']), w['width']; a = src[w['at']:w['at'] + Y*h*W].reshape(Y, -1); ins = a[0] != 254; assert all(((x != 254) == ins).all() for x in a)
    Z.append((a[:, ins], np.repeat(np.array(w['ground'], np.int64), W)[ins], h, W))
print(J['years'], len(Z), 'watersheds,', sum(((v < 1) | (v > 13)).sum() for v, *_ in Z), 'pixels without data; pixels', sum(v.shape[1] for v, *_ in Z))
def seasons(v, g):
    k = (v >= 1) & (v <= 13); s = np.isin(v, [8, 10, 11]); e = k[:8].all(0); o = []
    for j in range(Y):
        c = e & k[j]; a, u, A = 8*int(g[c & s[j]].sum()), int((s[:8, c] * g[c]).sum()), int(g[c].sum())
        o.append((0 if A == 0 or u == 0 else 2 if 4*a <= 3*u else 1 if 20*a < 17*u else 0, A/g.sum(), a/u if u else 0))
    return o
full = [seasons(v, g) for v, g, *_ in Z]
import collections
print('levels', collections.Counter(x[0] for z in full for x in z))
def gap(year, pick, name):
    n = other = zero = 0
    for (v, g, *_), f in zip(Z, full):
        v = v.copy(); v[year, pick(v.shape[1])] = 0; new = seasons(v, g); d = [x[0] != y[0] for x, y in zip(f, new)]; n += sum(d); other += sum(d) - d[year]
    print(name, 2017 + year, n, 'seasons,', other, 'of other years'); return n
third = lambda n: np.arange(n) < n/3
for y in range(9): gap(y, third, 'north third')
gap(2, lambda n: np.arange(n) <= .98*n, 'all but the south fiftieth')
r = []
for s in range(12):
    g = np.random.default_rng(s); r.append(gap(2, lambda n: g.random(n) < 1/3, f'a third scattered, seed {s}'))
print('scattered', sorted(r)); r = []
for s in range(6):
    g = np.random.default_rng(s); r.append(gap(8, lambda n: g.random(n) < 1/3, 'scattered 2025'))
