"""The table 'Missing in every season' of drought/README.md, from native/build/inputs and the pixels, with the rule written again."""
import json, numpy as np, pathlib
B = pathlib.Path(__import__('os').environ['REPO']+'/native/build'); I = B/'inputs'; rd = lambda n: np.fromfile(I/f'{n}.bin', '<i4').reshape(9, -1, 114)
R, N, S, K, V, M, On = map(rd, ('week_rain', 'week_normal', 'spi', 'spi_known', 'vci', 'mai', 'onset_week'))
u = json.load(open(I/'manifest.json'))['watersheds']; out = json.load(open(B/'whole/out.json')) 
from collections import Counter
src = np.fromfile(B/'whole/data/pixels.bin', np.uint8); J = json.load(open(B/'whole/data/pixels.json')); lev = {}
for w in J['windows']:
    h, W = len(w['ground']), w['width']; a = src[w['at']:w['at'] + 9*h*W].reshape(9, h, W); s = (np.isin(a, [8, 10, 11]).sum(2) * np.array(w['ground'], np.int64)).sum(1); t = int(s[:8].sum())
    lev[w['uid']] = [2 if 32*int(x) <= 3*t else 1 if 160*int(x) < 17*t else 0 for x in s]
def cls(t, a): a = sorted(a); return 0 if not t else 3 if a[1] == 2 and a[0] >= 1 else 2 if a[1] >= 1 else 1
def trig(j, i, k, low):
    r, n = R[j, 18+k:22+k, i], N[j, 18+k:22+k, i]; assert min(r) >= 0 <= min(n)
    return (2*r < n).all() or (sum(n) > 0 and 5*sum(r) <= 2*sum(n)) or low
name = ('share', 'vci and mai', 'spi'); C = {n: Counter() for n in name}; total = Counter(); diff = 0
for i, uid in enumerate(u):
    for j in range(9):
        o = On[j, 0, i]; o = 99 if o < 0 or o > 43 else max(o, 19) - 19
        W = {n: [] for n in name}; T = []
        for k in range(22):
            v, m = V[j, k, i], M[j, k, i]; assert v >= 0 <= m and K[j, k, i] == 1
            v, m = (2 if v < 4000 else 1 if v < 6000 else 0), (2 if m <= 5000 else 1 if m <= 7500 else 0); l = lev[uid][j]; low = S[j, k, i] < -15000; t = k >= o and trig(j, i, k, low)
            T.append(cls(t, (v, m, l)))
            W['share'].append((cls(t, (v, m, 0)), cls(t, (v, m, 2)))); W['vci and mai'].append((cls(t, (0, 0, l)), cls(t, (2, 2, l))))
            W['spi'].append((cls(k >= o and trig(j, i, k, False), (v, m, l)), cls(k >= o, (v, m, l))))
        diff += T != out[uid]['drought'][j]['windows']
        lab = lambda x: [max(x[max(0, w-3):min(w, 21)+1]) for w in range(25)]
        for n in name:
            a, b = [x for x, _ in W[n]], [y for _, y in W[n]]; C[n]['windows'] += sum(x == y for x, y in zip(a, b)); C[n]['milder windows'] += sum(x < y for x, y in zip(a, T))
            a, b, t = lab(a), lab(b), lab(T); C[n]['weeks'] += sum(x == y for x, y in zip(a, b)); C[n]['milder weeks'] += sum(x < y for x, y in zip(a, t))
print('seasons with other windows than out.json', diff); [print(n, dict(c)) for n, c in C.items()]
