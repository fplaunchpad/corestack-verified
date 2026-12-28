"""The nine published maps of Chintamani: do they look like the output of v4, and what a second run would change."""
import itertools, numpy as np, rasterio, project as P, rule as R
L = np.stack([rasterio.open(P.ROOT / f'native/build/india/{y}.tif').read(1) for y in range(2017, 2026)])
ok = (L > 0).all(0); print('pixels', ok.sum(), 'with a gap in some years only', ((L > 0).any(0) & ~ok).sum())
X = L[:, ok]; v4 = P.v4(); g = v4.group_classes(X); n = X.shape[1]
print('single years that the table allows, 2018 to 2024:', [int(((g[t-1] == g[t+1]) & (g[t] != g[t-1]) & v4.allow_flip(g[t-1], g[t])).sum()) for t in range(1, 8)])
print('single years that the table does not allow:', [int(((g[t-1] == g[t+1]) & (g[t] != g[t-1]) & ~v4.allow_flip(g[t-1], g[t])).sum()) for t in range(1, 8)])
code = lambda a: sum(a[i].astype(int) * 14 ** i for i in range(len(a)))
S = {}
for y in itertools.product(R.KINDS, repeat=6): S.setdefault(tuple(R.six_kinds(y))[:5], y)
image = np.array(sorted(code(np.array(k)) for k in S))
print('years 2017 to 2021 that the six-year rule can give:', int(np.isin(code(g[:5]), image).sum()), 'of', n, ';', len(image), 'of', 8 ** 5, 'histories of five years can be given')
for s in range(1, 4): print('   the same for five years from', 2017 + s, int(np.isin(code(g[s:s+5]), image).sum()))
pat = v4.detect_doublets(list(g[:6])); print('pairs that the rule would remove in 2017-2022:', int((pat > 0).sum()))
c = list(np.full_like(X[:6], 9)); out = np.stack(v4.correct_block_6yr(list(X[:6]), c)); d = v4.group_classes(out) != g[:6]
print('second six-year run on the published 2017-2022 changes pixels', int(d.any(0).sum()), 'by year', d.sum(1).tolist())
print('kinds that change from one year to the next, %:', [round(100 * float((g[t] != g[t+1]).mean()), 2) for t in range(8)])
print('trees (6) before, no trees (6 or 13) after, % of pixels:', [round(100 * float(((g[t] == 6) & (g[t+1] != 6) & (g[t+1] != 13)).mean()), 3) for t in range(8)])
print('6 <-> 13 from year to year, %:', [round(100 * float((((g[t] == 6) & (g[t+1] == 13)) | ((g[t] == 13) & (g[t+1] == 6))).mean()), 2) for t in range(8)])
# a pair of equal odd years between equal years is left
print('A A X X A A or A X X A A, allowed, places of the first X 2018-2021:', [int(((g[t-1] == g[t+2]) & (g[t] == g[t+1]) & (g[t] != g[t-1]) & v4.allow_flip(g[t-1], g[t])).sum()) for t in range(1, 7)])
# 2025 is not compared with a later year: in how many pixels could it change?
a = (g[7] != g[8]) & v4.allow_flip(g[7], g[8]); print('2025 can still become the kind of 2024: pixels', int(a.sum()), 'of', n, round(100 * float(a.mean()), 2), '%')
for t in range(1, 8): 
    b = (g[t-1] != g[t]) & v4.allow_flip(g[t-1], g[t]); print('   the same for', 2017 + t, round(100 * float(b.mean()), 2), '%', end=';')
print()
s2 = (g[0] == g[2]) & (g[1] != g[0]) & v4.allow_flip(g[0], g[1]); s5 = (g[3] == g[5]) & (g[4] != g[3]) & v4.allow_flip(g[3], g[4])
print('pixels with a single year left', int((s2 | s5).sum()), 'of', n)
for t, s in ((1, s2), (4, s5)):
    k, c = np.unique(g[t - 1][s].astype(int) * 100 + g[t][s], return_counts=True)
    print('  ', 2017 + t, 'most often (kind around, kind left, pixels):', [(int(k[i]) // 100, int(k[i]) % 100, int(c[i])) for i in np.argsort(-c)[:5]])
