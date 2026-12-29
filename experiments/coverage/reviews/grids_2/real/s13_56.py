"""Items 5 and 6: most frequent class of the years, and soil values on cropped land, through sections 6 and 7. Real land cover of 10 m; the soil value is topsoil
organic carbon of pipelines/E (331 m), as nitrogen is not here."""
from common13 import *
import numpy as np, rasterio, pickle
from rasterio.features import rasterize
from shapely import wkt
A = {}
for y in range(2017, 2026):
    with rasterio.open(INDIA / f'{y}.tif') as r: A[y] = r.read(1); T = r.transform; H, W_ = r.shape
F = json.load(open(INDIA / 'watersheds.json'))['features']; WS = rasterize([(f['geometry'], k + 1) for k, f in enumerate(F)], (H, W_), transform=T, dtype='int32')
pick = np.zeros((H, W_), bool); pick[2::5, 2::5] = True; at = (WS > 0) & pick; st = {y: a[at].astype(int) for y, a in A.items()}; n = at.sum(); print('pixels, every fifth of a row and of a column', n)
def mode(ys, tie, gaps='skip'):
    L = [[None if v == 0 else int(v) for v in p] for p in zip(*[st[y] for y in ys])]; out = []; tied = []
    for a in ask(*[M.years(gaps, tie, len(ys), L[k:k + 20000]) for k in range(0, len(L), 20000)]):
        assert a[0] == 0; k = 1
        while k < len(a):
            c = a[k + 1] if a[k] else 0; k += 2 if a[k] else 1; out.append(c); tied.append(a[k + 2]); k += 3
    return np.array(out), np.array(tied)
crop = lambda c: np.isin(c, [8, 9, 10, 11])
for ys in ((2023, 2024, 2025), (2022, 2023, 2024, 2025), tuple(range(2017, 2026))):
    r = {t: mode(ys, t) for t in ('low', 'middle', 'late', 'none')}; print(ys, 'tied', f'{100 * r["low"][1].mean():.1f}%', {t: dict(crops=f'{100 * crop(c).mean():.1f}%', trees=f'{100 * (c == 6).mean():.1f}%', shrubs=f'{100 * (c == 12).mean():.1f}%', missing=f'{100 * (c == 0).mean():.2f}%') for t, (c, _) in r.items()})
    last = st[ys[-1]]; m = r['low'][0]; print('   trees by the mode that are not trees in the last year', f'{100 * ((m == 6) & (last != 6)).sum() / (m == 6).sum():.1f}%', ' crops in every year but no single class: tied among crops only', f'{100 * (np.all([crop(st[y]) for y in ys], axis=0) & (r["low"][1] == 1)).mean():.1f}%')
    cropped_most = sum(crop(st[y]) for y in ys) * 2 > len(ys); print('   crops in most years, but the most frequent class is no crop', f'{100 * (cropped_most & ~crop(m)).mean():.2f}% of the land,', f'{100 * (cropped_most & ~crop(m)).sum() / cropped_most.sum():.1f}% of such land; class then', dict(zip(*[v.tolist() for v in np.unique(m[cropped_most & ~crop(m)], return_counts=True)])))
with rasterio.open(PIPE / 'E/topsoilOC.tif') as r: S = r.read(1); TS = r.transform
print('soil map', S.shape, 'different values', np.unique(S[S > 0]).tolist()[:12]); m = mode((2023, 2024, 2025), 'low')[0]
yy, xx = np.nonzero(at); lon, lat = T.c + (xx + .5) * T.a, T.f + (yy + .5) * T.e; c, r_ = np.floor((lon - TS.c) / TS.a).astype(int), np.floor((lat - TS.f) / TS.e).astype(int); soil = S[r_, c]; w = WS[at]; rows = []
for k, f in enumerate(F):
    i = w == k + 1
    if not i.any(): continue
    v = [round(float(s) * 10 ** 6) for s in soil[i]]; a, = ask(M.soil([8, 9, 10, 11], v, [None if q == 0 else int(q) for q in m[i]])); five = a[-5:]; on = crop(m[i]); tree = np.isin(m[i], [6, 12, 13])
    rows.append((five[0] / i.sum(), five[0], len({(p, q) for p, q in zip(r_[i][on], c[i][on])}), len(np.unique(soil[i][on])), len(np.unique(soil[i])), soil[i][on].mean() if on.any() else None, soil[i][tree].mean() if tree.any() else None, f['properties'].get('uid')))
rows.sort(key=lambda t: t[0]); print('share of crops, pixels, soil pixels under them, different values there, in the watershed, mean on crops, on trees and shrubs'); [print('  ', *(f'{v:.3f}' if isinstance(v, float) or isinstance(v, np.floating) else v for v in t)) for t in rows[:4] + rows[-2:]]
print('watersheds', len(rows), 'with one soil value on all crops', sum(t[3] == 1 for t in rows), 'mean of the crops equal to that of trees and shrubs', sum(t[5] is not None and t[6] is not None and abs(t[5] - t[6]) < 1e-9 for t in rows))
