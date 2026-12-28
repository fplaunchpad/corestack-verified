"""Does the winter of the survey do better than another one? Says what protocol_season.md fixes. usage: season.py [test]
`test` uses the inputs of 2021-22 for both winters, the second with the fields of a square mixed, and made-up labels from Sentinel."""
import sys, numpy as np, errors as e, compare as c, stronger as s
from concurrent.futures import ProcessPoolExecutor
TEST = 'test' in sys.argv; use = ~np.isin(c.f['crop'], [6, 36]); map_ = (c.second[:, 1] > .5).astype(float); SEEDS = range(5)

def sentinel(ending):
    """Six bands and three indices of Sentinel-2, and Sentinel-1, by month."""
    q, r = np.load(e.D / f'earth_s2{ending}.npz'), np.load(e.D / f'earth_s1{ending}.npz'); n = q['names'].tolist(); v = np.where(q['values'] < -9000, np.nan, q['values']).astype(float)
    g = {b: v[:, [n.index(k) for k in n if k.startswith(b + '_')]] for b in ('B3', 'B4', 'B8', 'B11')}; assert (q['pixel'] == np.load(e.D / 'earth_s2.npz')['pixel']).all() and all(a.shape[1] == 12 for a in g.values())
    pairs = [(g[a] - g[b]) / (g[a] + g[b]) for a, b in (('B8', 'B4'), ('B8', 'B11'), ('B3', 'B8'))]
    return np.concatenate([c.by_field(q['field'], np.concatenate([*pairs, v], 1)), c.by_field(r['field'], r['values'].astype(float))], 1)
def scores(l, truth, i, j=None):
    """Mean over the divisions: errors among 250, scaled for a draw of another size, and the area under the ROC curve."""
    j = np.arange(len(i)) if j is None else j; m = round(250 * len(j) / len(i)); y, a = truth[i][j], map_[i][j]; w = (a != y).astype(float); out = []
    for p in l: q = p[j]; out.append((e.found(np.where(a == 1, 1 - q, q), w, m) * 250 / m, c.auc(np.nan_to_num(q, nan=.5), y)))
    return np.mean(out, 0)
if __name__ == '__main__':
    truth = c.truth
    if TEST:
        a = sentinel(''); g = np.random.default_rng(5); z = np.nan_to_num((a - np.nanmean(a, 0)) / (np.nanstd(a, 0) + 1e-9)); truth = (z @ g.normal(size=z.shape[1]) + 5 * g.normal(size=len(z)) > 0).astype(float); mixed = a.copy()
        for b in np.unique(e.block): k = np.flatnonzero(e.block == b); mixed[k] = a[g.permutation(k)]
        F = {'Sentinel right': a, 'Sentinel wrong': mixed}; pairs = [('Sentinel right', 'Sentinel wrong')]; print('MADE-UP LABELS: a test of the program and no result')
    else:
        T = {y: e.tessera(y) for y in (2019, 2020, 2021, 2022)}
        F = {'TESSERA 2021 and 2022': np.concatenate([T[2021], T[2022]], 1), 'TESSERA 2019 and 2020': np.concatenate([T[2019], T[2020]], 1), 'Sentinel 2021-22': sentinel(''), 'Sentinel 2019-20': sentinel('_2019')} | {f'TESSERA {y}': T[y] for y in T}
        pairs = [('TESSERA 2021 and 2022', 'TESSERA 2019 and 2020'), ('Sentinel 2021-22', 'Sentinel 2019-20')]
    c.truth = truth
    with ProcessPoolExecutor(4, initializer=s.labels, initargs=(truth,)) as pool:
        for k in (3, 1, 2):
            i = np.flatnonzero(use & (e.region == k)); w = map_[i] != truth[i]; print(f'\n{c.NAME[k]}: {len(i)} fields, {int(w.sum())} errors, random {250 * w.mean():.0f}\n{"":24}errors among 250   area under the ROC curve')
            jobs = {n: [pool.submit(s.one, (X, k, z)) for z in SEEDS] for n, X in F.items()}; got = {n: [j.result() for j in l] for n, l in jobs.items()}
            for n, l in got.items(): a, b = scores(l, truth, i); print(f'{n:24}{a:16.0f}{b:27.2f}')
            u, q = np.unique(e.block[i], return_inverse=True); where = [np.flatnonzero(q == b) for b in range(len(u))]
            for a, b in pairs:
                g = np.random.default_rng(1); d = []
                for _ in range(2000): j = np.concatenate([where[x] for x in g.integers(0, len(u), len(u))]); d.append(scores(got[a], truth, i, j) - scores(got[b], truth, i, j))
                m = scores(got[a], truth, i) - scores(got[b], truth, i); lo, hi = np.nanpercentile(d, [2.5, 97.5], 0); print(f'  {a} less {b}: {m[0]:+.0f} errors (95% {lo[0]:+.0f} to {hi[0]:+.0f}), area {m[1]:+.3f} ({lo[1]:+.3f} to {hi[1]:+.3f})')
