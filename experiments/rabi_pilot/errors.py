"""How many errors of CoRE Stack's map are among the first fields of each ranking. Says what protocol.md fixes. usage: errors.py [test]

`test` puts made-up labels in place of the survey's: a hidden rule on the Sentinel series decides them, and B has to find its errors and P not."""
import pathlib, sys, numpy as np
from concurrent.futures import ProcessPoolExecutor
from scipy.stats import rankdata
import compare as c
D = c.D; TEST = 'test' in sys.argv; field, region, f = c.field, c.region, c.f; km = np.stack([f['x'], f['y']], 1) / 100.
block = f['zone'].astype(int) * 10**6 + (km[:, 0] // 20).astype(int) * 1000 + (km[:, 1] // 20).astype(int); CHECKED = (50, 100, 250, 500); second = c.second; gap = 5.

def tessera(year):
    """Mean of the embeddings over all pixels of a field, from the pieces of fetch_all.py."""
    p = np.load(D / 'pixels.npz'); z, x, y = p['zone'].astype(int), np.floor(p['x']).astype(int) - 16384, 933887 - np.floor(p['y']).astype(int); v = np.full((len(z), 128), np.nan, 'f4'); seen = 0
    for name in sorted((D / 'tessera_all').glob(f'{year}_*.npz')):
        e = np.load(name); zone = int(name.name.split('_')[1]); place = {(a, b): i for i, (a, b) in enumerate(zip(e['col'].tolist(), e['row'].tolist())) if e['found'][i]}
        at = np.array([place.get(k, -1) for k in zip((x // 32).tolist(), (y // 32).tolist())]); m = np.flatnonzero((at >= 0) & (z == zone)); i, r, q = at[m], y[m] % 32, x[m] % 32
        s = e['scales'][i, r, q]; ok = np.isfinite(s) & (s > 0); v[m[ok]] = e['embeddings'][i, :, r, q][ok] * s[ok, None]; seen += len(m)
    print(f'TESSERA {year}: {seen / len(z):.1%} of the pixels of fields are in the pieces, {np.isfinite(v[:, 0]).mean():.1%} have numbers'); return c.by_field(p['field'], v.astype(float))

def near(a, b):
    """True for each field of a with one of b within the gap, in the same zone."""
    d = np.hypot(*(km[a][:, None] - km[b][None]).transpose(2, 0, 1)); return ((d < gap) & (f['zone'][a][:, None] == f['zone'][b][None])).any(1)
def chances(X, goal, use, k, elsewhere):
    """The chance that a field is cropped, from a model that saw no field of its square or near it. NaN without enough training fields."""
    test = np.flatnonzero(use & (region == k)); out = np.full(len(test), np.nan); part = np.zeros(len(test), int) if elsewhere else c.folds(block[test], 0)
    for j in np.unique(part):
        b = test[part == j]
        if elsewhere: a = np.flatnonzero(use & (region != k))
        else: a = test[part != j]; a = a[~near(a, b)]
        g = goal[a]
        if min(g.sum(), (1 - g).sum()) >= 10: out[part == j] = 1 / (1 + np.exp(-np.clip(c.learn(X[a], g, block[a], X[b]), -35, 35)))
    return out
def job(a): return chances(*a)
def found(rank, wrong, n, draws=200):
    """Expected errors in the first n: a tie at the limit is broken at random, which gives every field of the tie the same chance."""
    r = np.where(np.isfinite(rank), rank, -1.); o = np.sort(r)[::-1][n - 1]; sure, tie = r > o, r == o; return wrong[sure].sum() + wrong[tie].mean() * (n - sure.sum())

def table(use, version, title, features, truth, elsewhere, pool):
    share = second[:, version]; map_ = (share > .5).astype(float); wrong = (map_ != truth).astype(float); ok = use & np.isfinite(share); print(f'\n{title}')
    jobs = {(n, k): pool.submit(job, (X, map_ if n == 'C' else truth, ok, k, elsewhere)) for n, X in features.items() for k in range(4)}
    for k in range(4):
        i = np.flatnonzero(ok & (region == k)); w = wrong[i]; ranks = {'V v3 against v4': np.abs(second[i, 0] - second[i, 1]), 'M near one half': -np.abs(share[i] - .5) + 1}
        lost = {}
        for n in features:
            p = jobs[n, k].result(); ranks[n] = np.where(map_[i] == 1, 1 - p, p); lost[n] = int(np.isnan(p).sum())
        if 'B' in ranks and 'D' in ranks:
            order = lambda s: rankdata(np.where(np.isfinite(s), s, -1)); ranks['BD'] = order(ranks['B']) + order(ranks['D'])
        size = [n for n in CHECKED if 2 * n <= len(i)]; print(f'{c.NAME[k]}: {len(i)} fields, {int(w.sum())} errors ({w.mean():.0%}), {len(np.unique(block[i]))} squares'); print(' ' * 18 + ''.join(f'{n:>13}' for n in size))
        print(f'{"R random":18}' + ''.join(f'{n * w.mean():>7.0f} {n / len(i):>4.0%} ' for n in size))
        for n, s in ranks.items(): print(f'{n:18}' + ''.join(f'{found(s, w, m):>7.0f} {found(s, w, m) / max(w.sum(), 1):>4.0%} ' for m in size) + (f'   {lost[n]} fields without a number' if lost.get(n) else ''))
        if 'D' in ranks and 250 in size:
            u, q = np.unique(block[i], return_inverse=True); where = [np.flatnonzero(q == j) for j in range(len(u))]; g = np.random.default_rng(1); pairs = {n: [] for n in ('B', 'P', 'V v3 against v4', 'R') if n in ranks or n == 'R'}
            for _ in range(2000):
                j = np.concatenate([where[a] for a in g.integers(0, len(u), len(u))]); m = round(250 * len(j) / len(i)); d = found(ranks['D'][j], w[j], m)
                for n in pairs: pairs[n].append((d - (m * w[j].mean() if n == 'R' else found(ranks[n][j], w[j], m))) * 250 / m)
            for n, v in pairs.items(): print(f'  D less {n} among 250: {found(ranks["D"], w, 250) - (250 * w.mean() if n == "R" else found(ranks[n], w, 250)):+.0f} errors, 95% from {np.percentile(v, 2.5):+.0f} to {np.percentile(v, 97.5):+.0f}')

if __name__ == '__main__':
    crop, truth = f['crop'], c.truth; main = ~np.isin(crop, [6, 36]); features = {'B': c.s2, 'P': c.place}
    if TEST:
        s = np.nan_to_num(c.s2); g = np.random.default_rng(5); s = (s - s.mean(0)) / (s.std(0) + 1e-9); truth = (s @ g.normal(size=s.shape[1]) + g.normal(size=len(s)) > 0).astype(float); features['D'] = g.normal(size=(len(s), 128)); print('MADE-UP LABELS: a test of the program and no result')
    else: a, b = tessera(2021), tessera(2022); features |= {'D': np.concatenate([a, b], 1), 'D21': a, 'D22': b, 'C': np.concatenate([a, b], 1)}
    all_ = np.ones(len(field), bool)
    with ProcessPoolExecutor(4) as pool:
        for use, version, title, elsewhere in ((main, 1, 'MAIN: map v4, without rice and sugarcane', False), (all_, 1, 'Map v4, all fields', False), (main, 0, 'Map v3, without rice and sugarcane', False), (main, 1, 'Map v4, trained in the other three regions', True)):
            table(use, version, title, features, truth, elsewhere, pool)
            if TEST: break
