"""How few surveyed fields are enough to find the errors of a map? Says what protocol_fields.md fixes.
usage: visits.py winter | test | run      winter: the first check, test: the second, run: the result"""
import sys, numpy as np, errors as e, compare as c, stronger as s, season
from concurrent.futures import ProcessPoolExecutor
use = ~np.isin(c.f['crop'], [6, 36]); map_ = (c.second[:, 1] > .5).astype(float); FIRST, BUDGETS, SURVEYS, DRAWS = (10, 25, 50, 100, 150), (100, 250, 500), 100, 2000
NAMES = {'S': 'S TESSERA', 'S+': 'S+ Sentinel', 'P': 'P position'}

def survey(k, n, d):
    """The places, within the region, of the n fields of survey d."""
    return np.random.default_rng([k, n, d]).choice(int((use & (e.region == k)).sum()), n, replace=False)
def class_first(m, w, a, g):
    """1 for the fields in the class of the map with the higher share of errors among the fields a, else 0."""
    share = [(w[a][m[a] == q].sum() + 1) / ((m[a] == q).sum() + 2) for q in (0, 1)]; worse = g.integers(2) if share[0] == share[1] else int(share[1] > share[0]); return (m == worse).astype(float)
def ranks(job):
    """The number of each field of the region for one survey: by the class of the map, and by each model. And whether there was a model."""
    k, n, d, truth, features = job; i = np.flatnonzero(use & (e.region == k)); m, t = map_[i], truth[i]; w = (m != t).astype(float); a = survey(k, n, d); out = {'F': class_first(m, w, a, np.random.default_rng([k, n, d, 7]))}
    enough = min(t[a].sum(), (1 - t[a]).sum()) >= 2; share = (t[a].sum() + 1) / (n + 2)
    for name, X in features.items():
        if not enough: out[name] = out['F']; continue
        z = c.learn(X[i][a], t[a], e.block[i][a], X[i]); p = 1 / (1 + np.exp(-np.clip(z, -35, 35))); p = p * share / (p * share + (1 - p) * (1 - share)); out[name] = np.where(m == 1, 1 - p, p)
    return a, out, enough
def total(r, w, a, N):
    """Errors in N visits: those among the fields a, and those among the next ones by r."""
    rest = np.ones(len(w), bool); rest[a] = False; return w[a].sum() + e.found(r[rest], w[rest], N - len(a))
def drawn(r, w, visited, j, n, N):
    """The same for a draw j of the fields of a region, brought back to n and N - n visits."""
    v = visited[j]; q = j[~v]; m = max(1, round((N - n) * len(q) / (len(w) - n))); return n * (w[j[v]].mean() if v.any() else w.mean()) + e.found(r[q], w[q], m) * (N - n) / m
def table(k, truth, features, pool, first=FIRST):
    i = np.flatnonzero(use & (e.region == k)); w = (map_[i] != truth[i]).astype(float); budgets = [N for N in BUDGETS if 2 * N <= len(i)]; plans = ['F', *features]
    print(f'\n{c.NAME[k]}: {len(i)} fields, {int(w.sum())} errors'); got = {n: list(pool.map(ranks, [(k, n, d, truth, features) for d in range(SURVEYS)], chunksize=5)) for n in first}
    for N in budgets:
        print(f'  Errors in {N} visits, random {N * w.mean():.0f}\n    first fields' + ''.join(f'{NAMES.get(q, "F class first"):>15}' for q in plans) + '   without a model')
        for n in first:
            if n < N: print(f'{n:16}' + ''.join(f'{np.mean([total(o[q], w, a, N) for a, o, _ in got[n]]):15.0f}' for q in plans) + f'{sum(not x for *_, x in got[n]):12}')
    print('  Visits to find half of the errors, 50 fields first: ' + ', '.join(f'{q} {next((N for N in range(60, len(i), 10) if np.mean([total(o[q], w, a, N) for a, o, _ in got[50]]) >= w.sum() / 2), "-")}' for q in plans) + f', random {len(i) // 2}')
    u, z = np.unique(e.block[i], return_inverse=True); where = [np.flatnonzero(z == b) for b in range(len(u))]; result = {}
    for n in first:
        g = np.random.default_rng(1); v = []
        for _ in range(DRAWS):
            a, o, _x = got[n][g.integers(SURVEYS)]; seen = np.zeros(len(i), bool); seen[a] = True; j = np.concatenate([where[b] for b in g.integers(0, len(u), len(u))]); v.append([drawn(o[q], w, seen, j, n, 250) for q in plans])
        v = np.array(v); at = {q: np.mean([total(o[q], w, a, 250) for a, o, _ in got[n]]) for q in plans}
        for x, y in [(q, 'F') for q in features] + [(q, 'P') for q in features if q != 'P' and 'P' in features]:
            lo, hi = np.percentile(v[:, plans.index(x)] - v[:, plans.index(y)], [2.5, 97.5]); result[n, x, y] = at[x] - at[y], lo, hi
    print('  Difference among 250 visits, with 95% interval'); pairs = list(dict.fromkeys((x, y) for _, x, y in result)); print('    first fields' + ''.join(f'{x + " less " + y:>22}' for x, y in pairs))
    for n in first: print(f'{n:16}' + ''.join('{:>+8.0f} ({:+.0f} to {:+.0f})'.format(*result[n, x, y]).rjust(22) for x, y in pairs))
    return result
def winter(pool):
    print('Cropped against fallow, Uttar Pradesh, full Sentinel series, area under the ROC curve, mean of five divisions'); i = np.flatnonzero(use & (e.region == 3)); y = c.truth[i]
    got = {n: list(pool.map(s.one, [(season.sentinel(n), 3, z) for z in range(5)])) for n in ('', '_2020', '_2019')}; score = lambda n, j: np.mean([c.auc(np.nan_to_num(p[j], nan=.5), y[j]) for p in got[n]]); every = np.arange(len(i))
    for n, name in (('', '2021-22'), ('_2020', '2020-21'), ('_2019', '2019-20')): print(f'  {name}: {score(n, every):.3f}')
    u, q = np.unique(e.block[i], return_inverse=True); where = [np.flatnonzero(q == b) for b in range(len(u))]; g = np.random.default_rng(1); v = []
    for _ in range(DRAWS): j = np.concatenate([where[b] for b in g.integers(0, len(u), len(u))]); v.append(score('_2020', j) - score('', j))
    lo, hi = np.percentile(v, [2.5, 97.5]); print(f'  2020-21 less 2021-22: {score("_2020", every) - score("", every):+.3f} (95% {lo:+.3f} to {hi:+.3f})\n  ' + ('STOP: the survey fits 2020-21 better' if lo > 0 else 'the check does not speak against 2021-22'))
if __name__ == '__main__':
    what = sys.argv[1]
    with ProcessPoolExecutor(5) as pool:
        if what == 'winter': winter(pool); sys.exit()
        F = s.features(); full = {'S+': F['B+'], 'P': F['P']}
        if what == 'test':
            g = np.random.default_rng(5); a = F['B+']; z = np.nan_to_num((a - np.nanmean(a, 0)) / (np.nanstd(a, 0) + 1e-9)); hidden = z @ g.normal(size=z.shape[1]); print('MADE-UP LABELS: a test of the program and no result\n\nA hidden rule on Sentinel decides')
            table(3, (hidden > np.quantile(hidden, .3)).astype(float), full, pool, (50, 150)); print('\nOnly the class of the map counts'); table(3, np.where(g.random(len(map_)) < np.where(map_ == 0, .77, .10), 1 - map_, map_), full, pool, (50, 150))
        else:
            for k in (3, 1, 2): table(k, c.truth, {'S': F['D'], **full}, pool)
