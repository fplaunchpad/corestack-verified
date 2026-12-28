"""Compares the approaches on the same surveyed fields. Truth: the survey found a crop (1) or fallow (0). usage: compare.py [REPEATS]

A  CoRE Stack's published classes: the share of a field's pixels with a second season. Nothing is trained.
B  monthly Sentinel-2 and Sentinel-1, trained on the survey.
C  TESSERA, trained on CoRE Stack's classes; the survey is used only to score.
D  TESSERA, trained on the survey.
X  TESSERA v2 of 2025, trained on the survey of another year: a control that shows how much is known from the place alone.
P  the position only: a second control.

Every approach is scored on fields in squares of 1.28 km that it was not trained on, within each region, as fallow is concentrated in some regions."""
import pathlib, sys, numpy as np
from scipy.optimize import minimize
from scipy.stats import rankdata
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'; REPEATS = int(sys.argv[1]) if sys.argv[1:] and sys.argv[1].isdigit() else 20
NAME = ['Odisha', 'Bihar', 'Rajasthan', 'Uttar Pradesh']; FOLDS = 5
f, r = np.load(D / 'fields.npz'), np.load(D / 'regions.npz'); assert (f['field'] == r['field']).all()
field, region, truth = f['field'], r['region'], (f['crop'] != 4).astype(float); at = {k: i for i, k in enumerate(field.tolist())}
block = f['zone'].astype(int) * 10**10 + np.floor(f['x']).astype(int) // 128 * 10**5 + np.floor(f['y']).astype(int) // 128

def by_field(ids, v):
    out = np.full((len(field), v.shape[1]), np.nan); u, i = np.unique(ids, return_inverse=True); ok = np.isfinite(v); n = np.zeros((len(u), v.shape[1])); s = n.copy()
    np.add.at(n, i, ok); np.add.at(s, i, np.where(ok, v, 0)); out[[at[k] for k in u.tolist()]] = np.where(n > 0, s / np.maximum(n, 1), np.nan); return out
def fit(X, y, strength):
    w = np.where(y == 1, .5 / max(y.sum(), 1), .5 / max((1 - y).sum(), 1))
    def loss(b):
        z = X @ b[1:] + b[0]; p = 1 / (1 + np.exp(-np.clip(z, -35, 35))); return (w * (np.logaddexp(0, z) - y * z)).sum() + strength / 2 * b[1:] @ b[1:], np.r_[(w * (p - y)).sum(), X.T @ (w * (p - y)) + strength * b[1:]]
    return minimize(loss, np.zeros(X.shape[1] + 1), jac=True, method='L-BFGS-B', options={'maxiter': 200}).x
def prepare(train, *others):
    m = np.nanmean(train, 0); m = np.where(np.isfinite(m), m, 0); s = np.nanstd(train, 0); s = np.where(np.isfinite(s) & (s > 1e-9), s, 1); return [np.clip(np.where(np.isfinite(a), (a - m) / s, 0), -5, 5) for a in (train, *others)]
def auc(score, y):
    n = y.sum(); return np.nan if n in (0, len(y)) else (rankdata(score)[y == 1].sum() - n * (n + 1) / 2) / n / (len(y) - n)
def folds(groups, seed): 
    u = np.unique(groups); k = dict(zip(np.random.default_rng(seed).permutation(u).tolist(), (i % FOLDS for i in range(len(u))))); return np.array([k[g] for g in groups.tolist()])
def learn(X, y, groups, new):
    """Logistic regression with equal weight for the two classes. The strength of the penalty is chosen on squares held out from the training fields."""
    if len(set(y.tolist())) < 2: return np.zeros(len(new))
    inner = folds(groups, 0); best = (-1, .03)
    for strength in (.3, .03, .003):
        s = np.full(len(y), np.nan)
        for k in range(FOLDS):
            a, b = inner != k, inner == k
            if b.any() and len(set(y[a].tolist())) == 2: P, Q = prepare(X[a], X[b]); c = fit(P, y[a], strength); s[b] = Q @ c[1:] + c[0]
        ok = np.isfinite(s); q = auc(s[ok], y[ok]) if ok.any() else np.nan
        if np.isfinite(q) and q > best[0] + .005: best = (q, strength)
    P, Q = prepare(X, new); c = fit(P, y, best[1]); return Q @ c[1:] + c[0]
def crossed(X, y, groups, seed):
    k = folds(groups, seed); s = np.zeros(len(y))
    for j in range(FOLDS): s[k == j] = learn(X[k != j], y[k != j], groups[k != j], X[k == j])
    return s
def interval(score, y, groups, seed=0, times=400):
    g = np.random.default_rng(seed); u, i = np.unique(groups, return_inverse=True); where = [np.flatnonzero(i == k) for k in range(len(u))]; q = []
    for _ in range(times): j = np.concatenate([where[k] for k in g.integers(0, len(u), len(u))]); q.append(auc(score[j], y[j]))
    return np.nanpercentile(q, [2.5, 97.5])

m = np.load(D / 'earth_maps.npz'); second = by_field(m['field'], np.isin(m['values'], [9, 10, 11]).astype(float)); features = {}
def load(name):
    p = D / f'earth_{name}.npz'
    if not p.exists(): return None
    e = np.load(p); n = e['names'].tolist(); v = e['values'].astype(float)
    if name == 's2':
        g = {b: v[:, [n.index(q) for q in n if q.startswith(b + '_')]] for b in ('B3', 'B4', 'B8', 'B11')}; v = np.concatenate([(g['B8'] - g['B4']) / (g['B8'] + g['B4']), (g['B8'] - g['B11']) / (g['B8'] + g['B11']), (g['B3'] - g['B8']) / (g['B3'] + g['B8'])], 1)
    return by_field(e['field'], v)
s2, s1 = load('s2'), load('s1'); s = np.load(D / 'sample.npz')
def tessera(name, only): v = np.load(D / name)['values'].astype(float); return by_field(s['p_field'][only], v[only])
T1 = tessera('tessera_v1.1-dclimate_embeddings_2022.npz', s['p_read']); T2 = tessera('tessera_v2-2B-L_embeddings_d16_2025.npz', np.ones(len(s['p_field']), bool))
small = np.isfinite(T1[:, 0]) & np.isfinite(T2[:, 0]); print(f'fields with TESSERA: {small.sum()}, of these fallow {int((1 - truth[small]).sum())}')
place = np.stack([f['x'], f['y'], f['x']**2, f['y']**2, f['x'] * f['y']], 1) / 1e5
approaches = {'A map v3': ('map', second[:, :1]), 'A map v4': ('map', second[:, 1:]), 'B Sentinel-2': ('survey', s2), 'B Sentinel-2 and 1': ('survey', None if s1 is None or s2 is None else np.concatenate([s2, s1], 1)),
    'C v1.1 from map v3': (0, T1), 'C v1.1 from map v4': (1, T1), 'D v1.1 (2022)': ('survey', T1), 'X v2 of 2025': ('survey', T2), 'P position only': ('survey', place)}
approaches = {k: v for k, v in approaches.items() if v[1] is not None}

def table(use, names, title):
    print(f'\n{title}\narea under the ROC curve within a region (0.5 = chance), with 95% interval over squares; fields never scored by a model trained on their square')
    print(' ' * 22 + ''.join(f'{NAME[k][:13]:>22}' for k in range(4))); print(' ' * 22 + ''.join(f'{int(truth[use & (region == k)].sum()):>12} / {int((1 - truth[use & (region == k)]).sum()):<7}' for k in range(4)) + '   cropped / fallow'); kept = {}
    for name in names:
        how, X = approaches[name]; line = ''
        for k in range(4):
            i = np.flatnonzero(use & (region == k)); y = truth[i]
            if min(y.sum(), (1 - y).sum()) < 10: line += f'{"too few":>22}'; continue
            if how == 'map': q = X[i, 0]
            elif how == 'survey': q = np.mean([rankdata(crossed(X[i], y, block[i], z)) for z in range(3)], 0)
            else: q = np.mean([rankdata(crossed(X[i], (second[i, how] > .5).astype(float), block[i], z)) for z in range(3)], 0)
            a, b = interval(q, y, block[i]); line += f'{auc(q, y):>9.2f} ({a:.2f}-{b:.2f})'; kept[name, k] = q
        print(f'{name:22}{line}')
    return kept
if __name__ == '__main__':
    everything = np.ones(len(field), bool); kept = table(small, approaches, 'All approaches on the same fields'); table(everything, [n for n in approaches if n[0] in 'ABP'], 'Approaches without TESSERA on all surveyed fields')
    print('\nTrained in the other three regions, scored in this one'); print(' ' * 22 + ''.join(f'{n[:13]:>15}' for n in NAME))
    for name, (how, X) in approaches.items():
        if how != 'survey' or name[0] == 'P': continue
        line = ''
        for k in range(4):
            a, b = np.flatnonzero(small & (region != k)), np.flatnonzero(small & (region == k)); y = truth[b]
            line += f'{"too few":>15}' if min(y.sum(), (1 - y).sum()) < 10 else f'{auc(learn(X[a], truth[a], block[a], X[b]), y):>15.2f}'
        print(f'{name:22}{line}')
    print(f'\nLearning curve in Uttar Pradesh: mean (standard deviation) over {REPEATS} draws of training fields; scored on squares that were not drawn from')
    use = np.flatnonzero(small & (region == 3)); sizes = [25, 50, 100, 150]; print(' ' * 22 + ''.join(f'{n:>14}' for n in sizes))
    for name, (how, X) in approaches.items():
        if how != 'survey': continue
        line = ''
        for n in sizes:
            q = []
            for z in range(REPEATS):
                g = np.random.default_rng(1000 + z); k = folds(block[use], z); a, b = use[k != 0], use[k == 0]
                if len(a) < n: continue
                a = g.permutation(a)[:n]; q.append(auc(learn(X[a], truth[a], block[a], X[b]), truth[b]))
            line += f'{np.nanmean(q):>8.2f} ({np.nanstd(q):.2f})' if q else f'{"-":>14}'
        print(f'{name:22}{line}')
