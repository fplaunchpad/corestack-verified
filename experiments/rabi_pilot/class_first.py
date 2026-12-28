"""Not in a protocol, and written after the results of errors.py, stronger.py and season.py were seen. How many errors of map v4 does a visit
find when no model is used, and only the fields that the map calls fallow are visited first? Beside it TESSERA and full Sentinel, ranked in three ways:
as in errors.py; with the class of the map first and the model inside it; and by the chance of an error when p is brought back to the shares of
the training fields (errors.py gives both classes equal weight). Mean of five divisions into folds."""
import numpy as np, errors as e, compare as c, stronger as s
from concurrent.futures import ProcessPoolExecutor
use = ~np.isin(c.f['crop'], [6, 36]); map_ = (c.second[:, 1] > .5).astype(float)
if __name__ == '__main__':
    F = s.features(); F = {'TESSERA': F['D'], 'full Sentinel': F['B+'], 'position': F['P']}
    with ProcessPoolExecutor(4) as pool:
        for k in (3, 1, 2):
            i = np.flatnonzero(use & (e.region == k)); m, t = map_[i], c.truth[i]; w = (m != t).astype(float); sizes = [n for n in (50, 100, 250, 500) if 2 * n <= len(i)]
            print(f'\n{c.NAME[k]}: {len(i)} fields. Map fallow: {int((m == 0).sum())}, of these wrong {w[m == 0].mean():.0%}. Map cropped: {int((m == 1).sum())}, of these wrong {w[m == 1].mean():.0%}'); print(' ' * 44 + ''.join(f'{n:>8}' for n in sizes))
            show = lambda name, r: print(f'{name:44}' + ''.join(f'{np.mean([e.found(q, w, n) for q in r]):8.0f}' for n in sizes))
            show('random', [np.zeros(len(i))]); worse = 0 if w[m == 0].mean() > w[m == 1].mean() else 1; show('the class with more errors first, no model', [(m == worse).astype(float)])
            for name, X in F.items():
                P = [np.nan_to_num(p, nan=.5) for p in pool.map(s.one, [(X, k, z) for z in range(5)])]; a = t.mean(); d = lambda p: np.where(m == 1, 1 - p, p)
                back = [p * a / (p * a + (1 - p) * (1 - a)) for p in P]; show(name + ', as in errors.py', [d(p) for p in P]); show(name + ', class first', [(m == worse) * 2 + d(p) for p in P]); show(name + ', with the true shares', [d(p) for p in back])
                print(f'{"":6}area under the ROC curve for errors: among map fallow {np.mean([c.auc(p[m == 0], w[m == 0]) for p in P]):.2f}, among map cropped {np.mean([c.auc(1 - p[m == 1], w[m == 1]) for p in P]):.2f}')
