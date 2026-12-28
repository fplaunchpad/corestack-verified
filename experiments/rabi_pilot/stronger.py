"""Not in protocol.md, and written after its result was seen: is D ahead of B only because B was given less?

B+   Sentinel-2 with all six bands beside the three indices, and Sentinel-1, July 2021 to June 2022
D9   TESSERA 2022 alone, from the same pixels as Sentinel (at most nine of a field)
D+B+ both side by side
Each in five ways of dividing the squares into folds. Uttar Pradesh and Bihar, map v4, without rice and sugarcane, errors among the first 250."""
import numpy as np, errors as e, compare as c
from concurrent.futures import ProcessPoolExecutor
def features():
    q = np.load(e.D / 'earth_s2.npz'); bands = c.by_field(q['field'], np.where(q['values'] < -9000, np.nan, q['values']).astype(float)); more = np.concatenate([c.s2, bands, c.s1], 1)
    both = np.concatenate([e.tessera(2021), e.tessera(2022)], 1)
    p = np.load(e.D / 'pixels.npz'); u, start, n = np.unique(p['field'], return_index=True, return_counts=True); keep = np.zeros(len(p['field']), bool)
    for i, m in zip(start, n): keep[[i + int((j + .5) * m / min(m, 9)) for j in range(min(m, 9))]] = True
    old = c.by_field; c.by_field = lambda ids, v: old(ids[keep], v[keep]); nine = e.tessera(2022); c.by_field = old
    return {'B': c.s2, 'B+': more, 'P': c.place, 'D9': nine, 'D': both, 'D+B+': np.concatenate([both, more], 1)}
def labels(truth): c.truth = truth    # for a pool with other labels
def one(a):
    X, k, seed = a; old = c.folds; c.folds = lambda g, s: old(g, seed if len(g) > 500 and s == 0 and not getattr(c, 'inside', 0) else s)
    learn = c.learn
    def inner(*b): c.inside = 1; r = learn(*b); c.inside = 0; return r
    c.learn = inner
    try: return e.chances(X, c.truth, ~np.isin(c.f['crop'], [6, 36]), k, False)
    finally: c.folds, c.learn = old, learn
if __name__ == '__main__':
    F = features(); use = ~np.isin(c.f['crop'], [6, 36]); map_ = (c.second[:, 1] > .5).astype(float)
    with ProcessPoolExecutor(4) as pool:
        for k in (3, 1):
            i = np.flatnonzero(use & (e.region == k)); w = (map_[i] != c.truth[i]).astype(float); print(f'\n{c.NAME[k]}: {len(i)} fields, {int(w.sum())} errors; random {250 * w.mean():.0f}\n' + ' ' * 6 + 'errors among 250, five divisions into folds    mean   area under the ROC curve for cropped, mean')
            got = {n: list(pool.map(one, [(X, k, s) for s in range(5)])) for n, X in F.items()}
            for n, l in got.items():
                v = [e.found(np.where(map_[i] == 1, 1 - p, p), w, 250) for p in l]; print(f'{n:6}' + ''.join(f'{x:9.0f}' for x in v) + f'{np.mean(v):10.0f}{np.nanmean([c.auc(np.nan_to_num(p, nan=.5), c.truth[i]) for p in l]):12.2f}')
