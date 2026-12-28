"""Can mustard or wheat be told from fallow in Uttar Pradesh, with more than greenness? Trains on squares of 1.28 km and scores on others, five repeats. AUC with a 95% interval over the squares."""
import numpy as np, compare as c
from concurrent.futures import ProcessPoolExecutor
SETS = {n: x for n, x in (('Sentinel-2, 12 months, all bands', c.load('s2')), ('Sentinel-1, 12 months', c.load('s1')), ('TESSERA v1.1, 2021', c.load('v1.1_2021')), ('TESSERA v1.1, 2022', c.load('v1.1_2022'))) if x is not None}
SETS['position only'] = np.stack([c.f['x'], c.f['y'], c.f['x'] * c.f['y'], c.f['x'] ** 2, c.f['y'] ** 2], 1).astype(float)
def one(job):
    name, crop = job; i = np.flatnonzero((c.region == 3) & np.isin(c.f['crop'], [crop, 4])); y = (c.f['crop'][i] == crop).astype(float); s = np.mean([(lambda q: (q - q.mean()) / q.std())(c.crossed(SETS[name][i], y, c.block[i], k)) for k in range(5)], 0); return name, crop, int(y.sum()), int(len(y) - y.sum()), c.auc(s, y), *c.interval(s, y, c.block[i])
if __name__ == '__main__':
    with ProcessPoolExecutor(5) as pool:
        for n, k, a, b, q, l, h in pool.map(one, [(n, k) for n in SETS for k in (1, 2)]): print(f'{n:36}{"wheat" if k == 1 else "mustard":8}({a}) against fallow ({b}): {q:.2f} ({l:.2f} to {h:.2f})', flush=True)
