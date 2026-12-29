"""Items 2, 5 and 6 on the published land cover of 10 m (years 2017 to 2025) and the soil maps of pipelines/E."""
from common13 import *
import numpy as np, rasterio, pickle
from rasterio.features import rasterize
from shapely import wkt
A = {}
for y in range(2017, 2026):
    with rasterio.open(INDIA / f'{y}.tif') as r: A[y] = r.read(1); T = r.transform; H, W_ = r.shape
print('classes', {y: dict(zip(*[v.tolist() for v in np.unique(a, return_counts=True)])) for y, a in A.items() if y in (2017, 2023, 2025)})
shapes = [(f['geometry'], k + 1) for k, f in enumerate(json.load(open(INDIA / 'watersheds.json'))['features'])]; WS = rasterize(shapes, (H, W_), transform=T, dtype='int32')
inside = WS > 0
# Item 2: cells of the grid of item 1, pixels by their centres, one year, against the mode of three years and against other years.
U, cells_ = pickle.load(open('cells.pkl', 'rb')); U = wkt.loads(U); w0, s0 = U.bounds[:2]; tehsil = rasterize([(U, 1)], (H, W_), transform=T, dtype='uint8') > 0
cx = np.floor((T.c + (np.arange(W_) + .5) * T.a - w0) / .004).astype(int); cy = np.floor((T.f + (np.arange(H) + .5) * T.e - s0) / .004).astype(int)
kept = [(i, j, sh) for i, j, sh in cells_[0][0]]; rows = {j: np.nonzero(cy == j)[0] for j in {j for _, j, _ in kept}}; cols = {i: np.nonzero(cx == i)[0] for i in {i for i, *_ in kept}}
def cell(a, i, j): r, c = rows[j], cols[i]; return a[r[0]:r[-1] + 1, c[0]:c[-1] + 1].ravel() if len(r) and len(c) else a[:0, 0]
res = {}
for y in range(2017, 2026):
    for crops, name in (([8, 9, 10, 11], '8-11'), ([9, 10, 11, 12], '9-12')):
        qs = [M.crops(400, crops, [[None if v == 0 else int(v) for v in cell(A[y], i, j)] for i, j, _ in kept[k:k + 500]]) for k in range(0, len(kept), 500)]
        keep = []; share = []; empty = 0; b_ = []
        for a in ask(*qs):
            assert a[0] == 0, a[:3]; k = 1
            while k < len(a):
                n, b = a[k:k + 2]; s = a[k + 3] if a[k + 2] else None; k += 4 if a[k + 2] else 3; keep.append(a[k]); share.append(s); b_.append((n, b)); k += 1
        res[y, name] = np.array(keep); area = sum((A[y] == c)[tehsil].sum() for c in crops)
        near = sum(1 for s in share if s is not None and 300_000 < s <= 400_000); part = sum((np.isin(cell(A[y], i, j), crops)).sum() for (i, j, _), k in zip(kept, keep) if not k) / max(1, sum((np.isin(cell(A[y], i, j), crops)).sum() for i, j, _ in kept))
        print(y, name, 'kept', sum(keep), 'of', len(keep), 'crop pixels of the tehsil in ha', round(area * T.a * -T.e * strip(13.4, 13.5) * 10 / 1e4), 'kept x 16', 16 * sum(keep), 'crops in dropped cells', f'{100 * part:.1f}%', 'cells with no pixel or few known', sum(b < n / 2 for n, b in b_))
K = np.stack([res[y, '8-11'] for y in range(2017, 2026)]); print('cells kept in all 9 years', (K.sum(0) == 9).sum(), 'in some but not all', ((K.sum(0) > 0) & (K.sum(0) < 9)).sum(), 'never', (K.sum(0) == 0).sum())
