"""Item 1: cells of 0.004 degree over Chintamani. The tehsil is ASSUMED to be the union of the 443 villages of the published layer (SOI_TEHSIL is not here)."""
from common13 import *
from shapely.geometry import shape
from shapely.ops import unary_union
for lat in (8, 13.5, 28.6): c = strip(lat - .002, lat + .002) * .004 / 1e4; print(f'cell at {lat}: {c:.2f} ha, 16 is {100 * (16 / c - 1):.1f}%')
V = [shape(f['geometry']) for f in layer('C/panchayat_boundaries.chik_ballapur_chintamani.json')]
U = unary_union([v.buffer(0) for v in V]); print(U.geom_type, len(getattr(U, 'geoms', [U])), 'parts', sum(len(p.interiors) for p in getattr(U, 'geoms', [U])), 'holes', len(U.geoms[0].exterior.coords) if hasattr(U, 'geoms') else len(U.exterior.coords))
T = ha(U); print('tehsil', round(T), 'ha; sum of villages', round(sum(ha(v) for v in V)))
side = 4 * 10 ** 12
for by, holes in (('whole', 'keep'), ('parts', 'fill')):
    (cells_), = [read_cells(a) for a in ask(M.grid(by, holes, side, 300, outline(U)))]
    n = sum(len(c) for c, _ in cells_); s0 = U.bounds[1]
    real = 0
    for c, _ in cells_:
        for i, j, sh in c: real += strip(s0 + j * .004, s0 + (j + 1) * .004) * .004 / 1e4
    big = [(sh) for c, _ in cells_ for *_, sh in c]
    print(by, holes, 'shapes', len(cells_), 'kept', n, 'x16 =', 16 * n, f'{100 * (16 * n / T - 1):.1f}% of the tehsil', 'real area of the kept cells', round(real), f'{100 * (real / T - 1):+.1f}%', 'left', [l for _, l in cells_][:6], 'smallest share', min(big), 'border cells (<100%)', sum(b < 10 ** 6 for b in big), 'land outside in kept cells', round(sum((1 - b / 1e6) for b in big) * real / n), 'ha')
import pickle; pickle.dump((U.wkt, cells_), open('cells.pkl', 'wb'))
(p,), = [[read_cells(a)] for a in ask(M.grid('parts', 'keep', side, 300, [r for v in V for r in outline(v)]))]
print('each village alone: kept', sum(len(c) for c, _ in p), 'x16', 16 * sum(len(c) for c, _ in p), 'without any cell', sum(not c for c, _ in p), 'of', len(p))
