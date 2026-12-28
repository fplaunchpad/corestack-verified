"""What the choices of rule.md do on the land cover of Chintamani, 10 m, 2017 to 2025. Needs scipy; about a minute."""
import json, pathlib, sys
sys.dont_write_bytecode = True
import numpy as np
import rule as R
from rule import M
ROOT = pathlib.Path(__file__).resolve().parents[4]
z = np.load(ROOT / 'native/build/zones/maps.npz'); L, t = z['L'], z['t']; DX, X, Y = t[0], t[2], t[5]
HA = 1e8


def watersheds(step, shape):
    """number of the watershed of each pixel by its centre, 0 for none, by counting the edges to the west"""
    ids = np.zeros(shape, np.int16)
    for k, f in enumerate(json.load(open(ROOT / 'native/build/india/watersheds.json'))['features'], 1):
        g = f['geometry']; rings = [r for p in (g['coordinates'] if g['type'] == 'MultiPolygon' else [g['coordinates']]) for r in p]
        flip = np.zeros((shape[0], shape[1] + 1), bool)
        for ring in rings:
            for (x0, y0, *_), (x1, y1, *_) in zip(ring, ring[1:]):
                if y0 == y1: continue
                a, b = sorted(((Y - y0) / step - .5, (Y - y1) / step - .5)); r = np.arange(max(int(np.ceil(a)), 0), min(int(np.ceil(b)), shape[0]))
                c = np.ceil((x0 + (Y - (r + .5) * step - y0) * (x1 - x0) / (y1 - y0) - X) / step - .5).astype(int).clip(0, shape[1]); np.logical_xor.at(flip, (r, c), True)
        ids[np.logical_xor.accumulate(flip, 1)[:, :-1]] = k
    return ids


def ha(mask, a): return float((mask.sum(1) * a).sum()) / HA
def ha_by(mask, a, ids, n): return np.bincount(ids[mask], np.broadcast_to(a[:, None], ids.shape)[mask], n + 1)[1:] / HA


if __name__ == '__main__':
    ids = watersheds(DX, L.shape[1:]); inside = ids > 0; n = ids.max()
    print('watersheds', n, ' pixels inside', int(inside.sum()), ' differing from the mask of the zones', int((inside != z['ins']).sum()), ' without data inside', int((L[:, inside] == 0).sum()))
    y0 = np.where(inside, L, 0) if '--cut' in sys.argv else L
    print('pixels without data in the box:', int((L[0] == 0).sum()), 'of', L[0].size)
    w, h, a = R.ground(Y, DX, DX, L.shape[1])

    print('\n-- which grid and which vote: trees of 2017 to 2019 and of 2023 to 2025, ha in the watersheds')
    trees = {}
    for v in ('tree', 'class'):
        for k in (0, 6):
            m = trees[v, k] = R.usual_map(*L[k:k + 3], v); print(f'10 m, vote {v}, from {2017 + k}: {ha((m == 1) & inside, a):,.0f}')
    for k in (0, 6): p, q = trees['tree', k] == 1, trees['class', k] == 1; print(f'   from {2017 + k}: trees only by the vote on trees {ha(p & ~q & inside, a):,.0f}, only by the vote on classes {ha(q & ~p & inside, a):,.0f}')
    st = DX * 2.5
    for k in (0, 6):
        (x, _), (y, _) = (R.both_steps(*L[k:k + 3], v) for v in ('class', 'tree'))
        ids25 = watersheds(st, x.shape); w2, h2, a2 = R.ground(Y, st, st, x.shape[0]); trees['25', k], trees['25t', k] = x, y
        print(f'25 m from {2017 + k}: most weight by class {ha((x == 1) & (ids25 > 0), a2):,.0f}, by trees in both steps {ha((y == 1) & (ids25 > 0), a2):,.0f}')

    late = [R.coarser(L[k], 'tree')[0] for k in range(3)]; late = R.usual_map(*(np.where(q == 1, 6, np.where(q == 0, 8, 0)) for q in late), 'tree')
    print(f'25 m first and then the years, vote on trees, from 2017: {ha((late == 1) & (ids25 > 0), a2):,.0f}, other than years first in {ha((late != trees["25t", 0]) & (ids25 > 0), a2):,.0f}')

    print('\n-- patches and ring, 2017 to 2019, ha in the watersheds')
    third = slice(1, None, 3); t3 = trees['tree', 0][third, third]; s3 = DX * 3; i3 = ids[third, third]; w3, h3, a3 = R.ground(Y, s3, s3, t3.shape[0])
    grids = {'10 m': (trees['tree', 0], w, h, a, ids), '25 m': (trees['25t', 0], w2, h2, a2, ids25), '30 m, every third pixel': (t3, w3, h3, a3, i3)}
    for name, (m, ww, hh, aa, ii) in grids.items():
        for j in ((8, 4) if name == '10 m' else (8,)):
            m0 = np.where(m == M, 0, m); size, ring = R.patches(m0, ww, hh, aa, 0, j); s = ii > 0
            print(f'{name}, join {j}: large {ha((size == 1) & s, aa):,.0f}, small {ha((size == 0) & s, aa):,.0f}, ring {ha((ring == 1) & s, aa):,.0f} ha')
            if name.startswith('30'): keep = size, ring

    print('\n-- 30 m: each watershed by itself, cut 100 m outside, against all land at once')
    m0 = np.where(t3 == M, 0, t3); H, D = m0.shape; lost = np.zeros(n); have = np.zeros(n)
    c3 = L[0][third, third]; full = R.context(c3, w3, h3, 0); diff = {}
    for k in range(1, n + 1):
        near = R.counts(i3 == k, w3, h3, 100_000, True, False) > 0; near |= i3 == k      # centres at most about 100 m from the watershed
        r, c = np.nonzero(near); b = np.s_[max(r.min() - 8, 0):r.max() + 9, max(c.min() - 8, 0):c.max() + 9]; me = (i3 == k)[b]
        ring = R.patches(np.where(near, m0, 0)[b], w3[b[0]], h3[b[0]], a3[b[0]])[1]
        have[k - 1] = ha((keep[1][b] == 1) & me, a3[b[0]]); lost[k - 1] = have[k - 1] - ha((ring == 1) & me, a3[b[0]])
        # trees among shrubs: the circle holds only pixels of the cut land
        cc = np.where(near, c3, 0)[b]; nb = near[b]; ww, hh = w3[b[0]], h3[b[0]]
        N, S = (R.counts(f, ww, hh, R.CIRCLE, False, False) for f in (nb, nb & (cc == 12)))
        am = nb & np.isin(cc, (6, 13)) & (2 * S > N); code = np.where(am, 1, np.where((cc == 12) & (R.counts(am, ww, hh, R.CIRCLE, False, False) > 0), 2, 0))
        for p, q in zip(full[b][me].tolist(), code[me].tolist()):
            if p != q: diff[p, q] = diff.get((p, q), 0) + 1
    print(f'ring {have.sum():,.0f} ha, lost by the cut {lost.sum():,.1f} ha; watersheds that lose some {int((lost > 1e-9).sum())}, most {lost.max():.1f} ha of {have[lost.argmax()]:.1f}')
    ok = full[(i3 > 0)]; print('context of 2017, pixels of code 0, 1, 2:', [int((ok == k).sum()) for k in (0, 1, 2)], ' (all land, cut) -> pixels that differ:', diff)

    print('\n-- trees among shrubs in 2017 on other grids, ha in the watersheds')
    for name, c, ww, hh, aa, ii in (('10 m', L[0], w, h, a, ids), ('30 m', c3, w3, h3, a3, i3)):
        x = R.context(c, ww, hh, 0); print(name, [round(ha((x == k) & (ii > 0), aa)) for k in (1, 2)])

    print('\n-- large patches of 25 m to change codes, 2017-19 to 2023-25')
    for v in ('25', '25t'):
        A, B = (R.patches(np.where(trees[v, k] == M, 0, trees[v, k]), w2, h2, a2)[0] for k in (0, 6)); ch = R.change(A, B)
        print({'25': 'vote on classes', '25t': 'vote on trees'}[v], {k: round(ha((ch == k) & (ids25 > 0), a2)) for k in range(8)})

    print('\n-- how much of the ring comes from small openings: 30 m, groups of other land below a size are no edge')
    m0 = np.where(t3 == M, 0, t3); lab, k = R.label(1 - m0, 4); size = np.bincount(lab.ravel(), np.broadcast_to(a3[:, None], m0.shape).ravel(), k + 1)
    for least in (0, 1_000, 2_000, 5_000, 10_000):
        edge = (m0 == 0) & (size[lab] >= least * 10_000); r = (keep[0] == 1) & (R.counts(edge, w3, h3, R.FRINGE, True, True) > 0); print(f'at least {least} m2: ring {ha(r & (i3 > 0), a3):,.0f} of {ha((keep[0] == 1) & (i3 > 0), a3):,.0f} ha')
