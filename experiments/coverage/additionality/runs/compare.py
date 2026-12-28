"""CoRE Stack's own functions against the rule, on made-up maps and on Chik Ballapur. About two minutes. See project.py for the Python."""
import contextlib, io, os, random, sys, tempfile
from collections import Counter
from math import isqrt
import numpy as np
import project as p, rule_1 as one, rule_2 as two
from project import ROOT, load, manager, save

random.seed(5); rng = np.random.default_rng(5)
T = tempfile.mkdtemp(dir=sys.argv[1]); os.chdir(T)
quiet = lambda: contextlib.redirect_stdout(io.StringIO())
D = ROOT / 'native/build/pipelines/D'
FOREST = [51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185]


def moving():
    import rasterio
    # the real grid of Chik Ballapur: every source pixel gets its own row or column number
    with rasterio.open(D / 'glc_2005.tif') as r: H, W, t, crs = r.height, r.width, r.transform, r.crs
    cases = [('Chik Ballapur', H, W, t.c, t.f, t.a, -t.e)]
    step = 30 / 111319.49079327358
    for k in range(40): cases.append((f'made up {k}', rng.integers(2, 200), rng.integers(2, 200), float(rng.uniform(68, 97)), float(rng.uniform(8, 37)), step, step))
    n = Counter()
    for name, H, W, x0, y0, dx, dy in cases:
        H, W = int(H), int(W)
        a = [np.repeat(np.arange(H) % 251 + 1, W).reshape(H, W), np.tile(np.arange(W) % 251 + 1, (H, 1))]
        got = []
        for m in a:
            with rasterio.open('s.tif', 'w', driver='GTiff', width=W, height=H, count=1, dtype='uint8', crs='EPSG:4326', transform=rasterio.Affine(dx, 0, x0, 0, -dy, y0)) as w: w.write(m.astype('uint8'), 1)
            with quiet(): manager.resample_raster('s.tif', 'o.tif')
            got.append(load('o.tif'))
        u = one.UNIT
        rows, cols = one.grid('degrees', round(x0 * u), round(y0 * u), round(dx * u), round(dy * u), H, W)
        h, w = got[0].shape
        n['maps'] += 1; n['maps of another size'] += (h, w) != (len(rows), len(cols))
        if (h, w) != (len(rows), len(cols)) and n['maps of another size'] < 4: print('   size', name, (h, w), (len(rows), len(cols)))
        h, w = min(h, len(rows)), min(w, len(cols))
        R = np.array([r % 251 + 1 if r >= 0 else 0 for r in rows[:h]]); C = np.array([c % 251 + 1 if c >= 0 else 0 for c in cols[:w]])
        wr, wc = np.where((C > 0)[None], R[:, None], 0), np.where((R > 0)[:, None], C[None], 0)
        bad = (got[0][:h, :w] != wr) | (got[1][:h, :w] != wc)
        n['pixels'] += h * w; n['other source pixel'] += int(bad.sum())
        if bad.any() and n['shown'] < 4: n['shown'] += 1; print('   other', name, int(bad.sum()), 'rows', sorted(set(np.where(bad)[0]))[:5], 'columns', sorted(set(np.where(bad)[1]))[:5], 'of', h, w)
    print('183 moving      ', {k: v for k, v in n.items() if k != 'shown'})
    # in metres already: 30 m to 25 m
    for k in range(20):
        H, W = int(rng.integers(1, 90)), int(rng.integers(1, 90)); m = rng.integers(1, 255, (H, W)).astype('uint8')
        save('s.tif', m, step=30.0)
        with quiet(): manager.resample_raster('s.tif', 'o.tif')
        g = load('o.tif'); rows, cols = one.grid('metres', 0, 0, 30_000, 30_000, H, W)
        want = np.array([[m[r, c] if r >= 0 and c >= 0 else 0 for c in cols] for r in rows])
        n['flat'] += 1; n['flat differ'] += g.shape != want.shape or not (g == want).all()
    print('183 in metres   ', n['flat'], 'maps,', n['flat differ'], 'differ')


def distance():
    n = Counter()
    for k in range(25):
        H, W = int(rng.integers(1, 30)), int(rng.integers(1, 30)); a = (rng.random((H, W)) < rng.choice([.5, .9, .99])).astype('uint8'); inside = (rng.random((H, W)) < .95).astype(int)
        a = a * inside.astype('uint8')
        save('f.tif', a)
        with quiet(): manager.euclidean_dist_calc('f.tif', 'd.tif')
        want = np.array(one.distances(inside.tolist(), a.tolist())); got = load('d.tif')
        if a.all(): n['maps without an edge'] += 1; continue
        n['pixels'] += a.size; n['differ'] += int((got != want).sum())
    print('184 distance    ', dict(n))
    bad = [k for k in range(1, 3_000_000) if int(np.sqrt(np.float64(k)) * 25) != isqrt(625 * k)]
    print('184 root        ', 'squares 1 to 3,000,000, cut in floating point and exactly:', len(bad), 'differ')


def changes():
    n = Counter()
    s = rng.integers(0, 2, (3, 60, 60)).astype('uint8')
    for y, m in zip((1, 2, 3), s): save(f'X_{y}.tif', m)
    with quiet(): manager.generate_forest_change_maps(T, T, 'X', [1, 2, 3]); p.generate_afforestation_mask('X', 1, 2, 3, T)
    for a, b in ((1, 2), (2, 3), (1, 3)):
        want = np.vectorize(one.change)(s[a - 1].astype(int), s[b - 1].astype(int))
        with quiet(): manager.generate_deforestation_map(f'X_{a}.tif', f'X_{b}.tif', 'l.tif')
        n['pixels'] += want.size; n['loss differs'] += int((load('l.tif') != (want == 1)).sum())
        if (a, b) != (1, 3): n['change differs'] += int((load(f'forest_change_map_{a}_{b}.tif') != want).sum())
        if a == 1: n['gain differs'] += int((load(f'afforestation_{a}_{b}.tif') != (want == -1)).sum())
    print('185 changes     ', dict(n))


def half():
    n = Counter(); v = p.VulnerabilityMap()
    for k in range(400):
        d = rng.choice([25, 35, 50, 55, 70, 75, 79, 100, 103, 125, 250], size=int(rng.integers(1, 60)), p=None).astype('int32').reshape(1, -1)
        save('d.tif', d); save('l.tif', np.ones_like(d, 'uint8')); save('m.tif', np.ones_like(d, 'uint8'))
        for share, f in ((500, v.mrt_calculation), (995, v.nrt_calculation)):
            want = one.threshold(d[0].tolist(), share); end = d.max() > d.min() and (d.max() - d.min()) % 25 == 0
            try: got = f('d.tif', 'l.tif', 'm.tif')
            except ValueError: got = 'error'
            what = 'same' if got == want else 'all at one distance, error' if got == 'error' else 'the last bin' if end else 'other'
            n[f'{share} {what}'] += 1
    print('187 threshold   ', dict(sorted(n.items())))


def classes():
    n = Counter(); v = p.VulnerabilityMap()
    for k in range(60):
        size = 400; c = int(rng.choice([1, 2, 5, 29, 30])); a = rng.integers(0, 10 ** 6, size); use = rng.integers(0, 2, size)
        for dtype, scale in (('float64', 1.0), ('float32', 1e-6)):
            save('v.tif', (a * scale).astype(dtype).reshape(1, -1)); save('m.tif', use.astype('uint8').reshape(1, -1)); save('f.tif', np.ones((1, size), 'uint8'))
            got = v.geometric_classification_alternative('v.tif', c, 'm.tif', 'f.tif')[0]
            want = np.array(one.risk_classes(a.tolist(), use.tolist(), int(a.max()), c)); top = (a == a.max()) & (use == 1)
            n['pixels'] += size; n['at the top'] += int(top.sum()); n['at the top, differ'] += int((got != want)[top].sum()); n['below, differ ' + dtype] += int((got != want)[~top].sum())
    print('189 classes     ', dict(n))


def slope():
    n = Counter(); worst = 0
    for k in range(12):
        z = rng.integers(0, 60 * 4 ** int(rng.integers(0, 5)), (12, 15)); save('z.tif', z.astype('float64'), step=30.0)
        with quiet(): manager.compute_slope('z.tif', 's.tif')
        want = np.array(one.slopes((z * 100).tolist(), [30_000] * 12, [30_000] * 12)); got = load('s.tif').astype('float64') * 1000
        n['pixels'] += z.size; worst = max(worst, np.abs(got - want).max())
    print('202 slope       ', dict(n), 'largest difference %.4f thousandths of a degree' % worst)


def cells():
    n = Counter()
    from shapely.geometry import box
    for k in range(14):
        H, W = int(rng.integers(30, 90)), int(rng.integers(30, 90)); g = int(rng.choice([4, 6, 8, 10])); ha = (25 * g) ** 2 / 10_000 + 1e-6
        yy, xx = np.mgrid[:H, :W]; inside = ((yy - H / 2) ** 2 / (H / 2) ** 2 + (xx - W / 2) ** 2 / (W / 2) ** 2 < (1.05 if k % 2 else 9)).astype('uint8')
        loss = (rng.random((H, W)) < .2).astype('uint8') * inside; den = (rng.integers(0, 625_000_001, (H, W)) * inside)
        save('m.tif', inside); save('l.tif', loss); save('d.tif', (den / 1e10).astype('float64'))
        e = p.Evaluation(); e.set_working_directory(T); e.create_mask_polygon('m.tif')
        with quiet(): t = e.create_thiessen_polygon(ha, 'm.tif', 'd.tif', 'l.tif', 'r.png', 'r.tif')
        found, rows, which = two.residuals(inside.tolist(), loss.astype(int).tolist(), den.tolist(), g)
        have = {}
        for q, a, b in zip(t.geometry, t['ActualDef'], t['PredDef']):
            c = q.centroid; have[(round((1_700_000 - c.y) / 25 / g), round((c.x - 8_000_000) / 25 / g))] = (a, b, q.area / 625)
        want = {(r[1], r[2]): (r[5] / 1e10, r[6] / 1e10, r[3]) for r in rows}
        n['maps'] += 1; n['cells of the rule'] += len(want); n['cells of the code'] += len(have); n['cells in one only'] += len(set(have) ^ set(want))
        n['figures differ'] += sum(max(abs(x - y) for x, y in zip(have[c], want[c])) > 1e-6 for c in set(have) & set(want))
        n['order differs'] += list(have) != sorted(have)
    print('196, 197 cells  ', dict(n))


def codes():
    a = np.array([[(s, c, f) for s in (0, 1) for c in (0, 1) for f in (0, 1)]]).astype('uint8')
    save('s.tif', a[..., 0]); save('c.tif', a[..., 1]); save('f.tif', a[..., 2])
    p.ModelEvaluation().create_deforestation_map('s.tif', 'c.tif', 'f.tif', 'o.tif')
    print('199 codes       ', 'start, first, second -> code of the project, of the rule:', [(*map(int, x), int(g), two.review(*map(int, x))) for x, g in zip(a[0], load('o.tif')[0])])


def areas():
    import pandas as pd
    n = Counter()
    for k in range(25):
        size = (20, 25); s = rng.integers(0, 2, size).astype('uint8'); i = rng.integers(0, 2, size).astype('uint8'); l = (rng.integers(0, 2, size) * s).astype('uint8')
        d = np.where(rng.random(size) < .1, -1, rng.integers(0, 625_000_001, size)).astype('int64')
        save('X_2.tif', s); save('X_jurisdiction_mask.tif', i); save('deforestation_map_2_3.tif', l); save('Acre_Adjucted_Density_Map_VP.tif', np.where(d < 0, -1.0, d / 1e10))
        with contextlib.suppress(FileNotFoundError): os.remove('deforestation_area_estimates.csv')
        with quiet(): p.get_deforestation_area_estimation('X', 1, 2, 3, T, T)
        g = pd.read_csv('deforestation_area_estimates.csv').iloc[0]; w = two.compare(list(zip(i.ravel().tolist(), s.ravel().tolist(), l.ravel().tolist(), d.ravel().tolist())))
        for a, b, by in (('total_forest_area_ha', 'eligible', 1e10), ('ground_truth_deforestation_area_ha', 'observed', 1e10), ('predicted_deforestation_area_ha', 'predicted', 1e10), ('deforestation_area_difference_ha', 'difference', 1e10),
                         ('deforestation_area_relative_error', 'error', 1e6), ('gt_deforestation_area_fraction_of_total', 'observed_share', 1e6), ('pred_deforestation_area_fraction_of_total', 'predicted_share', 1e6)):
            n['figures'] += 1; n['differ'] += abs(g[a] - w[b] / by) > .51 / by + 1e-9 * abs(g[a])
    print('200 areas       ', dict(n))


for f in (moving, distance, changes, half, classes, slope, cells, codes, areas):
    if len(sys.argv) < 3 or f.__name__ in sys.argv[2:]: f()
