"""rule_2.py beside CoRE Stack's own functions on made-up input: python compare_2.py
Needs numpy, rasterio, shapely and pandas. No file is written and no server is asked."""
import json, pathlib, sys, types
import numpy as np
from fractions import Fraction as F
import project, rule_2 as R
rng = np.random.default_rng(7)
W, S, C, L, D = (project.local(n) for n in ('mws', 'store', 'cropland', 'classify', 'download'))
E15 = 10 ** 15


def outline(g, size, holes=True):
    """A star around a point of the grid, corners in whole mm, sometimes with a hole."""
    cx, cy = int(rng.integers(0, g['across'] * 463_312)), int(rng.integers(0, g['down'] * 463_312))
    def ring(s, n):
        a = np.sort(rng.random(n)) * 2 * np.pi; d = rng.uniform(.4, 1, n) * s
        return [(g['x0'] + int(cx + r * np.cos(t)) * 10 ** 12, g['y0'] - int(cy + r * np.sin(t)) * 10 ** 12) for t, r in zip(a, d)]
    while True:
        out = [ring(size, int(rng.integers(3, 12)))]
        if holes and rng.random() < .3: out.append(ring(size * .3, 5))
        p = shape([out])
        if p.is_valid and p.area > 0: return [out]


def shape(parts):
    from shapely.geometry import Polygon
    return Polygon([(float(F(x, E15)), float(F(y, E15))) for x, y in parts[0][0]], [[(float(F(x, E15)), float(F(y, E15))) for x, y in r] for r in parts[0][1:]])


def affine(g):
    from rasterio.transform import Affine
    return Affine(float(F(g['side'], E15)), 0, float(F(g['x0'], E15)), 0, -float(F(g['side'], E15)), float(F(g['y0'], E15)))


def members():
    n = pixels = other = small = small_other = covered = 0; worst = 0.
    for _ in range(300):
        g = dict(x0=R.WEST + 58_000 * R.SIDE, y0=R.NORTH - 17_000 * R.SIDE, side=R.SIDE, down=int(rng.integers(5, 30)), across=int(rng.integers(5, 30)))
        shapes = [outline(g, rng.choice([60_000, 200_000, 500_000, 3_000_000])) for _ in range(int(rng.integers(1, 9)))]
        if rng.random() < .5:                                             # one that covers the whole grid, so that all before it lose their centres
            e, f = g['x0'] - 1, g['y0'] + 1; shapes.append([[[(e, f), (e + g['across'] * R.SIDE + 2, f), (e + g['across'] * R.SIDE + 2, f - g['down'] * R.SIDE - 2), (e, f - g['down'] * R.SIDE - 2)]]])
        alone = R.members(shapes, g, 'each'); mine = R.members(shapes, g, 'last'); mws, pixel = W.mws_pixels([shape(s) for s in shapes], affine(g), (g['down'], g['across']))
        for i, (l, touched) in enumerate(mine):
            got = sorted(pixel[mws == i].tolist()); n += 1; worst = max(worst, abs(shape(shapes[i]).area * 100 - R.plane_area(shapes[i])))
            if touched: small += 1; small_other += got != l; covered += not alone[i][1]
            else: pixels += len(l); other += len(set(got) ^ set(l))
    print(f'pixels: {n} outlines, {pixels} pixels by their centre, {other} different; {small} outlines without a centre, {covered} of them covered by a later one, {small_other} with other touched pixels; area to {worst / 100:.3f} m2')


def groups():
    worst = 0; n = 0; med = 0
    for _ in range(3000):
        k = int(rng.integers(1, 40)); G = int(rng.integers(1, 7)); g = rng.integers(0, G, k); a = rng.integers(-50, 500, k); b = rng.integers(0, 4, k); w = rng.integers(1, 9, k)
        gone = rng.random((3, k)) < .25; lose = lambda x, m: np.where(m, np.nan, x.astype(float)); mine = lambda x, m: [None if q else int(y) for y, q in zip(x, m)]
        for got, own in ((W.group_mean(g, lose(a, gone[0]), G), R.mean(g, mine(a, gone[0]), [1] * k, G)), (W.group_ratio(g, lose(a, gone[0]), lose(b, gone[1]), G), R.ratio(g, mine(a, gone[0]), mine(b, gone[1]), G)),
                         (W.weighted_median(g, lose(a, gone[0]), w, G), R.median(g, mine(a, gone[0]), w.tolist(), G))):
            for x, y in zip(got, own):
                n += 1; assert np.isnan(x) == (y is None)
                if y is not None: worst = max(worst, abs(float(x) - float(y)))
    print(f'mean, ratio, median: {n} groups, missing in the same ones, largest difference {worst:.1e}')


def storage():
    n = bad = half = 0
    for scale in (1, 10, 100, 10_000):
        v = np.concatenate([rng.integers(-40_000 * 16, 70_000 * 16, 20_000) / 16 / scale if scale < 100 else rng.uniform(-400, 700, 20_000), (rng.integers(-300, 300, 2000) + .5) / scale if scale == 1 else [], [np.nan]])
        for f, kind in ((S.to_int16, 'int16'), (C._uint16, 'uint16')):
            got = f(v, scale)
            for x, y in zip(v, got):
                m = None if np.isnan(x) else F(x); n += 1; wrong = R.store(m, scale, kind)[0] != y; near = wrong and abs((m * scale) % 1 - F(1, 2)) < F(1, 10**9); half += near; bad += wrong and not near
    print(f'storage: {n} numbers, {bad} different; {half} more within a billionth of a half, where the product is rounded in the code')


def masks():
    from shapely.geometry import mapping
    n = more = less = smaller = 0; far = []
    keep, D.to_sinusoidal = D.to_sinusoidal, lambda c: c
    for _ in range(12):
        g = dict(x0=R.WEST + 58_000 * R.SIDE, y0=R.NORTH - 17_000 * R.SIDE, side=R.SIDE, down=60, across=60); o = outline(g, int(rng.integers(3_000_000, 25_000_000)), False)
        import tempfile
        with tempfile.NamedTemporaryFile('w', suffix='.json') as f:
            json.dump(dict(features=[dict(geometry=mapping(shape(o)))]), f); f.flush(); got, t = D.build_mask(f.name)
        h, _, _, mine = R.mask(o, 10_000 * E15); mine = np.array(mine)
        a, b = round((float(F(h['y0'], E15)) - t.f) / D.PIXEL), round((t.c - float(F(h['x0'], E15))) / D.PIXEL)   # the grid of the code can be a row or column smaller
        assert a >= 0 and b >= 0 and a + got.shape[0] <= mine.shape[0] and b + got.shape[1] <= mine.shape[1]
        smaller += got.shape != mine.shape; whole = np.zeros_like(mine); whole[a:a + got.shape[0], b:b + got.shape[1]] = got; got = whole
        n += mine.size; more += (mine > got).sum(); less += (mine < got).sum()
        import shapely
        for r, c in np.argwhere(mine > got): b = R.box(h, int(r), int(c)); far.append(shape(o).distance(shapely.box(*[float(F(q, E15)) for q in b])))
    D.to_sinusoidal = keep
    print(f'mask: {n} pixels, {smaller} of 12 grids of the code smaller; {more} only in the rule, {less} only in the code; those are {min(far):.0f} to {max(far):.0f} m away' if far else f'mask: {n} pixels, {less} only in the code')


def tiles():
    n = bad = 0; size = 6; D.TILE_PX = size
    for _ in range(500):
        row0, col0, down, across = (int(k) for k in (*rng.integers(0, 40, 2), *rng.integers(1, 25, 2))); inside = rng.random((down, across)) < .8
        have = {(int(h), int(v)): rng.integers(-5, 90, (size, size)) for h in range(col0 // size - 1, (col0 + across) // size + 2) for v in range(row0 // size - 1, (row0 + down) // size + 2) if rng.random() < .7}
        kept = {}; D.read_tile = lambda path, layer, tile, dtype: (have[tile], {}); D.write_geotiff = lambda path, out, *a: kept.update(out=out) or path
        D.os = types.SimpleNamespace(replace=lambda a, b: None); D.shutil = types.SimpleNamespace(rmtree=lambda *a, **k: None); D.download_granule = lambda g, *a: g
        import datetime as dt
        spec = dict(short_name='X', version='1', layers=dict(a=('a', 'int16', -99))); grid = types.SimpleNamespace(height=down, width=across, row0=row0, col0=col0, mask=inside, transform=None)
        folder = types.SimpleNamespace(); folder = type('P', (), {'__truediv__': lambda s, o: s, 'mkdir': lambda s, **k: None})()
        D.layer_path = lambda *a: 'x'
        D.process_composite(spec, dt.date(2020, 5, 1), {k: types.SimpleNamespace(title='t') for k in have}, [], grid, folder, None, 1, True)
        mine, _ = R.mosaic([(h, v, 1, a.tolist()) for (h, v), a in have.items()], size, row0, col0, down, across, inside.tolist(), -99); n += down * across; bad += (np.array(mine) != kept['out']).sum()
    D.TILE_PX = 2400
    print(f'tiles: {n} pixels, {bad} different')


def season():
    n = figures = halves = tops = years = 0
    for block in range(60):
        m = 100; on = rng.choice([np.nan] + list(range(19, 36)), m); crop = rng.random(m) < .9; hard = rng.random(m)
        dev = np.where(rng.random((22, m)) < .1, np.nan, rng.uniform(-90, 60, (22, m))); dev = np.where(rng.random((22, m)) < .1, -60., dev); dry = rng.random((22, m)) < .4 * hard
        spi = np.where(rng.random((22, m)) < .1, np.nan, rng.integers(-3000, 2000, (22, m)) / 1000); vci = np.where(rng.random((22, m)) < .1, np.nan, rng.choice([1000, 3999, 4000, 5999, 6000, 8000], (22, m)) / 100)
        mai = np.where(rng.random((22, m)) < .1, np.nan, rng.choice([3000, 5000, 5001, 7500, 7501, 9000], (22, m)) / 100); sown = np.where(rng.random(m) < .1, np.nan, rng.choice([50, 75, 76, 84, 85, 100], m).astype(float))
        rain = dict(onset_week=on, onset_day=on, triggers=W.rules.rain_trigger(dry, dev, spi), dry_spell=dry, deviation=dev, spi=spi, dry_spell_weeks=np.zeros(m), longest_dry_spell=np.zeros(m))
        labels, summary = W.mws_classes(rain, vci, mai, sown, crop); cols = {k: v for k, _, v in W.layer_columns(2023, {**rain, 'onset_day': np.full(m, 160.)}, labels, summary, np.ones(m), sown) + W.causality_columns(2023, rain, vci, mai, sown, summary)}
        num = lambda x, k, gone: gone if np.isnan(x) else int(round(x * k))
        for j in range(m):
            o = num(on[j], 1, -1); n += 1; win = [(dry[i, j], not np.isnan(dev[i, j]) and dev[i, j] <= -60, num(spi[i, j], 1000, -10 ** 6), num(vci[i, j], 100, -1), num(mai[i, j], 100, -1)) for i in range(22)]
            l = json.loads(cols['drought_labels_2023'][j] or '[]'); full = [0] * (25 - len(l)) + l; m_ = R.counts(full, o, int(crop[j]), 'zero')
            if o == -1 or not crop[j]: assert cols['freq_of_drought_2023_at_threshold_0'][j] is None and cols['severe_moderate_drought_causality_2023'][j] is None
            else:
                assert [cols[f'number_of_weeks_in_{w}_drought_2023'][j] for w in ('no', 'mild', 'moderate', 'severe')] == m_['in_class'] and [cols[f'freq_of_drought_2023_at_threshold_{k}'][j] for k in range(4)] == m_['often']
                for k in range(4): figures += 1; other = abs(cols[f'intensity_of_drought_2023_at_threshold_{k}'][j] * 1000 - m_['strong'][k]) > .5; halves += other; assert not other or m_['often'][k] == 16
            c = R.causes(o, win, num(sown[j], 1, -1), 100, int(crop[j])); a, b = cols['severe_moderate_drought_causality_2023'][j], cols['mild_drought_causality_2023'][j]
            if c is None or not c['year']: assert a is None and b is None
            else:
                years += 1
                for t, name in ((a, 'worse'), (b, 'mild')): tops += 1; assert list(json.loads(t).items()) == [(R.text(k), q) for k, q in c[name]], (t, c)
    print(f'season: {n} watersheds; counts the same; intensity {figures} figures, {halves} different, all of them means over 16 weeks; {years} drought years, {tops} lists of causes, 0 different')


def modes():
    import pandas as pd
    X = project.script(); n = bad = empty = 0
    for _ in range(12):
        rows = []
        for i in range(25):
            r = dict(uid=str(i), percent_of_area_cropped_kharif_2020=float(rng.integers(0, 100)))
            for k in range(int(5)):
                gone = i % 5 == 0; r[f'vci_2020-7-{k}'] = np.nan if gone else float(rng.choice([0, 20, 40, 40.5, 60, 61, 100])); r[f'mai_2020-7-{k}'] = np.nan if gone else float(rng.choice([0, 25, 26, 50, 51, 100])); r[f'spi_2020-7-{k}'] = np.nan if gone else float(rng.choice([-2.5, -2, -1.5, -1, 0, .5, 1, 1.5, 2, 3]))
                r[f'dryspell_2020-7-{k}'] = int(rng.random() < .5); r[f'meteorological_drought_2020-7-{k}'] = int(rng.random() < .5)
            rows.append(r)
        out = X.calculation_df(2020, pd.DataFrame(rows), pd.DataFrame(dict(uid=[r['uid'] for r in rows])))
        for i, r in enumerate(rows):
            for name, k, low, high in (('vci', 100, 0, 10_000), ('mai', 100, 0, 10_000), ('spi', 1000, -10 ** 5, 10 ** 5)):
                v = [-10 ** 6 if np.isnan(r[f'{name}_2020-7-{q}']) else round(r[f'{name}_2020-7-{q}'] * k) for q in range(5)]
                n += 1; empty += v[0] == -10 ** 6; bad += R.usual_class(v, R.CUTS['script'][name], low, high, 'worst')[0] != out[f'{name}_2020_mode'][i]
    print(f'most frequent class: {n} rows, {empty} of them without a value, {bad} different')


if __name__ == '__main__': members(); groups(); storage(); masks(); tiles(); season(); modes()
