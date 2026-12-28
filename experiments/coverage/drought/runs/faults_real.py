"""How often whole percent change the 500 m layer in Chintamani: python faults_real.py. Needs numpy and scipy, and native/build/inputs/raw.
Vegetation, moisture, cropland and rain of each pixel come from reference/inputs/drought.py; triggers and classes are CoRE Stack's own functions."""
import contextlib, io, sys
import numpy as np
import project
sys.path[:0] = [str(project.root / 'reference/inputs')]
with contextlib.redirect_stdout(io.StringIO()): import drought as D
L, Q, U = (project.local(n) for n in ('classify', 'rainfall', 'rules')); crop = D.crop; at = D.cell.ravel(); seen = np.zeros(crop.shape, bool); seen[np.concatenate(D.OF)] = True; use = np.flatnonzero(crop & seen); at = at[use]
n = dict(vci=0, mai=0, values=0, windows=0, window=0, weeks=0, week=0, years=0, year=0); down = up = 0
lags = {}
for y in range(1981, 2026): o, k = D.year_onset(y); lags[y] = o - k
for j, s in enumerate(D.SEASONS):
    past = np.stack([D.best[p] for p in range(2000, s + 1)]); low, high = np.fmin.reduce(past, 0), np.fmax.reduce(past, 0)
    with np.errstate(all='ignore'): v = np.where(high > low, (D.best[s] - low) / (high - low) * 100, np.nan)
    vci = np.clip(np.fmin(v[0], v[1]), 0, 100)[:, use]; r = D.raw(f'mod16a2gf-{s}'); st = {D.dt.date.fromisoformat(q) for q in r['starts']}; mai = np.full(vci.shape, np.nan)
    for i, b in enumerate(D.W.STARTS):
        parts = [(c, D.W.overlap(c, D.W.window(s, b)) / (c[1] - c[0]).days) for c in D.W.composites(s) if D.W.overlap(c, D.W.window(s, b))]
        if any(c[0] not in st for c, _ in parts): continue
        E, P = (np.stack([np.array(r['data'][f'{q}{c[0]:%m%d}'], float).ravel()[use] for c, _ in parts]) for q in 'ep'); a = np.array([q for _, q in parts])[:, None]
        with np.errstate(all='ignore'): mai[i] = np.where(((E >= 0) & (P >= 0)).all(0) & ((a * P).sum(0) > 0), (a * E).sum(0) / (a * P).sum(0) * 100, np.nan)
    with np.errstate(all='ignore'): sown = np.where(D.valid[s] > 0, D.count[s][:, D.KHARIF].sum(1) / np.maximum(D.valid[s], 1) / D.k * 100, np.nan)[use]
    rain = D.rain[s]; normal = np.stack([D.rain[p] for p in range(1981, s)]).mean(0); past = np.stack([D.four(D.rain[p]) for p in range(1981, s)]); spi = D.spi(D.four(rain), past); dev = Q.deviation_pct(D.four(rain), D.four(normal)); dry = U.dry_weeks(rain, normal)
    trig = np.stack([U.rain_trigger(U.dry_spell_in_window(dry[w - 1:w + 3]), dev[i], spi[i]) for i, w in enumerate(D.W.STARTS)]).reshape(22, -1)[:, at]
    o, _ = D.year_onset(s, np.median(np.stack([lags[p] for p in range(1981, s)]), 0)); week = np.array([D.W.week_of(D.dt.date(s, 1, 1) + (int(q) - 1) * D.W.DAY) for q in o.ravel()], float)[at]
    run = lambda a, b: L.classify_arrays(week[None], trig[:, None], a[:, None], b[:, None], sown[None], np.ones((1, len(use)), bool), np.zeros((22, 1, len(use))), np.zeros((1, len(use))), np.zeros((1, len(use))))
    (l0, s0), (l1, s1) = run(vci, mai), run(np.round(vci), np.round(mai)); w = lambda a, b: L.window_classes(week, trig, a, b, sown)
    n['values'] += vci.size; n['vci'] += (U.vci_class(vci) != U.vci_class(np.round(vci))).sum(); n['mai'] += (U.mai_class(mai) != U.mai_class(np.round(mai))).sum()
    c0, c1 = w(vci, mai), w(np.round(vci), np.round(mai)); n['windows'] += (c0 > 0).sum(); n['window'] += (c0 != c1).sum(); up += (c1 > c0).sum(); down += (c1 < c0).sum()
    n['weeks'] += (l0[l0 != 255] > 0).sum(); n['week'] += (l0 != l1).sum(); year = lambda q: q[2].astype(int) + q[3] > 5; n['years'] += year(s0).sum(); n['year'] += (year(s0) != year(s1)).sum()
print(f"{len(use)} cropland pixels, 9 seasons. Level of VCI changed in {n['vci']} and of MAI in {n['mai']} of {n['values']} values")
print(f"window classes: {n['window']} changed, {down} milder and {up} worse, beside {n['windows']} windows with a drought class; weekly classes: {n['week']} changed beside {n['weeks']}; drought years of a pixel: {n['year']} changed beside {n['years']}")
