"""Compares rule.py with CoRE Stack's hazard code on made-up pixels. Run with .tools/venv/bin/python, about half a minute."""
import numpy as np

import project as p
from rule import M, fires, pixel

N, Y0 = 6000, 2004
rng = np.random.default_rng(1)
got = {}


def check(name, bad, n): a, b = got.get(name, (0, 0)); got[name] = (a + n, b + int(bad))


def make_trees(end):
    q = rng.choice([0.03, 0.2, 0.5, 0.9], N)[:, None]
    flip = lambda y: (rng.random((N, 1)) < q)[:, 0]
    glc = {y: flip(y) for y in range(2003, 2023)}; dw = {y: flip(y) for y in range(2015, end + 1)}; sat = {y: flip(y) for y in range(2017, end + 1)}
    asset = p.trees(glc, dw, sat, end)
    votes = []
    for y in range(Y0, end + 1):                              # entry 171, in our own words
        g = (glc[y] | glc[y + 1] if y < 2022 else glc[y]) if y <= 2022 else np.zeros(N, bool)
        n = (y <= 2022) + (y >= 2015) + (y >= 2017)
        votes.append((g.astype(int) + (dw[y] if y >= 2015 else 0) + (sat[y] if y >= 2017 else 0)) >= (1 if n == 1 else 2))
    return asset, np.array(votes).T.astype(int)


for hazard, end in [(h, e) for h in ('fire', 'rain', 'wind', 'drought') for e in (2024, 2021)]:
    p.reset(N)
    last = max(end, 2024); years = range(Y0, last + 1); Y = len(years)
    asset, votes = make_trees(end)
    votes = np.hstack([votes, np.zeros((N, Y - votes.shape[1]), int)])
    level = rng.choice([0.05, 0.3, 0.6], N)[:, None]; noise = rng.choice([0.02, 0.1, 0.4], N)[:, None]
    green = np.clip(np.round(1e6 * level * (1 + noise * rng.standard_normal((N, Y + 1)))), 0, 761000).astype(int)
    seen = rng.random((N, Y + 1)) > rng.choice([0, 0.1, 0.5], N)[:, None]
    for i, y in enumerate(range(Y0, last + 2)):
        if y <= 2025: p.scene(green[:, i] / 1e6, seen[:, i], y, 12, 1)
    a = dict(end=end - Y0 + 1, stop=21)
    if hazard == 'fire':
        raw = np.where(rng.random((N, Y)) < rng.choice([0, 0.1, 0.4, 0.8], N)[:, None], rng.integers(301, 5000, (N, Y)), 0)
        p.DATA['MODIS/061/MOD14A1'] = [p.on(p.Image.of('MaxFRP', raw[:, i]), y, 12, 1) for i, y in enumerate(years)]
        p.fire_index.fire_index(1, end_year=2024); index = raw
        table = p.DATA[p.FIRE]
        days = (raw > 0).astype(int)
        f = p.fire_images.prepare_frp_images(table, 2004, 2024)
        for i in range(N):
            want = fires(list(map(int, raw[i])), list(map(int, days[i])))
            have = [1000 * p.band(f['mean'], 'mean')[0][i], 10 * p.band(f['max'], 'max')[0][i], 1000 * p.band(f['count'], 'sum')[0][i]]
            check('fire images', any(abs(x - w) > 0.501 for x, w in zip(have, want)), 1)
    elif hazard == 'rain':
        x = np.where(rng.random((N, Y)) < 0.5, rng.integers(2, 60, (N, Y)), rng.integers(60, 400, (N, Y)))
        p.DATA['UCSB-CHG/CHIRPS/DAILY'] = [p.on(p.Image.of('precipitation', v), y, m, 1) for i, y in enumerate(years) for m, v in ((8, x[:, i]), (9, x[:, i] // 3))]
        p.rain_index.rainfall_index(1, end_year=2024)
        table = p.DATA[p.RAIN]
        index = np.array([p.band(table, f'Hm_{y}')[0] for y in years]).T.round().astype(int)
    elif hazard == 'wind':
        index = np.round(1000 * rng.uniform(5, 20, (N, Y))).astype(int); gap = rng.random((N, Y)) < 0.05
        p.DATA[p.WIND] = p.Image.cat([p.Image.of(f'WSmax_{y}', index[:, i] / 1000, ~gap[:, i]) for i, y in enumerate(years)])
        index = np.where(gap, M, index); a.update(way=1, edge=15000, always=1)
    else:
        index = np.round(1e6 * rng.normal(0, 1.2, (N, Y))).astype(int); gap = rng.random((N, Y)) < 0.05
        p.DATA[p.constants.SPEI3_ASSET_GEE_PATH] = p.Image.cat([p.Image.of(f'y{y}_m07_09', index[:, i] / 1e6, ~gap[:, i]) for i, y in enumerate(years)])
        index = np.where(gap, M, index); a.update(way=2, edge=-10**6, always=1)
    yearly, mean = p.score(hazard, end)
    B = {k: [p.band(yearly, f'{k}_{y}') for y in range(Y0, end + 1)] for k in ('resistance', 'resilience', 'resistance_class', 'resilience_class')}
    tree = [p.band(p.DATA[asset], k)[0] for k in ('length', 'start_year', 'end_year')]
    zs = [p.band(table, f'zScore_{y}') for y in years] if hazard in ('fire', 'rain') else None
    mq, ms = p.band(mean, 'resistance_class'), p.band(mean, 'resilience_class')
    for i in range(N):
        g = [int(v) if o else M for v, o in zip(green[i], seen[i])]
        r = pixel(list(map(int, index[i])), list(map(int, votes[i])), g, **a)
        n, b, e = r['run']
        if zs:                                               # the same with z given, in millionths
            t = [int(round(1e6 * v[i])) if m[i] else M for v, m in zs]
            check('z given instead of worked out', pixel(t, list(map(int, votes[i])), g, **dict(a, way=3, edge=10**6))['years'] != r['years'], 1)
        check('forest period', [t[i] for t in tree] != ([n, b + Y0 - 1, e + Y0 - 1] if n else [0, 0, 0]), 1)
        if zs:
            for (v, m), w in zip(zs, r['z']): check('z', m[i] != (w != M) or m[i] and abs(1000 * v[i] - w) > 0.501, 1)
        blind = False
        for y, (state, rt, re, q, c) in enumerate(r['years']):
            h = [B[k][y][0][i] if B[k][y][1][i] else None for k in B]
            if state == 3:                                   # the rule gives no class
                kind = 'no value of the event year or no baseline' if h[2] is not None else 'no next year'
                check(f'event without class, {kind}: code gives class {h[2] and int(h[2])}', 0, 1); blind |= h[2] is not None; continue
            if state < 4: check('year without a score', any(v is not None for v in h), 1); continue
            check('class', h[2:] != [q, c], 1)
            check('resistance', abs(1000 * h[0] - rt) > 0.5 + 1e-6 * abs(rt), 1)
            check('resilience', (h[1] is None) != (re == M) or re != M and abs(1000 * h[1] - re) > 0.5 + 1e-6 * abs(re), 1)
        h = (mq[0][i] if mq[1][i] else M, ms[0][i] if ms[1][i] else M)
        check('mean class' + (', a year without class in the rule' if blind else ''), h != r['mean'], 1)
for k, (n, bad) in sorted(got.items()): print(f'{k:75} {n:9,} cases, {bad:6,} different')
