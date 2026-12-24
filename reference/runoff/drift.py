"""Does the running five-day total change runoff on real rain?

Usage: python drift.py BACKEND_GIT RAIN.json
RAIN.json holds [uid, day, rain, hourly images] rows whose first five days are
the lead-in. Land is assumed: cropland at slope 0.03, each soil group in turn."""
import json, sys
import numpy as np
import rolling, source
repo, path = sys.argv[1:3]
rows = json.load(open(path)); uid = sorted({r[0] for r in rows}); n = len(rows)//len(uid)
at = {u: i for i, u in enumerate(uid)}; R = np.full((n, len(uid)), np.nan)
for u, k, r, h in rows: R[int(k), at[u]] = r
assert not np.isnan(R).any()
print('Days', n-5, '; points', len(uid), '; distinct rain series', len(np.unique(R, axis=1).T), '; hourly images per day', sorted({r[3] for r in rows}))
R = np.unique(R, axis=1).astype(np.float32)
fresh = np.array([R[d-5:d].astype(float).sum(0) for d in range(5, n)]); today = R[5:]
chain = source.chain_local(source.gee_expressions(repo)); formula = source.gpu_function(repo)
for soil, name in zip((1, 2, 3, 4), 'ABCD'):
    s = chain(soil, 4, .03)
    q, total = rolling.run(repo, R[:5], R[5:], s)
    want = formula(today.astype(float), fresh, *[np.full(fresh.shape, x) for x in s])
    if name == 'A':
        print(f'Running total: largest error {abs(total-fresh).max():.1e} mm, below zero on {(total < 0).sum()} of {total.size} point-days')
        print(f'Heaviest day with a total below zero: {today[total < 0].max():.1f} mm')
    lost = (abs(q-want) > .01)
    print(f'Soil {name}: threshold {s[0]/5:.1f} mm, point-days changed {lost.sum()}, runoff lost {(want-q)[lost].sum():.2f} mm, year total {want.sum():.0f} mm')
rng = np.random.default_rng(1); s = chain(3, 4, .03); wet = rng.uniform(1, 60, (5, 20000))
q, total = rolling.run(repo, np.zeros((5, 20000)), np.vstack([wet, np.zeros((5, 20000)), np.full((1, 20000), 100.)]), s)
print(f'Synthetic, five wet days, five dry, then 100 mm on soil C: total below zero in {(total[-1] < 0).mean():.0%}, runoff there {np.unique(q[-1][total[-1] < 0])}, elsewhere {np.unique(q[-1][total[-1] >= 0]).round(2)}')
for a in np.arange(1, 600)/10:
    r = np.zeros((7, 1)); r[0], r[1], r[6] = a, .1, 100
    q, total = rolling.run(repo, np.zeros((5, 1)), np.vstack([r[:2], np.zeros((5, 1)), r[6:]]), s)
    if total[-1, 0] < 0: print(f'Small example: {a} mm, 0.1 mm, five dry days, 100 mm. Total {total[-1,0]:.2g}, runoff {q[-1,0]}'); break
