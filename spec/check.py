"""Compare the Lean reference with CoRE Stack's own daily runoff loop.

Usage: python check.py BACKEND_GIT RAIN.json WORKDIR
RAIN.json holds [uid, day, rain, hourly images] rows. Needs `lake build`."""
import json, pathlib, subprocess, sys
from fractions import Fraction
import numpy as np
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'reference'/'runoff'))
import rolling, source
repo, path, work = sys.argv[1:4]
rows = json.load(open(path)); uid = sorted({r[0] for r in rows}); n = len(rows)//len(uid)
at = {u: i for i, u in enumerate(uid)}; R = np.full((n, len(uid)), np.nan)
for u, k, r, h in rows: R[int(k), at[u]] = r
assert not np.isnan(R).any()
R = np.unique(R, axis=1).astype(np.float32)
s = source.chain_local(source.gee_expressions(repo))(4, 4, .03)

def reference(rain):
    """Runoff from day 5 on, days by series, NaN where the reference says missing."""
    frac = lambda v: '-' if np.isnan(v) else '%d/%d' % Fraction(float(v)).as_integer_ratio()
    f = pathlib.Path(work)/'rain.txt'
    f.write_text('\n'.join([' '.join(map(frac, s))]+[' '.join(map(frac, c)) for c in rain.T])+'\n')
    out = subprocess.run([here/'.lake/build/bin/runoff', str(f)], capture_output=True, text=True, check=True).stdout.splitlines()
    q = np.array([[np.nan if v == '-' else float(Fraction(v)) for v in l.split(' ')] for l in out]).T
    assert q.shape == (rain.shape[0]-5, rain.shape[1]); return q

def theirs(rain):
    """Their loader turns gaps in the lead-in days into zeros, as the loop does for later days."""
    return rolling.run(repo, np.nan_to_num(rain[:5]), rain[5:].copy(), s)[0]

want, got = reference(R), theirs(R); d = abs(want-got)
print(f'Real rain, soil D: {want.size} point-days, {(want > 0).sum()} with runoff')
print(f'Differences above 0.001 mm: {(d > 1e-3).sum()}, largest {d.max():.3f} mm, total below zero on those: ', end='')
total = rolling.run(repo, R[:5].copy(), R[5:].copy(), s)[1]; print((total[d > 1e-3] < 0).sum())

rng = np.random.default_rng(1); G = R.copy(); G[rng.random(G.shape) < .02] = np.nan
q, z = reference(G), theirs(G); gap = np.isnan(q)
print(f'\nWith 2% of the days removed: the reference reports {gap.sum()} point-days missing, CoRE Stack {np.isnan(z).sum()}')
print(f'Where the reference has a value, differences above 0.001 mm: {(abs(q-z)[~gap] > 1e-3).sum()}')
low, high = (z < want-1e-3)[gap].sum(), (z > want+1e-3)[gap].sum()
print(f'On the missing ones, CoRE Stack is below the runoff of the complete record on {low} and above it on {high}')
