"""Replay CoRE Stack's past runoff fix against the Lean reference.

Usage: python history.py BACKEND_GIT RAIN.json WORKDIR
The reference should reject the code before the fix and accept the code after it. Needs `lake build`."""
import ast, json, pathlib, subprocess, sys, warnings
from fractions import Fraction
import numpy as np
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'reference'/'runoff'))
import source
repo, path, work = sys.argv[1:4]
FIX, FILE = 'd339b68f', 'computing/hydrology_gpu/algorithms/runoff.py'

def functions(rev):
    code = subprocess.run(['git', '-C', repo, 'show', f'{rev}:{FILE}'], capture_output=True, text=True, check=True).stdout
    env = {'cp': np, 'warnings': warnings}
    for n in ast.walk(ast.parse(code)):
        if isinstance(n, ast.FunctionDef) and n.name in ('calculate_runoff_cupy', 'compute_M'):
            n.decorator_list = []; exec(compile(ast.Module([n], []), rev, 'exec'), env)
    return env

rows = json.load(open(path)); uid = sorted({r[0] for r in rows}); n = len(rows)//len(uid)
at = {u: i for i, u in enumerate(uid)}; R = np.full((n, len(uid)), np.nan)
for u, k, r, h in rows: R[int(k), at[u]] = r
R = np.unique(R, axis=1).astype(np.float32).astype(float)
P, P5 = R[5:], np.array([R[d-5:d].sum(0) for d in range(5, n)])
for name, soil in (('A', 1), ('B', 2), ('C', 3), ('D', 4)):
    s = source.chain_local(source.gee_expressions(repo))(soil, 4, .03); S = [np.full(P.shape, x) for x in s]
    text = lambda c: ' '.join('%d/%d' % Fraction(float(v)).as_integer_ratio() for v in c)
    f = pathlib.Path(work)/'history.txt'; f.write_text('\n'.join([text(s)]+[text(c) for c in R.T])+'\n')
    out = subprocess.run([here/'.lake/build/bin/runoff', str(f)], capture_output=True, text=True, check=True).stdout.splitlines()
    want = np.array([[float(Fraction(v)) for v in l.split(' ')] for l in out]).T; assert want.shape == P.shape
    old, new = functions(FIX+'^'), functions(FIX)
    before = old['calculate_runoff_cupy'](P, P5, *[old['compute_M'](x, P5) for x in S], *S)
    after = new['calculate_runoff_cupy'](P, P5, *S)
    for when, got in (('before', before), ('after', after)):
        d = abs(got-want); print(f'soil {name}, {when} {FIX}: {(d > 1e-3).sum()} of {(want > 0).sum()} runoff days differ, largest {d.max():.2f} mm, total {got.sum()/R.shape[1]:.1f} mm against {want.sum()/R.shape[1]:.1f}')
