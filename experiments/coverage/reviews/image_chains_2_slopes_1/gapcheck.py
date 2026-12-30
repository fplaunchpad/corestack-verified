"""gapcheck.py ROOT N SEED: the translation of cosine_spec.ml that Lean proves things of (Defs.lean, Values.Vox.decided), evaluated by Lean on N questions, against
the steep answer of the compiled program. A difference would be a translation that says another thing than the code. Needs ROOT/native/build/image_chains_2_lean (check.py keep)."""
import pathlib, random, re, subprocess, sys, signal, os
sys.path.insert(0, str(pathlib.Path(__file__).parent)); signal.alarm(900)
import mine
root = pathlib.Path(sys.argv[1]); n, seed = int(sys.argv[2]), int(sys.argv[3]); R = random.Random(seed); G = 10**9
built = root / 'native/build/image_chains_2_lean'; work = built / 'lean'; to = built / 'mathlib'
home = pathlib.Path.home(); version = (root / '.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
sys.argv = [sys.argv[0]]; import importlib.util
qs = []
import math
from fractions import Fraction as F
while len(qs) < n:
    lat = R.choice([0, 30*G, -45*G, 60*G, R.randint(-60*G, 60*G), R.randint(-60*G, 60*G), R.randint(-60*G, 60*G)])
    per, deg = R.choice([(1200, 111195052), (1, 2500), (R.randint(1, 10**6), R.randint(1, 112*10**6))])
    top, under = R.choice([(1, 3), (1, 1), (R.randint(1, G), R.randint(1, G))])
    c = float(mine.cos2(abs(lat))); s = 2 * deg / 1000 / per; y = R.randint(-int(min(11000, s * math.sqrt(top / under))), int(min(11000, s * math.sqrt(top / under))))
    K = top / under * s * s - y * y; x = int(math.sqrt(max(0, K * c))) + R.choice([-1, 0, 1, 2]); x = max(-11000, min(11000, x * R.choice([1, -1])))
    w, so = R.randint(-1000, 10000 - max(0, x)), R.randint(-1000, 10000 - max(0, y))
    if not (-1000 <= w + x <= 10000 and -1000 <= so + y <= 10000): continue
    qs.append([1, 0, w, w + x, so, so + y, lat, per, deg, top, under])
lines = '\n'.join(' '.join(map(str, q)) for q in qs) + '\n'; d = root / 'gap_tmp'; d.mkdir(exist_ok=True); (d / 'in').write_text(lines)
subprocess.run([str(root / 'native/build/image_chains_2/image_chains_2_slopes'), str(d / 'in'), str(d / 'out')], check=True, stdout=subprocess.DEVNULL)
prog = [l.split() for l in (d / 'out').read_text().splitlines()]
calls = '\n'.join(f'#eval Values.Vox.decided ({q[6]}) ({q[3]-q[2]}) ({q[5]-q[4]}) {q[7]} {q[8]} {q[9]} {q[10]}' for q in qs)
(work / 'Gap.lean').write_text(f'import Defs\n{calls}\n')
paths = [work, to / '.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
r = subprocess.run([home / '.elan/toolchains' / version / 'bin/lean', 'Gap.lean'], cwd=work, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'HOME': str(home), 'LEAN_PATH': ':'.join(map(str, paths))})
vals = re.findall(r'-?\d+', r.stdout); (work / 'Gap.lean').unlink()
if len(vals) != n: sys.exit(f'Lean said: {r.stdout[:300]} {r.stderr[:300]}')
bad = 0; kinds = {}
for q, p, v in zip(qs, prog, vals):
    want = {'0': ['0', '0', '0'], '1': ['0', '1', '0'], '2': ['0', 'M', '5']}[v]; kinds[v] = kinds.get(v, 0) + 1
    if p != want: bad += 1; print('DIFF', q, p, v) if bad < 5 else None
print(n, 'questions; Lean decided', kinds, ';', bad, 'differ from the program')
