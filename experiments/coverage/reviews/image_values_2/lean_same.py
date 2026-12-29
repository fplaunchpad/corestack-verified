"""The definitions that translate.py wrote in Lean, run by Lean, against the Vox program: kernel with less = p - q and plus = p + q."""
import pathlib, random, subprocess, shutil
O = pathlib.Path(__file__).resolve().parent; W = O/'tmp/same'; shutil.rmtree(W, ignore_errors=True); W.mkdir(); D = (O/'base/native/build/image_values_lean/lean/Defs.lean').read_text()
v = (pathlib.Path(__import__('os').environ['REPO']+'/.tools/mathlib-local/lean-toolchain')).read_text().strip().replace('/', '--').replace(':', '---'); lean = pathlib.Path.home()/'.elan/toolchains'/v/'bin/lean'
r = random.Random(7); G = 10**9; l = []
for _ in range(1500):
    m = r.choice((5, 100, 50000, G)); p, q = r.randint(-m, m), r.randint(-m, m)
    if p + q: l.append((p, q, *r.choice(((1, 1), (10**6, 1), (r.randint(1, G), r.randint(1, G))))))
(W/'in').write_text(''.join(f'3 4 1 0 {a} {b} 0 {p} 0 0 {q} 0 0\n3 3 1 0 {a} {b} 0 {p} 0 0 {q} 0 0\n' for p, q, a, b in l)); subprocess.run([O/'base/native/build/image_values/image_values', W/'in', W/'out'], check=True, capture_output=True); got = (W/'out').read_text().split('\n')
s = ', '.join(f'({p},{q},{a},{b},{(got[2*i+1].split()[1] if got[2*i+1].split()[1] != "M" else 0)})' for i, (p, q, a, b) in enumerate(l))
parts = [s_ for s_ in [l[i:i+100] for i in range(0, len(l), 100)]]
body = ''.join(f'def d{j} : List (Int × Int × Int × Int × Int) := [' + ', '.join(f'({p},{q},{a},{b},{got[2*(100*j+i)+1].split()[1].replace("M", "0")})' for i, (p, q, a, b) in enumerate(c)) + ']\n' for j, c in enumerate(parts))
f = 'open Values.Vox in\ndef one (t : Int × Int × Int × Int × Int) : IO Unit := do\n  let (p, q, a, b, k) := t\n  IO.println s!"{low_figure (top_less p 1 q 1) (top_plus p 1 q 1) a b} {high_figure (top_less p 1 q 1) (top_plus p 1 q 1) a b} {is_largest a b (top_wide p 1 1) (low_both 1 1) (top_square p 1 q 1) k} {decide (top_square p 1 q 1 < 0)}"\n'
(W/'Go.lean').write_text(D + body + f + 'def main : IO Unit := do\n' + ''.join(f'  for t in d{j} do one t\n' for j in range(len(parts))))
o = subprocess.run([lean, '-j1', '--run', 'Go.lean'], cwd=W, capture_output=True, text=True); a = o.stdout.split('\n')[:-1]; bad = 0; print(o.stderr[:300])
for i, x in enumerate(a):
    lo, hi, ok, neg = x.split(); k, m = got[2*i].split(), got[2*i+1].split(); bad += not (lo == hi == k[1] and (neg == 'true' and m[1:] == ['M', '7'] or neg == 'false' and ok == 'true' and m[2] == '0'))
print(len(a), 'pairs of', len(l), bad, 'differ')
