"""The definitions that translate.py wrote, evaluated by Lean, against the answers of the built program: defs_against_program.py COPY. For each month with an index or
with reason 5: is_index holds for the answer and for no neighbour, and is_undecided holds exactly with reason 5."""
import pathlib, subprocess, sys, random
root = pathlib.Path(sys.argv[1]).resolve(); here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here)); import own
qs = [q for q in own.questions(400, 11) if len(q) < 200 and q[3] == 4]; work = here / 'defs'; work.mkdir(exist_ok=True)
(work / 'i').write_text(''.join(' '.join('M' if x is None else str(x) for x in q) + '\n' for q in qs)); subprocess.run([root / 'native/build/spei/spei', work / 'i', work / 'o'], check=True, capture_output=True)
R = random.Random(1); every = []; fives = []
for q, l in zip(qs, (work / 'o').read_text().split('\n')):
    a = l.split()
    if a[0] != '0': continue
    first, s_, e_, least, x, b, far, *v = q
    for i in range(len(v) - 6):      # one month: the first list
        z, why, cut, m = a[1 + 4 * i:5 + 4 * i]
        if why in '05': r = [v[j] for j in range(i % 12, len(v), 12) if v[j] is not None and s_ <= first + j // 12 <= e_]; (fives if why == '5' else every).append((x, b, far, r, v[i], z, cut, why))
R.shuffle(every); cut = [e for e in every if e[6] == '1'][:20]; every = [e for e in every if e[2] < 100][:14] + [e for e in cut if e[2] < 100][:6] + [e for e in fives if e[2] < 400][:4]; L = lambda n: f'({n})'
out = ['import Defs', 'open Spei.Vox']
for x, b, far, r, s, z, c, why in every:
    l = '[' + ', '.join(map(L, r)) + ']'; y = 0 if z == 'M' else int(z)
    out.append(f'#eval (is_undecided {x} {b} {far} {l} ({s}), is_index {x} {b} {far} {l} ({s}) ({y}) {c}, is_index {x} {b} {far} {l} ({s}) ({y + 1}) {c}, is_index {x} {b} {far} {l} ({s}) ({y - 1}) {c}, is_index {x} {b} {far} {l} ({s}) ({y}) {1 - int(c)}, has_curve {l} ({s}), is_scale {x} {b} {far})')
(work / 'T.lean').write_text('\n'.join(out) + '\n'); lean = next(pathlib.Path.home().glob('.elan/toolchains/*' + (root / '.tools/mathlib-local/lean-toolchain').read_text().strip().split(':')[1] + '/bin/lean'))
r = subprocess.run([lean, '-j1', 'T.lean'], cwd=work, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'LEAN_PATH': str(root / 'native/build/spei_lean/lean')}); lines = r.stdout.strip().split('\n')
want = ['(true, false, false, false, false, true, true)' if e[7] == '5' else '(false, true, false, false, false, true, true)' for e in every]
print(len(every), 'months,', len(fives), 'with reason 5;', sum(a != b for a, b in zip(lines, want)) + abs(len(lines) - len(want)), 'differ', [x for x in zip(lines, want, every) if x[0] != x[1]][:2], r.stderr[:300])
