"""The definition in Vox and the one in Lean, run on the same certificates: some right, and many with one number changed by 1 or by more.
Needs build.sh, and Mathlib from `lean/check.py keep`. usage: join.py [LEAN FILE]
Leaves build/gamma/join.txt and join.answers for breaks.py. The definitions are the same as far as these lines can tell. That is a test, not a proof."""
import random, sys, subprocess, os, pathlib
from windows import windows, OUT
from real import run, line
from lean.check import tools, to, here
random.seed(3)
W = random.sample(windows()[0], 4) + [([3, 0, 9, 4, 0, 11], 2), ([3, 0, 9, 4], 10**6), ([5000, 5010, 4990, 5020], 4000), ([1, 10**9, 7], 10**7), ([5, 5, 5], 4), ([], 1)]
lines = run('proofs', [line(*w) for w in W]); tests = list(lines)
for l in lines:
    # x, how many years, the years, low, high, window, halvings, five spans, and three chains, each with its length first
    v = l.split(); n = int(v[1]); at = n + 16; many = []; ends = []
    while at < len(v): many += range(at + 1, at + 1 + 2 * int(v[at])); at = many[-1] + 1; ends += [at - 2, at - 1]
    for i in [0, *range(2, n + 16), *ends, *random.sample(many, min(20, len(many)))]:
        for d in (1, -1, random.choice((10**11, -10**11)), 'negative'):
            new = str(-int(v[i])) if d == 'negative' else str(int(v[i]) + d)
            if (i == 0 or 2 <= i < n + 4) and abs(int(new)) >= 2**62: continue     # past, window and answer are machine integers
            if i == n + 5 and abs(int(new)) > 1000: continue                   # halvings: a power of 2 that large is not worked out
            t = list(v); t[i] = new; tests.append(' '.join(t))
data = OUT / 'join.txt'; data.write_text('\n'.join(tests) + '\n')
vox = run('check', tests)
path = [OUT / 'lean', to / '.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
file = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here / 'Join.lean'
r = subprocess.run([tools / 'lean', '--run', file, data], env=os.environ | {'LEAN_PATH': ':'.join(map(str, path))}, capture_output=True, text=True)
assert r.returncode == 0, r.stdout[-500:] + r.stderr[-500:]
lean = r.stdout.splitlines(); assert len(lean) == len(vox) == len(tests), (len(lean), len(vox), len(tests))
other = [t for t, a, b in zip(tests, vox, lean) if a != b]
assert not other, (len(other), other[0][:300])
assert set(vox[:len(lines)]) == {'true'}
(OUT / 'join.answers').write_text('\n'.join(lean)); yes = vox.count('true'); assert min(yes, len(vox) - yes) > len(vox) // 10, yes
print(f'{len(tests)} certificates: {yes} right and {len(vox) - yes} wrong, Vox and Lean agree on all')
