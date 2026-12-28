"""Writes a made-up map of the size of a district, runs the calculation on it, and prints time and memory.

speed.py [DIVISIONS] : 1 by default. 12 million pixels, 7 million inside, about 800,000 with forest."""
import pathlib, struct, subprocess, sys
import numpy as np
divisions = int(sys.argv[1]) if len(sys.argv) > 1 else 1
out = pathlib.Path(__file__).resolve().parent.parent/'build'/'deforestation'
n = 12_000_000
rng = np.random.default_rng(1)
inside = np.zeros(n, 'i4'); inside[rng.permutation(n)[:7_000_000]] = 1
division = rng.integers(0, divisions, n) if divisions > 1 else np.ones(n, 'i8')
s1 = (rng.random(n) < 0.115).astype('i4')
def later(s): return np.where(s == 1, rng.random(n) > 0.1, rng.random(n) < 0.012).astype('i4')
s2 = later(s1); s3 = later(s2)
def far(s):
    d = np.floor(25 * np.sqrt(np.floor(rng.exponential(3, n))**2 + np.floor(rng.exponential(2, n))**2 + 1)).astype('i4')
    return np.where(s == 1, np.minimum(d, 100_000), 0)
d1, d2, d3 = far(s1), far(s2), far(s3)
with open(out/'speed.bin', 'wb') as f:
    f.write(struct.pack('<6q', n, 2005, 2010, 2015, 1, 1))
    for c in (inside, division, s1, s2, s3, d1, d2, d3): f.write(np.asarray(c, '<i4').tobytes())
print('forest inside in each year', [int(((s == 1) & (inside == 1)).sum()) for s in (s1, s2, s3)])
r = subprocess.run(['/usr/bin/time', '-l', out/'run', out/'speed.bin', out/'speed.out'], capture_output=True, text=True)
lines = r.stdout.splitlines()
print(r.returncode, len(lines), 'lines;', '; '.join(x for x in lines if x.split()[0].split('.')[-1] in ('status', 'N', 'T', 'rest')))
print('\n'.join(x.strip() for x in r.stderr.splitlines() if 'real' in x or 'maximum resident' in x or 'peak' in x))
