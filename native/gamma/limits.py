"""Which windows stay open, by the shape, the share of the mean and the dry years: limits.py [FROM TO [RUNNER]]. Made-up past years, 0 to 3 of them dry,
for the shapes from FROM to TO in the lists below, or for all. Prints the shares of the mean that are open, and beside them the share of the limit itself, where the
SPI is -1.5. Stops with 1 when one is open for a shape from CLEAR on up to 49,900, or when a side is not that of scipy. In two
processes 0 200 takes 3 min, 1000 17000 70 s, 19000 25000 80 s, 30000 40000 70 s, 49000 49800 2 min and 50300 80000 30 s."""
import subprocess, sys; from concurrent.futures import ThreadPoolExecutor; import numpy as np; from scipy.special import gammainc, gammaincinv
from windows import OUT
CLEAR = 1
first, last = map(float, sys.argv[1:3] or (0, 1e9)); program = sys.argv[3] if len(sys.argv) > 3 else str(OUT / 'run')
def shape(p): m = sum(p) / len(p); g = -np.mean(np.log1p((np.array(p, float) - m) / m)); return (1 + np.sqrt(1 + 4 * g / 3)) / (4 * g)
def years(a, n, rng):
    """`n` wet years with a shape near `a`."""
    if a >= 1000: z = rng.normal(size=n); z = (z - z.mean()) / z.std(); return [int(1e11 * (1 + v / np.sqrt(a))) for v in z]
    while True:
        p = [int(v) + 1 for v in rng.gamma(a, 1e11 / a, n)]
        if abs(shape(p) / a - 1) < .05: return p
SHARES = (.001, .02, .1, .3, .5, .58, .7, .8, .9, .95, .98, .99, .995, 1, 1.005, 1.02, 1.1, 1.5, 5, 1000)
def one(job):
    a, n, dry = job; wet = n - dry; p = years(a, wet, np.random.default_rng([n, dry, int(100 * a)])); s = shape(p); m = sum(p) / wet
    want = (.0668072012 * n - dry) / wet; near = gammaincinv(s, want) / s; few = a < 1000        # large shapes take seconds for a window
    f = {*(SHARES if few else SHARES[::3]), *(near + d / np.sqrt(s) for d in ((-3, -1, -.3, -.03, -.001, .001, .03, .3, 1) if few else (-1, -.01, .01, 1)))}
    f = sorted(v for v in f | ({near * v for v in (1e-4, .01, .3, .9, .99, .999, 1.001, 1.01, 1.1, 2)} if few else set()) if int(v * m) > 0)
    out = subprocess.run([program, 'bounds'], input=''.join(f'{int(v * m)} {n} ' + ' '.join(map(str, p + [0] * dry)) + '\n' for v in f), capture_output=True, text=True, check=True).stdout.splitlines()
    left = []; wrong = 0
    for v, l in zip(f, out, strict=True):
        low, high = map(int, l.split()); d = dry * 10**9; side = 'low' if d + wet * high < 66_807_201 * n else 'not low' if d + wet * low >= 66_807_202 * n else None
        if side is None: left.append(float(f'{v:.4g}'))
        else: wrong += side != ('low' if gammainc(s, s * int(v * m) / m) < want else 'not low')
    return s, n, dry, near, len(f), left, wrong
FEW = (.15, .25, .3, .34, .5, .7, .9, 1, 1.2, 1.5, 2, 3, 10, 50, 200); MANY = (1000, 3000, 6000, 10_000, 17_000, 19_000, 20_000, 25_000, 30_000, 40_000, 49_000, 49_800, 50_300, 52_000, 80_000)
jobs = [(a, n, dry) for a in (*FEW, *MANY) if first <= a <= last for n, dry in ((44, 0), (3, 0), (36, 2), (45, 3), (15, 1), (40, 1))[::1 if a < 1000 else 2 if a < 20_000 else 3]]
bad = windows = 0
with ThreadPoolExecutor(2) as pool:
    for s, n, dry, near, k, left, wrong in pool.map(one, jobs):
        print(f'shape {s:8.6g}, {dry} of {n:2} years dry, limit {near:.3g}, {k} windows: open', left or 'none', f'WRONG {wrong}' if wrong else '', flush=True)
        windows += k; bad += wrong + (len(left) if CLEAR <= s <= 49_900 else 0)
print(windows, f'windows; open from a shape of {CLEAR} to 49,900, or on a wrong side:', bad); sys.exit(bad > 0)
