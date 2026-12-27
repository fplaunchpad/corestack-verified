"""Which windows stay open, by the shape and the share of the mean: limits.py [FROM TO [RUNNER]]. Made-up past years that are almost
alike, 3 and 44 of them, for the shapes from FROM to TO in the list below: all without them.
Prints for each shape the shares that are open. Stops with 1 when one is open for a shape from 200 to 49,900, or when a side is not that of scipy. About 7 min in two
processes for all; 1 to 2 min each for 0 19000, 20000 25000, 30000 40000, 49000 50300 and 52000 80000."""
import subprocess, sys; from concurrent.futures import ThreadPoolExecutor; import numpy as np; from scipy.special import gammainc, gammaincinv
from windows import OUT
first, last = map(int, sys.argv[1:3] or (0, 10**9)); program = sys.argv[3] if len(sys.argv) > 3 else str(OUT / 'run')
def shape(p): m = sum(p) / len(p); g = -np.mean(np.log1p((np.array(p, float) - m) / m)); return (1 + np.sqrt(1 + 4 * g / 3)) / (4 * g)
def years(a, n, rng): z = rng.normal(size=n); z = (z - z.mean()) / z.std(); return [int(1e11 * (1 + v / np.sqrt(a))) for v in z]
SHARES = (.001, .02, .1, .3, .5, .58, .7, .8, .9, .95, .98, .99, .995, 1, 1.005, 1.02, 1.1, 1.5, 5, 1000)
def one(job):
    a, n = job; p = years(a, n, np.random.default_rng(n + a)); s = shape(p); m = sum(p) / n; near = gammaincinv(s, .0668072) / s
    f = [*SHARES, *(near + d / np.sqrt(s) for d in (-3, -1, -.3, -.03, -.001, .001, .03, .3, 1))]; f = sorted(v for v in f if v > 0)
    out = subprocess.run([program, 'bounds'], input=''.join(f'{int(v * m)} {n} ' + ' '.join(map(str, p)) + '\n' for v in f), capture_output=True, text=True, check=True).stdout.splitlines()
    left = []; wrong = 0
    for v, l in zip(f, out, strict=True):
        low, high = map(int, l.split()); side = 'low' if high < 66_807_201 else 'not low' if low >= 66_807_202 else None
        if side is None: left.append(round(float(v), 4))
        else: wrong += side != ('low' if gammainc(s, s * int(v * m) / m) < .0668072012 else 'not low')
    return s, n, len(f), left, wrong
jobs = [(a, n) for a in (200, 1000, 3000, 6000, 10_000, 14_000, 17_000, 19_000, 20_000, 22_000, 25_000, 30_000, 40_000, 49_000, 49_800, 50_300, 52_000, 80_000) if first <= a <= last for n in (3, 44)]
bad = windows = 0
with ThreadPoolExecutor(2) as pool:
    for s, n, k, left, wrong in pool.map(one, jobs):
        print(f'shape {s:7.0f}, {n:2} years, {k} windows: open', left or 'none', f'WRONG {wrong}' if wrong else '', flush=True); windows += k; bad += wrong + (len(left) if s <= 49_900 else 0)
print(windows, 'windows; open below 49,900 or on a wrong side:', bad); sys.exit(bad > 0)
