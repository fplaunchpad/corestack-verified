"""Two things in 64 bits: how often the hundredth changes when a balance of 32 bits in mm is rounded to thousandths first, and what SPEI 1.7 does otherwise than 1.8.1."""
import numpy as np, math
from statistics import NormalDist
R = np.random.default_rng(1); inv = NormalDist().inv_cdf
def fit(ref):
    x = np.sort(ref); m = len(x); i = np.arange(m); b0 = x.mean(); b1 = (i * x).sum() / (m * (m - 1)); b2 = (i * (i - 1) * x).sum() / (m * (m - 1) * (m - 2)); return b0, 2 * b1 - b0, 6 * b2 - 6 * b1 + b0
def z(s, ref):
    l1, l2, l3 = fit(ref); t = l3 / l2; y = (s - l1) / l2; r = 1 + t * y
    if r <= 0: return math.nan
    e = y if abs(t) < 1e-6 else (math.log(math.pi * t / math.sin(math.pi * t)) + math.log(r)) / t
    return inv(1 / (1 + math.exp(-e)))
n = flip = 0
for _ in range(3000):
    # A month of 21 years: rain of a gamma distribution less a demand, in mm.
    v = np.float32(R.gamma(1.5, R.uniform(5, 80), 21) - R.uniform(60, 160) + R.normal(0, 8, 21)); w = np.floor(v.astype(float) * 1000 + .5)
    for j in range(21):
        a, b = z(float(v[j]), v.astype(float)), z(w[j], w)
        if a == a: n += 1; flip += math.floor(100 * a + .5) != math.floor(100 * b + .5)
print(f'{flip} of {n} hundredths change when mm of 32 bits are rounded to thousandths')
# A series from 2001 with a reference 2004 to 2024. In 1.7 the 12 month sums of the reference are made of the window alone, so June 2004 is not in it.
d = []
for _ in range(2000):
    s = R.gamma(4, 60, 21) - 300
    d += [abs(z(x, s) - z(x, s[1:])) for x in s[1:]]
d = np.array(d); d = d[~np.isnan(d)]; print(f'without June 2004: SPEI-12 moves by {np.median(d):.3f} in the median and up to {d.max():.2f}')
