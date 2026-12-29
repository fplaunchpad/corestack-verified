"""Entry 57: gamma_fit and spi of local/rainfall.py on made-up totals, against rule 7; how near the edges come, and how far the code's floating point is off when the wet years are almost alike."""
import random, warnings, sys
sys.dont_write_bytecode = True
import numpy as np, scipy.special as sp
import project6, rule as r
from rule import M, F, D
w = {'np': np, 'warnings': warnings, 'gammainc': sp.gammainc, 'ndtri': sp.ndtri}; project6.functions('computing/drought/local/rainfall.py', ['gamma_fit', 'spi'], w)
print('N(-1.5)', str(r.normal(F(-3, 2)))[:22], ' N at the cut: SPI from', float(sp.ndtri(1e-6)))
print('largest distance of our own N, gamma share and ln gamma from scipy:', max(abs(float(r.normal(F(k, 100))) - sp.ndtr(k / 100)) for k in range(-480, 481, 7)), max(abs(float(r.gamma_part(D(str(a)), D(str(a * y)))) - sp.gammainc(a, a * y)) for a in (.3, 1, 2.5, 30, 400, 5000) for y in (.01, .5, .9, 1, 1.1, 2)), max(abs(float(r.log_gamma(D(str(a)))) - sp.gammaln(a)) / max(1, abs(sp.gammaln(a))) for a in (.3, 1, 2.5, 30, 400, 5000)))
rng = random.Random(57); day = 86400000
def ask(now, past, **k):
    im = [(0, [now])] + [(i, [p]) for i, p in enumerate(past, 1)]; return r.rain_score(im, [1], (0, 1), [(i, i + 1) for i in range(1, len(past) + 1)], **k)
bad = 0; near = 1.0; why = {}; small = []; N = 3000
for k in range(N):
    n = rng.choice([3, 5, 20, 43]); shape = rng.choice([.5, 1, 3, 10, 100]); m = rng.choice([500, 60000, 9000000 / 30]); past = [min(10**7, round(rng.gammavariate(shape, m / shape))) if rng.random() < .93 else 0 for _ in range(n)]; now = min(10**7, round(rng.gammavariate(shape, m / shape) * rng.choice([1, 1, .3, 3]))) if rng.random() < .95 else 0
    t = np.array(past, float)[:, None] / 1000; got = w['spi'](np.array([now / 1000]), *w['gamma_fit'](t))[0]; k_, reason, _ = ask(now, past); why[reason] = why.get(reason, 0) + 1
    if reason == 0:
        h, a = r.chance(now, past); h = min(max(h, r.dec(r.CUT)), 1 - r.dec(r.CUT)); near = min(near, float(min(abs(r.normal(r.edge(j, (100, 1))) - h) for j in (k_, k_ + 1)))); bad += round(float(got) * 100) != k_
    else: bad += not np.isnan(got)
print(f'{N} made-up windows: answers with reason {why}, hundredths that differ from the code {bad}; the nearest that H came to an edge {near:.1e}')
print('least distance of two edges for hundredths, within the cut:', float(min(r.normal(r.edge(k + 1, (100, 1))) - r.normal(r.edge(k, (100, 1))) for k in range(-475, 476))))
for gap in (1, 10, 100, 1000):
    past = [1000000 + gap * k for k in (0, 1, 2)]; x = 1000000 + gap * 3
    t = np.array(past, float)[:, None] / 1000; al, be, z = w['gamma_fit'](t); got = w['spi'](np.array([x / 1000]), al, be, z)[0]; print(f'wet years that differ by {gap} micrometres in a metre: shape {float(r.shape(past)[0]):.4g}, code {al[0]:.4g}; SPI {float(ask(x, past)[0]) / 100 if gap >= 1000 else "not worked out"}, code {got:.4f}')
