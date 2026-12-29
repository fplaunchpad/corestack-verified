"""The polynomial of entry 152 in exact fractions: how large the fractions get, what the rounding of the rings can do, and the floating point of the code on the same numbers.
scikit-learn is not installed here. `Linear` does what its LinearRegression does with one column of answers: it takes the means off and calls scipy.linalg.lstsq."""
import sys, types, random, math, contextlib, io, time
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg, rule as r
from rule import F, M
import project6
U = project6.checkdams()
one = lambda n, i: [int(k == i) for k in range(n)]
def weights(n, g): return [list(c) for c in zip(*[r.slopes(one(n, i), g) for i in range(n)])]          # slope j = sum of weights[j][i] * ring i
print('rings  pieces  common denominator (digits)  largest weight  most that rounding each ring by 1/2 unit moves a score')
for n in (4, 9, 10, 12, 16, 20, 24, 29, 40, 50, 64):
    for g in ((8,) if n != 29 and n != 64 else (2, 8, 12)):
        w = weights(n, g); d = math.lcm(*[x.denominator for v in w for x in v]); J = len(w); worst = F(0)
        for s in range(3):
            acc = [F(0)] * n
            for j in range(s, J): acc = [a - b for a, b in zip(acc, w[j])]; worst = max(worst, sum(map(abs, acc)))
        print(f'{n:3} degree {g:2} {J:4} {len(str(d)):6} {float(max(abs(x) for v in w for x in v)):.4f} {float(worst / 2):.3f}' + (f'   denominator {d}' if n == 29 and g == 8 else ''))
rng = random.Random(6)
def made(n=29, unit=10**6):
    level = rng.uniform(-.2, .3); drop = rng.uniform(-.02, .02); return [round((level - drop * min(i, rng.randint(5, 28)) + rng.gauss(0, .02)) * unit) for i in range(n)]
rows = [made() for _ in range(3000)]
def project_of(rows, thr, g):
    with contextlib.redirect_stdout(io.StringIO()): yes, no, z = U.classify_checkdams([np.array(v, float) / 1e6 for v in rows], poly_degree=g, threshold=thr)
    return [(z[i]['zoi'], z[i]['impactful'], list(z[i]['cumlative_score_array'].values())) for i in range(len(rows))]
for g, thr in ((8, 10000), (2, 10000), (8, 1)):
    t = time.time(); got = project_of(rows, thr / 1e6, g); a = time.time() - t; t = time.time(); want = [r.profile(v, thr, g, 'third') for v in rows]; b = time.time() - t
    far = 0; 
    for v, x in zip(rows[:300], got): m = r.slopes(v, g); far = max(far, max(abs(c - float(-sum(m[2:j + 3])) / 1e6) for j, c in enumerate(x[2])))
    bad = sum((x[0], x[1]) != (400 if w[0] is M else w[0], bool(w[2])) for x, w in zip(got, want))
    print(f'degree {g}, threshold {thr}: 3000 made-up profiles, different {bad}; largest distance of a score {far:.2e}; impact in {sum(x[1] for x in got)}, no distance in {sum(w[1] == 2 for w in want)}, impact without a distance {sum(w[1] == 2 and w[2] for w in want)}, distance without impact {sum(w[1] == 0 and not w[2] for w in want)}; seconds {a:.1f} and {b:.1f}')
    print('   the three starts and `best` give another distance than `third`:', {k: sum(r.profile(v, thr, g, k)[0] != w[0] for v, w in zip(rows, want)) for k in ('first', 'best')})
# the condition of the matrix
x = np.arange(29.)[:, None]**np.arange(9); s = np.linalg.svd(x - x.mean(0), compute_uv=False); print('singular values of the matrix of degree 8 at 0..28, largest over smallest that is not 0:', f'{s[0] / s[7]:.2e}')
with contextlib.redirect_stdout(io.StringIO()): yes, no, z = U.classify_checkdams_updated([np.array(v, float) / 1e6 for v in rows], poly_degree=8, threshold=.01)
want = [r.profile(v, 10000, 8, 'best') for v in rows]; print('classify_checkdams_updated against `best`, a distance only with impact: different', sum(z.get(i) != (w[0] if w[2] else None) for i, w in enumerate(want)))
# exact ties: a straight line falls by the same amount in each piece, so six pieces give exactly six times that
for g in (2, 8):
    tie = 0
    for k in range(1000):
        d = rng.randint(1, 5000); a = rng.randint(-100000, 300000); v = [a - d * i for i in range(29)]; p = project_of([v], 6 * d / 1e6, g)[0]; w = r.profile(v, 6 * d, g, 'third'); tie += (p[0], p[1]) != (400 if w[0] is M else w[0], bool(w[2]))
    print(f'1000 straight lines with the threshold exactly on the largest score that counts for the impact, degree {g}: different', tie)
tie = 0
for k in range(1000):
    v = [2 * x for x in rows[k]]; m = r.slopes(v, 8); top = max(-sum(m[2:j + 1]) for j in range(2, 9)); 
    if top <= 0: continue
    c = math.lcm(top.denominator, *[1]); p = project_of([v], float(top) / 1e6, 8)[0]; tie += p[0] == 400
print('made-up profiles with the threshold on the best score itself, as near as floating point gets: no distance in', tie)
