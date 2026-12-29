"""Entry 165: the rule against numbers that R itself worked out. The package SPEI keeps in its tests the answers of its function for its own data sets.
usage: check_spei.py FOLDER, the unpacked source of the package (1.8.1 or 1.9.0). R is not needed and was not run."""
import math, pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from fractions import Fraction as F
import rule as r
from r_files import vectors
P = pathlib.Path(sys.argv[1]); out = P / 'tests/testthat/data'
def series(s, k): return [sum(s[i - k + 1:i + 1]) if i + 1 >= k else None for i in range(len(s))]
def z_of(o):
    """The index as a double from ln(F / (1 - F)), by halving."""
    lo, hi = -9.0, 9.0
    for _ in range(60):
        m = (lo + hi) / 2; lo, hi = (m, hi) if float(r.normal_odds(F(m).limit_denominator(10**9))) <= o else (lo, m)
    return lo
def compare(name, columns, answers, k, ref):
    n = wrong = 0; worst = 0.0; gone = 0; ends = 0
    for s, want in zip(columns, answers):
        t = series(s, k); refs = [[t[i] for i in range(c, len(t), 12) if ref[0] <= i // 12 <= ref[1] and t[i] is not None] for c in range(12)]
        for i, x in enumerate(t):
            if x is None: gone += math.isnan(want[i]); continue
            n += 1; k_, why, cut = r.index(x, refs[i % 12]); assert why == 0
            if math.isinf(want[i]): ends += 1; wrong += not (cut and (k_ > 0) == (want[i] > 0)); continue
            wrong += k_ != math.floor(want[i] * 100 + .5)
            if n % 10 == 0: worst = max(worst, abs(z_of(float(r.odds(x, refs[i % 12]))) - want[i]))
    print(f'{name}, {k} months: {n} values, hundredths that differ {wrong}, infinite in R {ends}, largest distance of every tenth {worst:.1e}, months before the first full window without a value in R too {gone}')
b = [[round(v * 1000) for v in c] for c in vectors(P / 'data/balance.rda')]
for k in (1, 12):
    a, = vectors(out / f'spei_{k}_matrix.rds'); n = len(b[0]); compare('balance, 11 places, 108 years', b, [a[i * n:(i + 1) * n] for i in range(11)], k, (0, 107))
w = vectors(P / 'data/wichita.rda'); pet, = vectors(out / 'thornthwaite_out.rds')
for col in w:                                            # the column of the rain is the one that gives the kept answer
    s = [round((p - q) * 10**6) for p, q in zip(col, pet) if not math.isnan(p)]
    if len(s) != 382: continue
    a, = vectors(out / 'spei_1_vector.rds'); refs = [[s[i] for i in range(c, 382, 12)] for c in range(12)]
    if all(abs(r.index(s[i], refs[i % 12])[0] - a[i] * 100) <= .6 for i in range(12)):
        compare('wichita', [s], [a], 1, (0, 99))
        for f, ref in (('spei_refst_refend', (9, 24)), ('spei_refst', (9, 99))): compare(f'wichita, reference years {ref}', [s], vectors(out / f'{f}.rds'), 12, ref)
print('closest that ln(F / (1 - F)) came to an edge:', f'{float(r.closest[0]):.1e}')
