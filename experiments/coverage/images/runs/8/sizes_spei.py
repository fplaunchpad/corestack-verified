"""Entry 165 on made-up balances of 22 years: how often no curve reaches the value, how near an edge the values come, and what another first year does. Nothing here is a place."""
import pathlib, random, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from fractions import Fraction as F
import rule as r
rng = random.Random(165)
def pixel(years, dry):
    """Monthly rain less demand, in thousandths of a mm: four wet months with uneven rain, and the others nearly dry."""
    v = []
    for i in range(12 * years + 6):
        wet = i % 12 in (5, 6, 7, 8); rain = rng.gammavariate(3, 80000) if wet else (rng.gammavariate(.6, 15000) if rng.random() > dry else 0)
        v.append(round(rain - rng.gauss(130000 if wet else 100000, 8000)))
    return v
total = cut_in = cut_out = 0; low = high = 0; beyond3 = 0; change = []; tiny = 1.0
for dry in (.2, .5, .8):
    for _ in range(40):
        v = pixel(21, dry); a = r.spei(v, 2004, (2004, 2024)); b = r.spei(v[72:], 2010, (2004, 2024))
        for k, (p, step) in enumerate(((1, 1), (3, 3), (12, 12))):
            for n, (z, why, cut, m) in enumerate(a[k]):
                assert why == 0; total += 1; last = k == 2 and n == 20; cut_out += cut and last; cut_in += cut and not last; low += cut and z < 0; high += cut and z > 0; beyond3 += abs(z) > 300
        for x, y in zip(a[1][24:], b[1]):
            if not x[2] and not y[2]: change.append(abs(x[0] - y[0]))
print(f'{total} answers of 120 pixels from 2004 to 2024, far 800: cut {cut_in + cut_out} (dry end {low}, wet end {high}); {cut_out} of the 120 last years of 12 months, which are not in the reference; past 3 or -3: {beyond3}')
change.sort(); print(f'3 months, first year 2010 in place of 2004: {len(change)} values, median change {change[len(change) // 2]}, largest {change[-1]} hundredths')
rng = random.Random(1); other = n = 0
for _ in range(120):
    v = pixel(21, .5); a = r.spei(v, 2004, (2004, 2024))[1][24:]; b = r.spei(v[72:], 2010, (2004, 2024))[1]
    for x, y in zip(a, b): n += 1; other += (x[0] < -100) != (y[0] < -100)
print(f'  the limit of -1: {other} of {n} values of 3 months change their side')
print('closest that ln(F / (1 - F)) came to an edge:', f'{float(r.closest[0]):.1e}')
gap = min(r.normal_odds(F(2 * k + 1, 200)) - r.normal_odds(F(2 * k - 1, 200)) for k in range(-800, 801)); print('least distance of two edges in hundredths, in ln(F / (1 - F)):', f'{float(gap):.4f}', ' at 8.005:', f'{float(r.normal_odds(F(1601, 200))):.2f}')
