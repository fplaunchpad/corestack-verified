"""Made-up profiles and cells for the last section of rule_6.md. Counts profiles."""
import random, sys
sys.dont_write_bytecode = True
import rule as r
from rule import M
rng = random.Random(152)
for sd in (2000, 5000, 10000, 20000):
    w = [r.profile([200000 + round(rng.gauss(0, sd)) for _ in range(29)], 10000) for _ in range(2000)]
    print(f'2000 flat profiles with noise of {sd / 1e6}: impact in {sum(x[2] for x in w)}, a distance in {sum(x[0] is not M for x in w)}, middle distance {sorted(x[0] for x in w if x[0] is not M)[sum(x[0] is not M for x in w) // 2] if any(x[0] is not M for x in w) else M}')
for end in (400, 700, 1000):
    y = [300000 - 100000 * min(1, 50 * i / (end - 100)) for i in range(29)]; y = [round(v) for v in y]; print(f'an NDMI that falls evenly from 0.3 at 100 m to 0.2 at {end} m and is flat after:', {k: r.profile(y, 10000, starts=k)[:3] for k in ('third', 'first')}, 'degree 2', r.profile(y, 10000, degree=2)[:3])
def flat(v): return {k: a[0] if a[0] is not M else f'M{a[1]}' for k, a in v.items()}
print('9 cells, 5 without loss in either map:', flat(r.agreement([(0, 0)] * 5 + [(100, 900), (200, 5), (300, 1000), (400, 0)], 10**5, 2, area=(1, 1))))
print('the prediction is twice the loss:', flat(r.agreement([(100 * k, 200 * k) for k in range(1, 10)], 10**5, 2, area=(1, 1))))
print('and three times the loss, 300 to 1,500 ha of 100,000:', flat(r.agreement([(k, 3 * k) for k in (100, 200, 300, 400, 500)], 10**5, 2, area=(1, 1))))
