"""Every worked example of rule_2.md, section 6. Prints which agree."""
from water_use import *

good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name
          + ('' if ok else f': program {got}, rule {expected}'))


USUAL = dict(ndvi=600_000, sun=230_000, warm=297_500, cold=289_500, damp=1_200_000,
             press=92_000)


def g(kind=12, land=0, **changed):
    return gpp_month(**{**USUAL, **changed}, par=parameters(kind, land))[0]


def year(**changed):
    y = {k: [v] * 14 for k, v in USUAL.items()}
    return {**y, 'aet': [2500] * 12, 'pet': [5000] * 12, 'kind': 12, **changed}


def digits(x, n):
    return f'{Decimal(x.numerator) / Decimal(x.denominator):.{n}f}'


check_that('R', R(1, 2), 1)
check_that('1 place', [place(m) for m in (7, 12, 1, 6)], [1, 6, 7, 12])
check_that('2 fill', fill([5, M, 8, M, M, M, 4]), [5, 7, 8, 8, M, 4, 4])
check_that('2 two missing', fill([M, M]), [M, M])
check_that('2 at the start', fill([M, 3]), [3, 3])
check_that('3 mean', [annual_mean([1, 2, M], 1), annual_mean([1, 2, M], 3),
                      annual_mean([M] * 12, 1)], [2, M, M])
half = [3000] * 6 + [M] * 6
check_that('4 total', [annual_total([3000] * 12, 2022, 1), annual_total([3000] * 12, 2023, 1),
           annual_total(half, 2023, 1), annual_total(half, 2023, 12),
           annual_total([M] * 12, 2023, 1)], [1_095_000, 1_098_000, 1_095_000, M, M])
check_that('4 wrong season', annual_total([4000] * 6 + [M] * 3 + [1000] * 3, 2022, 1), 1_095_000)
check_that('4 nothing missing', annual_total([4000] * 6 + [1000] * 6, 2022, 1), 917_000)
check_that('5 es', digits(saturation(297_500), 4), '3046.6194')
check_that('5 ea', digits(humidity(1_200_000, 92_000), 4), '1762.0695')
usual = gpp_month(**USUAL, par=parameters(12, 0))
check_that('5 G', digits(usual[1], 3), '4442591.239')
check_that('5 g', usual[0], 4_442_591)
for v, expected in ((135_000, 0), (135_484, 1), (135_485, 11), (941_935, 7_712_827),
                    (941_936, 7_712_832), (1_000_000, 7_712_832), (M, M)):
    check_that(f'6 NDVI {v}', g(ndvi=v), expected)
cool = dict(warm=272_150, damp=300_000)
check_that('7 -8 degrees', g(cold=265_150, **cool), 0)
check_that('7 a little above', g(cold=265_160, **cool), 2686)
check_that('7 12.02 degrees', g(cold=285_170), 4_442_591)
check_that('7 sun below 0', g(sun=-5000), 0)
check_that('8 too dry', g(warm=312_150, cold=298_150, damp=300_000), 0)
check_that('8 humid', g(damp=1_900_000), 5_377_459)
check_that('8 es at 0 degrees', saturation(273_150), Fraction('611.2'))
check_that('8 0 degrees', g(warm=273_150, cold=270_150, damp=200_000), 1_343_022)
check_that('9 class', [g(k) for k in (17, 255, 10)], [3_825_219] * 3)
check_that('9 land 1', [g(k, 1) for k in (17, 255, 10)], [M, M, 3_825_219])
check_that('9 no class', g(M), M)
m = mai([2500, 2, 6000, 5, 0], [5000, 3, 5000, 0, 5], 0)
check_that('10 MAI', m, [500_000, 666_667, 1_200_000, M, 0])
check_that('10 RWDI', rwdi(m)[:3], [500_000, 333_333, 0])
check_that('11 WUE', wue([5_000_000, 5_000_000, 0], [2500, 0, 2500], 0), [2_000_000, M, 0])


def of(*four):
    return list(four) + [M] * 8


A = of(800_000, 700_000, 600_000, 700_000)
B, C_ = of(500_000, *A[1:4]), of(500_001, *A[1:4])
E, F = of(M, M, M, M), of(M, 300_000, M, 400_001)


def dr(years, **changed):
    a = dict(ARGS, **changed)
    return drought(years, *(a[k] for k in ('season', 'limit', 'dry', 'need', 'blank')))


check_that('12 A, B, C', dr([A, B, C_]), (3000, 625_000))
check_that('12 A, C', dr([A, C_]), (M, M))
check_that('12 E', dr([E]), (M, M))
check_that('12 A, B, E', dr([A, B, E]), (3000, 625_000))
check_that('12 A, B, E, blank 0', dr([A, B, E], blank=0), (2000, 625_000))
check_that('12 B, F', dr([B, F]), (1000, 487_501))
check_that('12 B, F, dry 2', dr([B, F], dry=2), (2000, 350_001))
check_that('12 A, B, F, need 3, blank 0', dr([A, B, F], need=3, blank=0), (2000, 625_000))

y = year(aet=[1500, M, M] + [2500] * 9)
for again, first4, mean in ((1, [300_000, 300_000, 500_000, 500_000], 466_667),
                            (0, [300_000, M, M, 500_000], 480_000)):
    got = whole_rule(2022, [y], again=again)['years'][0]
    check_that(f'13 again {again}', (got['months']['mai'][:4], got['means']['mai']),
               (first4, mean))
y = year(ndvi=[300_000, M, M, M, M, 700_000] + [600_000] * 8)
low, high = 1_573_418, 5_398_982
check_that('14 again 1', whole_rule(2022, [y])['years'][0]['months']['gpp'][:5],
           [low, low, high, high, high])
check_that('14 again 0', whole_rule(2022, [y], again=0)['years'][0]['months']['gpp'][:5],
           [low, M, M, high, high])
# section 7: two years with other values for the months that they share
a, b = year(), year(ndvi=[300_000] * 14)
both, alone = whole_rule(2022, [a, b])['years'], [whole_rule(2022 + i, [v])['years'][0]
                                                 for i, v in enumerate((a, b))]
check_that('section 7, 1: each year uses its own list', both, alone)
given = [[1000 * k for k in range(14)]]
check_that('section 7, 2: later steps from a given g',
           [whole_rule(2022, [a], given)['years'][0][k][n] for k, n in
            (('months', 'gpp'), ('months', 'wue'), ('means', 'gpp'))],
           [[1000 * k for k in range(1, 13)], [400 * k for k in range(1, 13)], 6500])
print(f'{good} agree, {bad} differ')
raise SystemExit(bad > 0)
