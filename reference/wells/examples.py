"""Every worked example of rule_1.md, section 4. Prints which agree."""
from datetime import date
from wells import *

good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name
          + ('' if ok else f': program {got}, rule {expected}'))


f = 34_722_222
J1 = date(2019, 7, 1)


def one(period, daily={}, monthly={}, zone=None, low=1, gap=0, weight=0):
    zone = zone or {'centre': [0], 'touched': [[0, 1_000_000]]}
    return et(*period, daily, monthly, zone, zone, True, True, low, gap, weight, 0)


check_that('R', [R(1, 2), R(-1, 2), R(-5, 2)], [1, 0, -2])
flat = {h: [1000] for h in range(24)}
check_that('1 rain', day_rain(flat, 0, 0, 24, 0), 24_000)
check_that('1 no rain', day_rain({h: [0] for h in range(24)}, 0, 0, 24, 0), 0)
lost = {h: v for h, v in flat.items() if h != 5}
check_that('2 a lost hour', [day_rain(lost, 0, 0, n, 0) for n in (24, 20, 23)],
           [M, 24_000, 24_000])
gone = dict(flat); gone[5] = [M]
check_that('2 the hour is there, its value missing', day_rain(gone, 0, 0, 24, 0), M)
two = {h: [1000 if h < 24 else 5000] for h in range(48)}
check_that('3 begin 0', [day_rain(two, d, 0, 24, 0) for d in (0, 1)], [24_000, 120_000])
check_that('3 begin 3', [day_rain(two, d, 0, 24, 3) for d in (0, 1)], [36_000, M])

grid, area, days = [0, 20, 10, 10, 3, 2], [0, 0, 30, 20], ['a', 'b']
wet, dry, holed = [5] * 6, [0] * 6, [0, 7, M, 0, 0, 0]
check_that('4 dry', archive(days, [wet, dry], False, grid, days, area, 0), 'dry')
check_that('4 marked', archive(days, [wet, dry], True, grid, days, area, 0), 'usable')
check_that('4 days', archive(days[:1], [wet], True, grid, days, area, 0), 'days')
check_that('4 rain and a gap', archive(days, [wet, holed], False, grid, days, area, 0), 'usable')
check_that('4 strict', archive(days, [wet, holed], False, grid, days, area, 1), 'gap')
check_that('4 further west', archive(days, [wet, holed], False, grid, days,
                                     [-1, 0, 30, 20], 0), 'area')

ids, rain = [1, 1, 1, 2, 0, 3], [10_000, M, 20_001, 0, 99, M]
check_that('5 mean', [watershed_mean(w, ids, rain, False) for w in (1, 2, 3, 4)],
           [15_001, 0, M, M])
check_that('5 gaps 1', [watershed_mean(w, ids, rain, True) for w in (1, 2, 3, 4)],
           [10_000, 0, 0, M])

fortnight = (J1, date(2019, 7, 15))
days14 = [date(2019, 7, d) for d in range(1, 15)]
check_that('6 July', one(fortnight, monthly={(2019, 7): [f]}), 42_000)
check_that("6 over a month's end", one((date(2019, 7, 29), date(2019, 8, 12)),
           monthly={(2019, 7): [f], (2019, 8): [2 * f]}), 75_000)
check_that('7 monthly', one(fortnight, monthly={(2019, 7): [-5]}), 0)
check_that('7 low 0', one(fortnight, monthly={(2019, 7): [-5]}, low=0), M)
check_that('7 daily', one(fortnight, daily={d: [-5] for d in days14}), M)
some = {d: [M if i < 4 else f] for i, d in enumerate(days14)}
check_that('8 gap 0', one(fortnight, daily=some), 30_000)
check_that('8 gap 1', one(fortnight, daily=some, gap=1), M)
ten = {d: [f] for d in days14[:10]}
check_that('9 July 2f', one(fortnight, daily=ten, monthly={(2019, 7): [2 * f]}), 54_000)
check_that('9 no July', one(fortnight, daily=ten), M)
july = {(2019, 7): [f, 2 * f, M]}


def zone(centre, touched, weight=0):
    return one(fortnight, monthly=july, zone={'centre': centre, 'touched': touched},
               weight=weight)


two_cells = [[0, 900_000], [1, 100_000]]
check_that('10 centre', zone([0], two_cells), 42_000)
check_that('10 no centre', zone([], two_cells), 63_000)
check_that('10 weight 1', zone([], two_cells, 1), 46_200)
check_that('10 centre without data', zone([2], [[0, 500_000], [2, 500_000]]), 42_000)
check_that('10 nothing', zone([2], [[2, 1_000_000]]), M)

check_that('11 change', balance(937_060, 112_350, 732_776), 91_934)
check_that('11 without Q', balance(937_060, M, 732_776), M)
y = 20_000_000
check_that('11 depths', [well_depth(91_934, y, 10_000, 5000), well_depth(-91_934, y, 10_000, 5000),
           well_depth(91_934, y, 4999, 5000), well_depth(91_934, y, 5000, 5000),
           well_depth(91_934, 0, 10_000, 5000), well_depth(0, y, 10_000, 5000)],
           [4_596_700, -4_596_700, M, 4_596_700, M, 0])
depths = [4_596_700, -2_326_450, -5_352_750, 7_507_500, 10_318_200, -10_526_750, M]
check_that('12 net', net_change(depths, 5), [14_743_200, -380_250, M])
check_that('13 rounding', [well_depth(1, 666_666_667, 10_000, 0),
           well_depth(1, 400_000_000, 10_000, 0), well_depth(-1, 400_000_000, 10_000, 0)],
           [1, 3, -2])
check_that('section 5, 1', [well_depth(-1000, 1, 10_000, 0), well_depth(10_000, 1000, 10_000, 0),
           well_depth(10_001, 1000, 10_000, 0)], [M, 10_000_000_000, M])
try:
    refused = balance(100_000_001, M, 0)
except Refused:
    refused = 'refused'
check_that('section 5, 2', refused, 'refused')
print(f'{good} agree, {bad} differ')
raise SystemExit(bad > 0)
