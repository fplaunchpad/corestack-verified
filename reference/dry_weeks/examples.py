"""Every worked example of rule_1.md and rule_2.md, numbers that stand in their text, and
limits and refusals that the examples leave out. Prints what differs, and a count."""
import sys
from fractions import Fraction as F

import rule_1 as one
import rule_2 as two

tally = {'example': [0, 0], 'text': [0, 0], 'own': [0, 0]}


def check(kind, name, got, expected):
    """`example`: a worked example. `text`: another sentence of the words. `own`: worked out
    by hand for this file, from the words."""
    ok = got == expected
    tally[kind][not ok] += 1
    if not ok:
        print(f'DIFFERS  {kind}  {name}: program {got}, expected {expected}')


def why(function, *args, **named):
    try:
        function(*args, **named)
    except (one.Refused) as e:
        return str(e)
    return 'accepted'


def box(west, south, east, north, unit=1):
    corners = (west, south), (east, south), (east, north), (west, north)
    return [tuple(F(v) * unit for v in corner) for corner in corners]


def whole_box(*limits, unit):
    return [(int(x), int(y)) for x, y in box(*limits, unit=unit)]


# ================================================================ rule 1

check('text', '1 nearest', [one.nearest(F(5, 2)), one.nearest(F(-5, 2))], [3, -2])
check('text', '1 weeks', [one.standard_week(d) for d in (0, 6, 7, 111, 112, 116)],
      [19, 19, 20, 34, 35, 35])
check('text', '1 day of the year', [one.day_of_year(0, y) for y in (1981, 1984, 1900, 2000)],
      [127, 128, 127, 128])
check('text', '1 dates', [one.date_of(127, 1981), one.date_of(128, 1984), one.date_of(243, 1981)],
      [(5, 7), (5, 7), (8, 31)])
check('text', '1 centre', one.centre(740, 5140), (77 + F(1, 40), 13 - F(1, 40)))

# ---- section 2
PLACE = 740, 5140, 3, 4


def grid_box(c1, r1, c2, r2):
    """Columns and rows counted from the north-west corner of the part."""
    return [[box(77 + F(c1) / 20, 13 - F(r2) / 20, 77 + F(c2) / 20, 13 - F(r1) / 20)]]


land = [1] * 11 + [0]
got = one.regions(*PLACE, land, [(grid_box(0, 0, 1, 1), 4), (grid_box(3, 2, 4, 3), 1),
                                 (grid_box(1, 0, 4, 1), 0)], [grid_box(0, 0, 3, 3)])
# "The last" is read as the last cell of the part. No cell has an equal distance to both: the
# squares for the third cell of row 0 are 4 and 5, so its region 4 does not come from a tie.
check('example', '2.1 regions', got['region'], [4, 4, 4, 1, 4, 4, 1, 1, 4, 1, 1, 0])
check('example', '2.1 India', got['india'], [1, 1, 1, 0] * 3)
got = one.regions(*PLACE, [1] * 12, [(grid_box(0, 0, 4, 3), 4), (grid_box(0, 0, 2, 3), 1)], [])
check('example', '2.2', got['region'], [1, 1, 4, 4] * 3)
check('text', '2 no mainland', got['india'], [0] * 12)
half = grid_box('0.5', '0.5', '2.5', '2.5')
check('example', '2.3', one.regions(*PLACE, [1] * 12, [(grid_box(0, 0, 4, 3), 4)], [half])['india'],
      [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0])
check('example', '2.4', why(one.regions, *PLACE, [1] * 12, [(half, 0)], []), 'No region')
got = one.regions(*PLACE, [1] * 12, [(grid_box(3, 0, 4, 1), 2), (grid_box(0, 0, 1, 1), 3)], [])
check('own', '2 west before the list', got['region'][4:6], [3, 3])
got = one.regions(740, 5140, 1, 3, [1] * 3, [(grid_box(2, 0, 3, 1), 2), (grid_box(0, 0, 1, 1), 3)], [])
check('own', '2 the western one', got['region'], [3, 3, 2])
got = one.regions(740, 5140, 3, 1, [1] * 3, [(grid_box(0, 2, 1, 3), 2), (grid_box(0, 0, 1, 1), 3)], [])
check('own', '2 the northern one', got['region'], [3, 3, 2])
got = one.regions(*PLACE, [1] * 12, [(grid_box(3, 0, 4, 1), 2), (grid_box(2, 2, 3, 3), 3)], [])
check('own', '2 squares, not steps', got['region'][0], 3)
check('own', '2 no land, not in India', one.regions(740, 5140, 1, 1, [0], [(half, 0), (grid_box(0, 0, 1, 1), 3)],
                                                   [grid_box(0, 0, 1, 1)]), {'region': [0], 'india': [0]})
ring = box(77, F(1296, 100), F(7704, 100), 13)
check('own', '2 two rings alike hold nothing', why(one.regions, *PLACE, [1] * 12,
                                                    [([[ring, ring]], 1)], []), 'No region')
check('own', '2 two parts alike hold it', one.regions(*PLACE, [1] * 12, [([[ring], [ring]], 1)],
                                                      [])['region'], [1] * 12)
for reason, args in (
        ('Place', (-1, 0, 1, 1, [1], [], [])), ('Place', (3999, 0, 2, 1, [1, 1], [], [])),
        ('Place', (0, 7199, 1, 2, [1, 1], [], [])), ('Place', (0, 0, 1001, 1, [1] * 1001, [], [])),
        ('No region', (3999, 7199, 1, 1, [1], [], [])),
        ('Land', (*PLACE, [1] * 11, [], [])), ('Land', (*PLACE, [2] * 12, [], [])),
        ('Code', (*PLACE, [1] * 12, [([], 8)], [])),
        ('Corner', (*PLACE, [1] * 12, [([[[(181, 0)]]], 0)], [])),
        ('Corner', (*PLACE, [1] * 12, [(half, 1)], [[[[(0, F(-9001, 100))]]]])),
        ('No region', (*PLACE, [1] * 12, [([[[(180, 90), (-180, -90)]]], 1)], []))):
    check('own', f'2 refused {reason}', why(one.regions, *args), reason)


# ---- section 3
def stations(*wet, share=6, value=15_000):
    """The days of the set `wet` have `share` stations with `value`."""
    return [[value] * share + [0] * (12 - share) if d in wet else [0] * 12 for d in range(117)]


def rain(amounts):
    return [[amounts.get(d, 0)] for d in range(117)]


ALWAYS = stations(*range(14, 117))
FROM = lambda day, v=500: rain({d: v for d in range(day, 117)})  # noqa: E731


def single(days, kerala=ALWAYS, row=740, region=4, india=1, season=None, **named):
    """The answer (K, e, day, week, mark) for one cell. `days` has one list for each year."""
    Y = len(days)
    kerala = kerala if isinstance(kerala[0][0], list) else [kerala] * Y
    got = one.onset(row, 5140, 1, 1, [region], [india], Y, season or 1980 + Y, days, kerala,
                    **named)
    return (got['K'], *got['cells'][0])


dry = rain({})
check('example', '3.1', single([dry])[0], 15)
check('example', '3.1 refused', why(single, [dry], stations(13, 14)), 'Kerala')
check('example', '3.2 way north', one.way_north(740, 2), F(595, 100))
check('example', '3.2', single([FROM(30)]), (15, 21, 31, 23, 1))
check('example', '3.3', single([rain({20: 500, 21: 500})]), (15, 21, 21, 22, 1))
check('example', '3.4 499', single([FROM(0, 499)])[2:], (21, 22, 3))
check('example', '3.4 500', single([FROM(0)])[2:], (21, 22, 1))
check('example', '3.5 way north', one.way_north(320, 3), F(959, 30))
for amount in (0, 500):
    check('example', '3.5', single([FROM(0, amount)], row=320, region=7), (15, 47, 47, 25, 2))
three = [FROM(40), FROM(45), FROM(20)]
# Rain "from day 40 on" gives its first pair on day 41, and so the lag 26.
check('example', '3.6', single(three), (15, 39, 39, 24, 1))
check('example', '3.7', single([FROM(0)], stations(113, 114)), (114, 120, 116, 35, 3))
check('example', '3.7 no rain', single([dry], stations(113, 114)), (114, 120, 116, 35, 3))
check('example', '3.7 region 7', single([dry], stations(113, 114), region=7),
      (114, 118, 116, 35, 2))
got = one.onset(740, 5140, 1, 3, [4] * 3, [1, 1, 0], 1, 1981, [[[1000, -1, 9000]] * 117], [ALWAYS])
check('example', '3.8', got['cells'][0], (21, 21, 22, 1))
got = one.onset(740, 5140, 1, 3, [4] * 3, [1, 1, 0], 1, 1981, [[[999, -1, 9000]] * 117], [ALWAYS])
check('own', '3 missing rain counts in m', got['cells'][0][3], 3)
check('text', '3 row', one.way_north(700, 3), F(1599 - 1400, 30))
check('own', '3 south of 10 degrees', one.way_north(800, 2), 0)
check('own', '3 five stations', why(single, [dry], stations(*range(14, 117), share=5)), 'Kerala')
check('own', '3 14,999', why(single, [dry], stations(*range(14, 117), value=14_999)), 'Kerala')
check('own', '3 days 15 and 16', single([dry], stations(15, 16))[0], 16)
check('own', '3 days 115 and 116', single([dry], stations(115, 116))[0], 116)
check('own', '3 years after', single(three, season=1982)[1:3], (36, 46))
check('own', '3 a later year without a Kerala day',
      why(single, [dry] * 2, [ALWAYS, stations()], season=1981), 'Kerala')
check('own', '3 outside India alone', single([FROM(0, 9000)], india=0)[4], 3)
check('own', '3 pair on day 116', single([rain({115: 500, 116: 500})])[2:], (116, 35, 1))
check('own', '3 e on day 116', single([FROM(0)], stations(109, 110)), (110, 116, 116, 35, 1))
line = [[[5250] + [0] * 11] * 117]
got = one.onset(740, 5140, 1, 12, [4] * 12, [1] * 12, 1, 1981, line, [ALWAYS])
check('own', '3 ten to each side', [c[3] for c in got['cells']], [3] * 12)
got = one.onset(740, 5140, 1, 12, [4] * 12, [1] * 12, 1, 1981,
                [[[6000] + [0] * 11] * 117], [ALWAYS])
check('own', '3 ten to each side, wetter', [c[3] for c in got['cells']], [1] * 11 + [3])
got = one.onset(740, 5140, 12, 1, [4] * 12, [1] * 12, 1, 1981,
                [[[6000] + [0] * 11] * 117], [ALWAYS])
check('own', '3 ten to the north', [c[3] for c in got['cells']], [1] * 11 + [3])
check('own', '3 margin', single(three, table=[(500, 2, 60)] * 7)[1], 21)
check('own', '3 four past years', single([FROM(40), FROM(60), FROM(45), FROM(80), FROM(20)])[1],
      49)
base = dict(row=740, col=5140, down=1, across=1, region=[4], india=[1], Y=1, season=1981,
            rain=[dry], stations=[ALWAYS], table=one.SETTINGS)
for reason, change in (
        ('Years', dict(Y=0)), ('Years', dict(Y=121)), ('Years', dict(season=1982)),
        ('Years', dict(season=1980)), ('Place', dict(row=4000)), ('Cells', dict(region=[8])),
        ('Cells', dict(region=[0])), ('Cells', dict(india=[])), ('Table', dict(table=[(1, 1, 1)] * 6)),
        ('Table', dict(table=[(0, 1, 1)] * 7)), ('Table', dict(table=[(1, 41, 1)] * 7)),
        ('Table', dict(table=[(1, 1, 61)] * 7)), ('Days', dict(rain=[dry[:116]])),
        ('Days', dict(stations=[[[0] * 11] * 117])), ('Values', dict(rain=[rain({0: -2})])),
        ('Values', dict(rain=[rain({0: 2_000_001})])),
        ('Values', dict(stations=[stations(14, value=2_000_001)])),
        ('Kerala', dict(stations=[stations()])), ('accepted', {}),
        ('accepted', dict(table=[(1_000_000, 40, 60)] * 7))):
    check('own', f'3 refused {reason}', why(one.onset, **{**base, **change}), reason)


# ---- sections 4 and 5
def first_day(v):
    return [v] + [0] * 27


def dev(rain, *normals, **named):
    got = one.deviation(len(normals), [(1, first_day(rain), [first_day(v) for v in normals])],
                        **named)
    return got['given'], one.class_of_deviation(got['q']), one.class_of_deviation(got['q'], 'older')


for amount, expected in ((81, (-1900, 0, 0)), (80, (-2000, 1, 1)), (41, (-5900, 1, 1)),
                         (40, (-6000, 2, 2)), (0, (-10_000, 2, 2)), (250, (15_000, 0, 0))):
    for mean in ('totals', 'ratios'):
        check('example', f'4.1 rain {amount}', dev(amount, 100, mean=mean), expected)
check('example', '4.2', dev(405, 1000), (-5950, 1, 2))
check('example', '4.3', dev(799_999, 1_999_997)[:2], (-6000, 1))
check('example', '4.4', dev(1, 1, 0, 1)[0], 5000)
pair = [(1, first_day(100), [first_day(100)]), (1, first_day(0), [first_day(300)])]
gap = [pair[0], (1, first_day(-1), [first_day(300)])]
for n, cells, mean, gaps, expected in (
        (5, pair, 'totals', 'skip', (-7500, 2)), (5, pair, 'ratios', 'skip', (-5000, 1)),
        (6, gap, 'totals', 'skip', (-5000, 1)), (6, gap, 'totals', 'strict', (-1_000_000, -1)),
        (6, gap, 'ratios', 'skip', (0, 0))):
    got = one.deviation(1, cells, mean, gaps)
    check('example', f'4.{n} {mean} {gaps}', (got['given'], one.class_of_deviation(got['q'])),
          expected)
check('example', '4.7', dev(5, 0), (-1_000_000, -1, -1))
check('own', '4 ratios, strict', one.deviation(1, gap, 'ratios', 'strict')['given'], -1_000_000)
heavy = [(3, *pair[0][1:]), pair[1]]
check('own', '4 weights, totals', one.deviation(1, heavy)['q'], F(-50))
check('own', '4 weights, ratios', one.deviation(1, heavy, 'ratios')['q'], F(-25))
hole = [(1, [1] * 28, [[1] * 28, [1] * 27 + [-1]])]
check('own', '4 one missing day of one past year', one.deviation(2, hole)['given'], -1_000_000)
check('text', '5 -19.5', one.class_of_deviation(F(-39, 2)), 1)
check('text', '5 limits', [[one.class_of_deviation(q, name) for q in (-19, -59, F(-119, 2), -60, 150)]
                           for name in ('manual', 'older')], [[0, 1, 1, 2, 0], [0, 1, 2, 2, 0]])
ok = [(1, [0] * 28, [[0] * 28])]
for reason, P, cells in (
        ('Years', 0, ok), ('Years', 121, ok), ('Cells', 1, []), ('Cells', 1, [(0, *ok[0][1:])]),
        ('Cells', 1, [(1_000_001, *ok[0][1:])]), ('Days', 2, ok), ('Days', 1, [(1, [0] * 27, [[0] * 28])]),
        ('Values', 1, [(1, [-2] * 28, [[0] * 28])]), ('Values', 1, [(1, [0] * 28, [[2_000_001] * 28])])):
    check('own', f'4 refused {reason}', why(one.deviation, P, cells), reason)

# ---- section 6
for limits, first, largest in ((('82', '26.5', '82.5', '26.9'), 1, 4),
                               (('74', '25.8', '74.4', '26.15'), 1, 2)):
    for pick, expected in (('first', first), ('largest', largest)):
        check('example', '6.1 ' + pick, one.zone([[box(*limits)]], pick=pick)['zone'], expected)
check('example', '6.1 no zone', why(one.zone, [[box(92, 11, 93, 12)]]), 'No zone')
units = [(0, 0, 1, 1, 10), (1, 0, 3, 1, 20), (3, 0, 5, 1, 30)]
check('own', '6 a border has no area', one.zone([[box(1, 0, 2, 1)]], units), {'zone': 2, 'percent': 20})
check('own', '6 equal areas', one.zone([[box(0, 0, 5, 1)]], units, 'largest')['zone'], 2)
check('own', '6 parts on each other count once',
      one.zone([[box(0, 0, 1, 1)], [box(0, 0, 1, 1)], [box(1, 0, F(9, 4), 1)]], units, 'largest')['zone'], 2)
check('own', '6 a hole', one.zone([[box(0, 0, 1, 1), box(0, 0, 1, 1)], [box(4, 0, 5, 1)]], units)['zone'], 3)
eight = [(0, 0), (2, 2), (2, 0), (0, 2)]
check('own', 'area of a figure of eight', one.area_of([[eight]]), 2)
check('own', 'area of a figure of eight in a box', one.area_of([[eight]], (0, 0, 1, 2)), 1)
check('own', '6 an outline without area', why(one.zone, [[[(75, 30), (76, 31)]]]), 'No zone')
for reason, table in (('Table', []), ('Table', [units[0]] * 21), ('Table', [(1, 0, 1, 1, 5)]),
                      ('Table', [(0, 1, 1, 1, 5)]), ('Table', [(0, 0, 1, 1, 101)]), ('accepted', [units[0]] * 20)):
    check('own', '6 refused', why(one.zone, [[box(0, 0, 1, 1)]], table), reason)
check('own', '6 refused', why(one.zone, [[[(0, 91)]]]), 'Corner')
check('example', '6.2', [[one.percentile([5, 3, 1, 2, 4], p, rank) for p in (0, 50, 69, 100)]
                         for rank in ('line', 'step')], [[1, 3, F(376, 100), 5], [1, 3, 4, 5]])


def of_days(length, *runs):
    """(first day, last day, rain), a later run over an earlier one."""
    year = [0] * length
    for first, last, v in runs:
        year[first - 1:last] = [v] * (last - first + 1)
    return year


Y1981 = of_days(365, (162, 300, 1000), (154, 161, 1100))


def old(*years, percent=75, **named):
    got = one.older_onset(list(years), percent, **named)
    return got['bin'], got['day'], got['passed'], got['rose']


for t, expected in ((155, (22, 155, 1, 0)), (158, (22, 157, 1, 1)), (161, (22, 155, 1, 0))):
    check('example', f'6.3 t {t}', old(Y1981, of_days(365, (t, 300, 1))), expected)
t158 = of_days(365, (158, 300, 1))
check('example', '6.3 on', old(Y1981, t158, day='on'), (22, 158, 1, 1))
check('example', '6.3 seven', old(Y1981, t158, bins='seven'), (22, 157, 1, 1))
check('example', '6.4', old(of_days(365, (1, 49, 9)), percent=95), (18, 127, 0, 0))
check('example', '6.5', old(of_days(365)), (18, 127, 1, 0))
check('own', '6 not passed, but a rise', old(of_days(365, (1, 49, 9), (129, 129, 1)), percent=95),
      (18, 128, 0, 1))
check('own', '6 no rise, on', old(of_days(365), day='on'), (18, 127, 1, 0))
check('own', '6 a rise on the sixth day', old(of_days(365, (154, 161, 5), (160, 160, 6)), percent=100), (22, 159, 1, 1))
check('own', '6 a rise on the seventh day', old(of_days(365, (154, 160, 5), (161, 161, 6)), percent=100), (22, 155, 1, 0))
check('own', '6 own 0', old(Y1981, of_days(365, (200, 364, 10**6)), own=0), (22, 155, 1, 0))
check('own', '6 own 1', old(Y1981, of_days(365, (200, 364, 10**6)))[0], 29)
check('own', '6 the last bin', old(of_days(365, (364, 364, 1)), percent=100), (51, 358, 1, 0))
check('own', '6 day 365 is in no bin', old(of_days(365, (365, 365, 1)), percent=100), (18, 127, 1, 0))
check('own', '6 eight days', old(of_days(365, (154, 154, 1)), percent=100)[0], 21)
check('own', '6 seven days', old(of_days(365, (161, 161, 1)), percent=100, bins='seven')[0], 22)
check('own', '6 days of a bin', [list(one.days_of_bin(i, b)) for i, b in ((0, 'eight'), (0, 'seven'))],
      [list(range(1, 8))] * 2)
check('text', '6 the date', [one.date_of(155, y) for y in (1982, 1984)], [(6, 4), (6, 3)])
year = of_days(365)
for reason, args in (('Years', ([], 5)), ('Years', ([year] * 121, 5)), ('Percent', ([year], 101)),
                     ('Percent', ([year], -1)), ('Days', ([year + [0]], 5)), ('Days', ([year] * 4, 5)),
                     ('Values', ([[-1] + year[1:]], 5)), ('Values', ([[10**12 + 1] + year[1:]], 5)),
                     ('accepted', ([year] * 3 + [year + [0]], 5))):
    check('own', f'6 refused {reason}', why(one.older_onset, *args), reason)
check('own', '6 refused own', why(one.older_onset, [year], 5, own=0), 'Years')

# ================================================================ rule 2

check('text', '1 the MODIS corner', [463_312_716_527_777_750 * n // 10**12 for n in (43_200, 21_600)],
      [20_015_109_353, 10_007_554_676])  # 20,015,109.354 and 10,007,554.677 when rounded

# ---- section 2
S = 100
GRID = 0, 4 * S, S, 4, 5


def shape(*limits, unit=S):
    return [[whole_box(*limits, unit=unit)]]


def held(*outlines, claim='each', grid=GRID):
    return two.pixels_of(*grid, list(outlines), claim)['watersheds']


for n, limits, expected in ((1, (0, 0, 2, 2), ([10, 11, 15, 16], 0)),
                            (2, ('0.5', '0.5', '2.5', '2.5'), ([10, 11, 15, 16], 0)),
                            (3, ('0.6', '0.6', '1.4', '1.4'), ([10, 11, 15, 16], 1)),
                            (4, (1, '0.1', '1.4', '0.4'), ([16], 1))):
    check('example', f'2.{n}', held(shape(*limits)), [expected])
check('example', '2.5', held([[[(10, 10), (90, 10)]]], [], shape(-3, 0, -1, 2)),
      [([15], 1), ([], 0), ([], 0)])
A, B = shape(0, 0, 2, 1), shape(1, 0, 3, 1)
check('example', '2.6 each', held(A, B), [([15, 16], 0), ([16, 17], 0)])
check('example', '2.6 last', held(A, B, claim='last'), [([15], 0), ([16, 17], 0)])
hole = [[whole_box(0, 0, 3, 3, unit=S), whole_box(1, 1, 2, 2, unit=S)]]
check('example', '2.7', held(hole), [([5, 6, 7, 10, 12, 15, 16, 17], 0)])
MODIS = 463_312_716_527_777_750
hole = [[whole_box(0, 0, 3, 3, unit=MODIS), whole_box(1, 1, 2, 2, unit=MODIS)]]
check('example', '2.7 area', two.area_on_plane(hole), 171_726_939)
off = shape('0.4', '0.4', '1.6', '0.6')
check('text', '2 alike, last', held(off, off, claim='last'), [([15, 16], 1), ([15, 16], 0)])
# The first has all pixels that it touches, its middle included. In the first two its edges lie on
# sides of pixels. In the third no edge enters the pixel in the middle, 11.
check('own', '2 alike, last, on the lines of the grid', held(A, A, claim='last')[0], ([15, 16], 1))
check('own', '2 alike, last, no edge within', held(shape(1, 1, 4, 4), shape(0, 0, 5, 4), claim='last')[0],
      ([1, 2, 3, 6, 7, 8, 11, 12, 13], 1))
check('own', '2 alike, last, the middle too', held(shape('0.4', '0.4', '2.6', '2.6'), shape(0, 0, 5, 4),
                                                    claim='last')[0], ([5, 6, 7, 10, 11, 12, 15, 16, 17], 1))
check('own', '2 through a corner only', held([[[(50, 150), (150, 50)]]], [[[(0, 100), (100, 0)]]]),
      [([10, 16], 1), ([15], 1)])
check('own', '2 a line along a side', held([[[(0, 100), (300, 100)]]]), [([], 0)])
check('own', '2 one corner', held([[[(10, 10)]]]), [([15], 1)])
check('own', '2 the last edge', held([[[(110, 10), (110, 20), (290, 20)]]]), [([16, 17], 1)])
check('own', '2 parts on each other', two.area_on_plane(
    [[whole_box(0, 0, 2, 2, unit=10**14)], [whole_box(1, 0, 3, 2, unit=10**14)]]), 6)
check('own', '2 half a hundredth', two.area_on_plane([[whole_box(0, 0, 1, 5, unit=10**14)],
                                                      [whole_box(7, 0, 8, F(1, 2), unit=10**14)]]), 6)
for reason, args in (
        ('Grid', (0, 0, 3, 1, 1, [A])), ('Grid', (0, 0, 0, 1, 1, [A])),
        ('Grid', (0, 0, 10**20 + 2, 1, 1, [A])), ('Grid', (0, 0, 2, 0, 1, [A])),
        ('Grid', (0, 0, 2, 1, 100_001, [A])), ('Grid', (10**23 + 1, 0, 2, 1, 1, [A])),
        ('Corner', (0, 0, 2, 1, 1, [[[[(0, 10**23 + 1)]]]])), ('List', (0, 0, 2, 1, 1, [])),
        ('accepted', (10**23, -10**23, 10**20, 100_000, 100_000, [A]))):
    check('own', f'2 refused {reason}', why(two.pixels_of, *args), reason)

# ---- section 3
group, value = [1, 1, 1, 2, 2, 3], [10, None, 15, 7, 8, None]
second, weight = [20, 5, 0, None, 0, 4], [1, 9, 3, 2, 2, 5]
got = two.figures('mean', 4, group, value, weight=weight)
check('example', '3.1', got, {'exact': [F(55, 4), F(15, 2), None, None], 'given': [14, 8, None, None]})
check('example', '3.1 down', two.figures('mean', 4, group, value, weight=weight, turn='down')['given'],
      [13, 7, None, None])
check('example', '3.2', two.figures('ratio', 4, group, value, second, weight)['exact'],
      [F(5, 4), None, None, None])
check('example', '3.3', two.figures('median', 4, group, value, weight=weight)['given'],
      [15, 7, None, None])
check('example', '3.4', two.figures('median', 1, [1] * 3, [1, 2, 3], weight=[1, 1, 2])['given'], [2])
check('own', '3 up, times', two.figures('mean', 1, [1, 1, 1], [1, 0, 0], times=100, turn='up')['given'], [34])
check('own', '3 below 0', two.figures('ratio', 1, [1], [1], [-1])['given'], [None])
check('own', '3 -2.5', [two.figures('mean', 1, [1, 1], [-2, -3], turn=t)['given'][0]
                        for t in ('nearest', 'down', 'up')], [-2, -3, -2])
for reason, args, named in (
        ('Size', (0, [], []), {}), ('Size', (1_000_001, [], []), {}), ('accepted', (1_000_000, [], []), {}),
        ('Group', (1, [2], [1]), {}), ('Weight', (1, [1], [1]), dict(weight=[0])),
        ('Weight', (1, [1], [1]), dict(weight=[1_000_001])), ('Value', (1, [1], [10**12 + 1]), {}),
        ('Times', (1, [1], [1]), dict(times=0)), ('Times', (1, [1], [1]), dict(times=1_000_001))):
    check('own', f'3 refused {reason}', why(two.figures, 'mean', *args, **named), reason)


# ---- section 4
def put(v, scale=1, kind='int16', half='even', **named):
    got = two.stored(None if v is None else F(v), scale, kind, half, **named)
    return got['moved'] if named else (got['stored'], got['word'])


for v, even, up in (('39.6', 40, 40), ('2.5', 2, 3), ('-2.5', -2, -2), ('-3.5', -4, -3)):
    check('example', f'4.1 {v}', [put(v)[0], put(v, half='up')[0]], [even, up])
for v, kind, expected in (('32767.4', 'int16', (32_767, 'kept')), ('32767.5', 'int16', (32_767, 'high')),
                          ('-40000', 'int16', (-32_767, 'low')), (None, 'int16', (-32_768, 'missing')),
                          ('-0.5', 'uint16', (0, 'kept')), ('-1', 'uint16', (0, 'low')),
                          ('65535', 'uint16', (65_534, 'high')), (None, 'uint16', (65_535, 'missing'))):
    check('example', f'4.2, 4.3 {v} {kind}', put(v, kind=kind), expected)
check('own', '4 -32,768', put(-32_768), (-32_767, 'low'))
for v, scale, limit, side, expected in (('39.6', 1, 40, 'below', 1), ('50.4', 1, 50, 'upto', 1),
                                        ('-1.5024', 100, F(-3, 2), 'below', 1), ('39.4', 1, 40, 'below', 0),
                                        ('39.4', 1, 40, 'upto', 0)):
    check('example', f'4.4 {v}', put(v, scale, limit=limit, side=side), expected)
check('own', '4 missing never moves', put(None, limit=0, side='below'), 0)
check('own', '4 a limit beyond the range', put(50_000, limit=40_000, side='below'), 1)
check('own', '4 refused', [why(two.stored, 1, s, 'int16') for s in (0, 1, 1_000_000, 1_000_001)],
      ['Scale', 'accepted', 'accepted', 'Scale'])
check('own', '4 read back', [two.read_back(n, 100, 'int16') for n in (-32_768, -150)], [None, F(-3, 2)])


# ---- section 5
def mask(outline, reach, y0=10 * S):
    got = two.mask_of(outline, reach, 0, y0, S)
    return got['row'], got['col'], got['down'], got['across'], got['mask']


check('example', '5.1', mask(shape('3.2', '3.2', '3.4', '3.4'), 50), (6, 2, 2, 2, [1] * 4))
check('example', '5.2', mask(shape(3, 3, 4, 4), 0), (6, 3, 1, 1, [1]))
point = [[[(350, 350)] * 3]]
check('example', '5.3', mask(point, 60), (5, 2, 3, 3, [0, 1, 0, 1, 1, 1, 0, 1, 0]))
check('own', '5 exactly at the reach', mask([[[(330, 340)] * 3]], 50)[4], [1] * 4)
check('own', '5 just beyond', mask([[[(331, 341)] * 3]], 50)[4], [1, 1, 0, 1])
check('own', '5 a slanted edge', mask([[[(0, 0), (400, 400)]]], 60, 400)[4],
      [int(abs(r + c - 3) <= 1) for r in range(-1, 5) for c in range(-1, 5)])
# The corner (100, 100) of the square from (0, 0) is 70.71 from the edge, whose ends are 200 away.
slant = [[[(0, 300), (300, 0)]]]
check('own', '5 a corner of the square near an edge', [mask(slant, reach, 300)[4][3 * 5 + 1] for reach in (71, 70)],
      [1, 0])
check('own', '5 within', mask(shape(0, 0, 5, 5), 1)[4], [1] * 49)
ring = [[whole_box(0, 0, 5, 5, unit=S), whole_box(1, 1, 4, 4, unit=S)]]
check('own', '5 a hole', mask(ring, 0)[4].index(0), 12)
check('own', '5 no pixels', mask([[[(300, 300)]]], 0), (7, 3, 0, 0, []))
for reason, args in (('Grid', (point, 1, 0, 0, 5)), ('Corner', ([[[(10**23 + 1, 0)]]], 1, 0, 0, 2)),
                     ('Reach', (point, -1, 0, 0, 2)), ('Reach', (point, 10**20 + 1, 0, 0, 2)),
                     ('No outline', ([[]], 1, 0, 0, 2)),
                     ('Size', ([[[(0, 1), (200_001, 1)]]], 0, 0, 2, 2))):
    check('own', f'5 refused {reason}', why(two.mask_of, *args), reason)
got = two.mask_of([[[(0, 1), (200_000, 1)]]], 0, 0, 2, 2)
check('own', '5 100,000 columns', (got['across'], sum(got['mask'])), (100_000, 100_000))


# ---- section 6
def tile(k, h, v, made):
    return h, v, made, [[10 * k + 1, 10 * k + 2], [10 * k + 3, 10 * k + 4]]


tiles = [tile(1, 0, 0, 5), tile(2, 1, 0, 5), tile(3, 1, 0, 7), tile(4, 0, 1, 5)]
check('example', '6.1', two.map_from_tiles(2, tiles, 1, 1, 2, 3, [1, 1, 1, 1, 1, 0], -9),
      {'values': [14, 33, 34, 42, -9, -9], 'missing': [(1, 1)]})
check('example', '6.2', two.map_from_tiles(2, [tile(1, -1, 0, 1)], 0, -1, 1, 2, [1, 1], -9),
      {'values': [12, -9], 'missing': [(0, 0)]})
one_value = (0, 0, 1, [[7]])
check('example', '6.3', why(two.map_from_tiles, 2, [one_value], 0, 0, 1, 1, [1], 0), 'Tile')
check('own', '6 equal, the first', two.map_from_tiles(2, [tile(1, 0, 0, 5), tile(2, 0, 0, 5)],
                                                      0, 0, 1, 1, [1], 0)['values'], [11])
check('own', '6 by h, then by v', two.map_from_tiles(1, [], 0, 0, 2, 2, [1] * 4, 0)['missing'],
      [(0, 0), (0, 1), (1, 0), (1, 1)])
check('own', '6 by h, then by v, 1 row', two.map_from_tiles(1, [], 5, 0, 1, 2, [1] * 2, 0)['missing'], [(0, 5), (1, 5)])
check('own', '6 missing outside the mask', two.map_from_tiles(1, [], 0, 0, 1, 1, [0], 0)['missing'], [])
for reason, args in (('Size', (0, [], 0, 0, 1, 1, [1], 0)), ('Size', (1, [], 0, 0, 0, 1, [], 0)),
                     ('Size', (1, [], 10**9 + 1, 0, 1, 1, [1], 0)), ('Mask', (1, [], 0, 0, 1, 1, [], 0)),
                     ('Mask', (1, [], 0, 0, 1, 1, [2], 0)), ('Tile', (1, [], 0, 0, 1, 1, [1], 2**31)),
                     ('Tile', (1, [(10**18 + 1, 0, 0, [[0]])], 0, 0, 1, 1, [1], 0)),
                     ('Tile', (1, [(0, 0, 0, [[-2**31 - 1]])], 0, 0, 1, 1, [1], 0))):
    check('own', f'6 refused {reason}', why(two.map_from_tiles, *args), reason)

# ---- section 7
got = two.weeks_of_classes([3] * 20 + [0, 1, 2, 3, 3], 39, 1)
check('example', '7.1', got, {'weeks': 5, 'in class': [1, 1, 1, 2], 'how often': [5, 4, 3, 2],
                              'how strong': [1800, 2250, 2667, 3000]})
for empty, expected in (('missing', [0, None, None, None]), ('zero', [0] * 4)):
    check('example', '7.2 ' + empty, two.weeks_of_classes([0] * 25, 43, 1, empty)['how strong'], expected)
check('example', '7.3', two.weeks_of_classes([0] * 9 + [1] + [0] * 15, 28, 1)['how strong'][0], 63)
check('example', '7.4', two.weeks_of_classes([1] * 25, 30, 0), {'weeks': 14})
check('example', '7.4 no onset', two.weeks_of_classes([1] * 25, -1, 1), None)
halves = {n for n in range(1, 26) for total in range(3 * n + 1) if F(1000 * total, n).denominator == 2}
check('text', '7 halves only with 16 weeks', halves, {16})
for reason, args in (('Labels', ([0] * 24, 19, 1)), ('Labels', ([4] * 25, 19, 1)),
                     ('Onset', ([0] * 25, 18, 1)), ('Onset', ([0] * 25, 44, 1)), ('Crop', ([0] * 25, 19, 2))):
    check('own', f'7 refused {reason}', why(two.weeks_of_classes, *args), reason)

# ---- section 8
classes = lambda index, limits, *v: [two.class_of_index(index, x, limits) for x in v]  # noqa: E731
vci = 3999, 4000, 4001, 6000, 6001
check('example', '8.1 script', classes('VCI', 'script', *vci), [3, 3, 2, 2, 1])
check('example', '8.1 manual', classes('VCI', 'manual', *vci), [3, 2, 2, 1, 1])
spi = -2000, -1999, -1500, -1000, 0, 1, 1000, 1500, 2000, 2001
for limits in ('script', 'manual'):
    check('example', '8.2', classes('SPI', limits, *spi), [8, 7, 7, 6, 5, 4, 4, 3, 2, 1])
some = [1000, 7000, -1, 7000, 1000]
check('example', '8.3', two.most_frequent('VCI', some), (3, 2))
check('example', '8.3 none', [two.most_frequent('VCI', [-1, -1], empty=e) for e in ('missing', 'worst')],
      [(0, 0), (3, 0)])
check('text', '8 MAI script', classes('MAI', 'script', 0, 2500, 2501, 5000, 5001, 10_000, 10_001),
      [3, 3, 2, 2, 1, 1, None])
check('text', '8 MAI manual', classes('MAI', 'manual', 5000, 5001, 7500, 7501, 100_000, 100_001),
      [3, 2, 2, 1, 1, None])
check('text', '8 values', classes('VCI', 'manual', -1, 0, 10_000, 10_001) + classes(
    'SPI', 'manual', -100_001, -100_000, 100_000, 100_001), [None, 3, 1, None, None, 8, 1, None])
check('own', '8 no SPI', two.most_frequent('SPI', [-1_000_000], empty='worst'), (8, 0))
check('text', '8 area sown', [two.class_of_sown(v) for v in (F(333, 10), F(334, 10), 50, 51, None)],
      [3, 2, 2, 1, 1])
check('own', '8 a third is above 33.3', two.class_of_sown(F(100, 3)), 2)
check('own', '8 windows with a 1', two.windows_with_a_one([1, 0, 1]), 2)
check('own', '8 refused', [why(two.most_frequent, 'VCI', [1] * n) for n in (0, 60, 61)],
      ['Windows', 'accepted', 'Windows'])

# ---- section 9
NO_SPI = -1_000_000
CALM = 0, 0, 0, 10_000, 100_000          # dry, scanty, SPI, VCI, MAI
WORST = 1, 1, -2000, 3000, 4000


def season(windows, onset=19, crop=1, sown=100, usual=100, **named):
    windows = list(windows) + [CALM] * (22 - len(windows))
    return two.causes(onset, crop, *(list(x) for x in zip(*windows)), sown, usual, **named)


ALL, DRY, SCANTY, SPI = (1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)
got = season([CALM] * 5 + [WORST] * 3 + [(0, 1, 0, 5000, 6000)], onset=21, sown=80)
check('example', '9.1 labels', got['labels'], [0] * 5 + [3] * 6 + [2] + [0] * 13)
check('example', '9.1', {k: v for k, v in got.items() if k != 'labels'}, {
    'drought weeks': 7, 'drought year': 1, 'mild': {'list': [], 'windows': 0, 'different': 0},
    'moderate and severe': {'list': [((3, ALL, (2, 2, 1)), 3), ((2, SCANTY, (1, 1, 1)), 1)],
                            'windows': 4, 'different': 2}})
two_dry = [(1, 0, 0, 3000, 4000)] * 2
got = season(two_dry)
check('example', '9.2', (got['drought weeks'], got['drought year'], len(got)), (5, 0, 3))
got = season(two_dry, least=5)
check('example', '9.2 least 5', (got['drought year'], got['moderate and severe']['windows']), (1, 2))
once = [(1, 0, 0, 5000, 6000), (0, 1, 0, 5000, 6000), (0, 0, -1501, 5000, 6000), (1, 1, 0, 5000, 6000),
        (1, 0, 0, 1000, 1000)]
got = season(once, sown=80)['moderate and severe']
check('example', '9.3', got, {'list': [((3, DRY, (2, 2, 1)), 1), ((2, SPI, (1, 1, 1)), 1),
                                       ((2, (1, 1, 0), (1, 1, 1)), 1)], 'windows': 5, 'different': 5})
for v in (-1500, NO_SPI):
    check('example', '9.4', season([(0, 0, v, 0, 0)] * 22)['drought weeks'], 0)
check('text', '9 the text', two.as_text((3, (1, 0, 1), (2, 1, 2))),
      'severe: dry spell + SPI; VCI severe, MAI moderate, area sown severe')
orders = [(0, 0, -1501), (1, 0, -1501), (1, 1, -1501), (1, 1, 0), (1, 0, 0), (0, 1, -1501), (0, 1, 0)]
got = season([(*t, 5000, 6000) for t in reversed(orders)], top=22)['moderate and severe']['list']
check('text', '9 order of triggers', [cause[1] for cause, _ in got],
      [(a, b, int(c < 0)) for a, b, c in orders])
levels = [(v, m) for v in (5000, 6000, 3999) for m in (5001, 7501, 5000)]
got = season([(1, 0, 0, *x) for x in reversed(levels)], sown=85, top=22, least=0)
L = {5000: 1, 6000: 0, 3999: 2, 5001: 1, 7501: 0, 5000.5: 2}
lev = lambda v, m: (L[v], 1 if m == 5001 else 0 if m == 7501 else 2, 0)  # noqa: E731
check('text', '9 order of levels', [c[2] for c, _ in got['moderate and severe']['list']],
      [lev(v, m) for v, m in levels if 0 not in lev(v, m)[:2]])
check('text', '9 order of levels, mild', [c[2] for c, _ in got['mild']['list']],
      [lev(v, m) for v, m in levels if 0 in lev(v, m)[:2]])
check('text', '9 area sown', [two.level_of_sown(*x) for x in (
    (75, 100), (76, 100), (84, 100), (85, 100), (-1, 100), (0, 0), (0, -1), (0, 1))], [2, 1, 1, 0, 0, 0, 0, 2])
check('own', '9 windows before mildness', season([WORST] * 2 + [CALM] * 8 + [(1, 0, 0, -1, -1)] * 3, least=5)
      ['mild'], {'list': [((1, DRY, (0, 0, 0)), 3)], 'windows': 3, 'different': 1})
check('own', '9 a window before the onset', season([WORST] * 2, onset=21, least=0)['drought weeks'], 0)
check('own', '9 onset 41', season([WORST] * 22, onset=41)['drought weeks'], 0)
check('own', '9 more windows first', [n for _, n in season([WORST] + two_dry)['moderate and severe']['list']],
      [2, 1])
check('own', '9 more windows before a higher class', [(c[0], n) for c, n in season(
    [WORST] + [(1, 0, 0, 5000, 6000)] * 2, sown=80)['moderate and severe']['list']], [(2, 2), (3, 1)])
check('own', '9 not known', [season([WORST] * 22, **x) for x in (dict(onset=-1), dict(crop=0))],
      ['not known'] * 2)
lists = dict(onset=19, crop=1, dry=[0] * 22, scanty=[0] * 22, spi=[0] * 22, vci=[0] * 22, mai=[0] * 22,
             sown=1, usual=1)
for reason, change in (
        ('Windows', dict(dry=[0] * 21)), ('Onset', dict(onset=18)), ('Onset', dict(onset=44)),
        ('Flag', dict(crop=2)), ('Flag', dict(scanty=[2] * 22)), ('Value', dict(spi=[100_001] * 22)),
        ('Value', dict(spi=[-100_001] * 22)), ('Value', dict(vci=[10_001] * 22)), ('Value', dict(vci=[-2] * 22)),
        ('Value', dict(mai=[100_001] * 22)), ('Value', dict(sown=10**17 + 1)), ('Value', dict(usual=-2)),
        ('Least', dict(least=26)), ('Least', dict(least=-1)), ('Top', dict(top=0)), ('Top', dict(top=23)),
        ('accepted', dict(sown=10**17, usual=10**17, least=25, top=22))):
    check('own', f'9 refused {reason}', why(two.causes, **{**lists, **change}), reason)

# ---- the largest number of years
check('own', '120 years', [
    why(one.deviation, 120, [(1_000_000, [2_000_000] * 28, [[2_000_000] * 28] * 120)]),
    why(one.onset, **{**base, 'Y': 120, 'season': 2100, 'rain': [dry] * 120, 'stations': [ALWAYS] * 120}),
    why(one.older_onset, [[10**12] * (366 if one.leap(1981 + y) else 365) for y in range(120)], 100)], ['accepted'] * 3)

# ---- the order of the reasons: every fault at once, and then the first one mended, and so on
ring_far, year = [[[(10**24, 0)]]], [0] * 365


def in_order(function, *steps):
    """Each step is (reason, the bad arguments, the good arguments)."""
    args = {k: v for _, bad, _ in steps for k, v in reversed(bad.items())}
    for reason, bad, _ in reversed(steps):
        args.update(bad)
    for reason, bad, good in steps:
        args.update(bad)
        check('own', f'order, {function.__name__} {reason}', why(function, **args), reason)
        args.update(good)
    check('own', f'order, {function.__name__}', why(function, **args), 'accepted')


in_order(one.regions, ('Place', dict(row=0, col=0, down=1, across=0), dict(across=2)),
         ('Land', dict(land=[1]), dict(land=[1, 1])),
         ('Code', dict(areas=[(ring_far, 9)]), {}), ('Corner', dict(areas=[(ring_far, 1)]), {}),
         ('No region', dict(areas=[], mainland=[]), dict(areas=[([[box(-180, 49, -179, 50)]], 1)])))
in_order(one.onset, ('Years', dict(Y=0, season=1981), dict(Y=1)),
         ('Place', dict(row=-1, col=0, down=1, across=1), dict(row=0)),
         ('Cells', dict(region=[0], india=[1]), dict(region=[4])), ('Table', dict(table=[]), dict(table=one.SETTINGS)),
         ('Days', dict(rain=[[[-2]] * 116], stations=[stations()]), {}), ('Values', dict(rain=[[[-2]] * 117]), dict(rain=[dry])),
         ('Kerala', dict(stations=[stations()]), dict(stations=[ALWAYS])))
in_order(one.deviation, ('Years', dict(P=0), dict(P=1)), ('Cells', dict(cells=[(0, [-2], [])]), {}),
         ('Days', dict(cells=[(1, [-2] * 27, [[0] * 28])]), {}), ('Values', dict(cells=[(1, [-2] * 28, [[0] * 28])]), dict(cells=ok)))
in_order(one.zone, ('Corner', dict(outline=ring_far), dict(outline=[])), ('Table', dict(table=[]), dict(table=units)),
         ('No zone', {}, dict(outline=[[box(0, 0, 1, 1)]])))
in_order(one.older_onset, ('Years', dict(years=[]), {}), ('Percent', dict(years=[[-1]], percent=101), dict(percent=5)),
         ('Days', dict(years=[[-1]]), {}), ('Values', dict(years=[[-1] + year[1:]]), dict(years=[year])))
in_order(two.pixels_of, ('Grid', dict(x0=0, y0=0, s=1, down=1, across=1), dict(s=2)),
         ('Corner', dict(watersheds=[ring_far]), {}), ('List', dict(watersheds=[]), dict(watersheds=[[]])))
in_order(two.figures, ('Size', dict(figure='mean', G=0), dict(G=1)), ('Group', dict(group=[2]), dict(group=[1])),
         ('Weight', dict(weight=[0]), dict(weight=[1])), ('Value', dict(value=[10**13]), dict(value=[1])),
         ('Times', dict(times=0), dict(times=1)))
in_order(two.mask_of, ('Grid', dict(x0=0, y0=0, s=1), dict(s=2)), ('Corner', dict(outline=ring_far), dict(outline=[])),
         ('Reach', dict(reach=-1), dict(reach=0)), ('No outline', {}, {}), ('Size', dict(outline=[[[(0, 0), (10**6, 0)]]]), dict(outline=point)))
in_order(two.map_from_tiles, ('Size', dict(size=0, row0=0, col0=0, down=1, across=1), dict(size=1)),
         ('Mask', dict(mask=[]), dict(mask=[1])), ('Tile', dict(tiles=[(0, 0, 0, [])], gap=0), dict(tiles=[])))
in_order(two.weeks_of_classes, ('Labels', dict(labels=[]), dict(labels=[0] * 25)), ('Onset', dict(onset=0), dict(onset=19)),
         ('Crop', dict(crop=2), dict(crop=1)))
in_order(two.causes, ('Windows', dict(dry=[2]), dict(dry=[2] * 22)), ('Onset', dict(onset=0), dict(onset=19)),
         ('Flag', dict(crop=1, scanty=[0] * 22), dict(dry=[0] * 22)),
         ('Value', dict(spi=[0] * 22, vci=[0] * 22, mai=[0] * 22, sown=-2, usual=0), dict(sown=0)),
         ('Least', dict(least=26), dict(least=6)), ('Top', dict(top=0), dict(top=3)))

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'),
                   ('own', 'worked out by hand here')):
    good, bad = tally[kind]
    print(f'{good:4} of {good + bad} checks agree: {name}')
sys.exit(any(bad for _, bad in tally.values()))
