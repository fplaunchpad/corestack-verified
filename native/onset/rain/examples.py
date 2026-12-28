#!/usr/bin/env python3
"""The worked examples of the rule, and examples for ties, exact limits, refusals and their order: examples.py PROGRAM"""
import copy, fractions, random, sys
from files import *
from examples_base import *
run = Program(sys.argv[1]); done = 0; sys.set_int_max_str_digits(0)


def check(name, numbers, wanted):
    global done
    got = run(numbers); done += 1
    if got != wanted: sys.exit(f'{name}: {got[:12]} and not {wanted[:12]}')


def refused(name, numbers, why): check(name, numbers, [('refused', why)])


# ---------------------------------------------------------------- Section 2. Positions in 1/40 of a degree: the centre of row r and column c is at 2000 - (2 r + 1) and (2 c + 1) - 7200.
def rule2(name, down, across, areas, wanted, land=None, mainland=(), india=None):
    n = down * across
    check(name, regions(ROW, COL, down, across, land or [1] * n, areas, list(mainland)), [[g, i] for g, i in zip(wanted, india or [0] * n)])


rule2('2.1', 3, 4, [(4, cell(0, 0)), (0, cell(0, 1)), (0, cell(0, 2)), (0, cell(0, 3)), (1, cell(2, 3))], [4, 4, 4, 1, 4, 4, 1, 1, 4, 1, 1, 0], [1] * 11 + [0], [cell(0, 0, 3, 3)], [1, 1, 1, 0] * 3)
rule2('2.2', 3, 4, [(4, cell(0, 0, 3, 4)), (1, cell(0, 0, 3, 2))], [1, 1, 4, 4] * 3)
rule2('2.3', 3, 4, [(7, cell(0, 0, 3, 4)), (2, half)], [7, 7, 7, 7, 2, 2, 7, 7, 2, 2, 7, 7])
refused('2.4', regions(ROW, COL, 3, 4, [1] * 12, [(0, cell(0, 0, 3, 4))], []), 5)
rule2('2.5 west', 1, 3, [(4, cell(0, 0)), (1, cell(0, 2))], [4, 4, 1])
rule2('2.5 north', 3, 1, [(1, cell(0, 0)), (4, cell(2, 0))], [1, 1, 4])
rule2('2.5 corner', 2, 2, [(4, cell(0, 1)), (1, cell(1, 0))], [4, 4, 1, 4])
rule2('north before west: 4 cells equally near', 3, 3, [(1, cell(0, 1)), (2, cell(1, 0)), (3, cell(1, 2)), (4, cell(2, 1))], [1, 1, 1, 2, 1, 3, 2, 4, 3])
rule2('the south wins when it is nearer', 4, 1, [(1, cell(0, 0)), (4, cell(3, 0))], [1, 1, 4, 4])
rule2('3, 4 and 0, 5 are equally near', 6, 5, [(1, cell(0, 0)), (2, cell(3, 4))], [
    {True: 1, False: 2}[(r * r + c * c, 0) <= ((r - 3) ** 2 + (c - 4) ** 2, 3)] for r in range(6) for c in range(5)])
rule2('the code of a cell that is no land is taken', 1, 3, [(5, cell(0, 0))], [0, 5, 5], [0, 1, 1])
rule2('no mainland', 1, 1, [(3, cell(0, 0))], [3])
rule2('two outlines of the mainland, one inside the other', 1, 3, [(3, cell(0, 0))], [3, 3, 3], mainland=[cell(0, 0, 1, 2), cell(0, 1)], india=[1, 1, 0])
rule2('India does not depend on the region or on an area', 1, 2, [(3, cell(0, 0))], [3, 3], mainland=[cell(0, 1)], india=[0, 1])
hole = [cell(0, 0, 3, 3)[0] + cell(1, 1)[0]]
rule2('a hole', 3, 3, [(6, cell(0, 0, 3, 3)), (7, hole)], [7, 7, 7, 7, 6, 7, 7, 7, 7])
rule2('two parts that overlap count once', 1, 3, [(6, cell(0, 0, 1, 3)), (7, [cell(0, 0, 1, 2)[0], cell(0, 1, 1, 2)[0]])], [7, 7, 7])
rule2('rings with less than 3 corners hold nothing', 1, 2, [(6, cell(0, 0, 1, 2)), (7, [[[], [(0, 0)], [(-7200, -3600), (7200, 2000)]], []]), (7, [])], [6, 6])
rule2('codes 1 to 7', 1, 7, [(g, cell(0, g - 1)) for g in range(1, 8)], list(range(1, 8)))
check('the whole width', regions(0, 0, 1, 1000, [1] * 1000, [(1, box(0, 0, 1, 1)), (2, box(0, 999, 1, 1000))], []), [[1, 0]] * 500 + [[2, 0]] * 500)
check('the last row and column, and an area beyond the pole', regions(3999, 7199, 1, 1, [1], [(1, box(0, 7199, 2800, 7200))], []), [('refused', 5)])
check('the last column', regions(2799, 7199, 1, 1, [1], [(1, [[[(-7200, -3600), (7200, -3600), (7200, 3600), (-7200, 3600)]]])], []), [[1, 0]])
U = 10 ** 16
check('the largest unit', regions(1000, 3600, 1, 1, [1], [(1, [[[(0, -U // 2 - 1), (U, -U // 2 - 1), (U, U), (0, U)]]])], [], unit=U), [[1, 0]])
one = lambda **k: regions(**{**dict(row=ROW, col=COL, down=1, across=1, land=[1], areas=[(4, cell(0, 0))], mainland=[]), **k})
for name, k in {'row -1': dict(row=-1), 'column -1': dict(col=-1), 'no rows': dict(down=0, land=[]), 'no columns': dict(across=0, land=[]), '1001 rows': dict(down=1001), '1001 columns': dict(across=1001), 'behind the last row': dict(row=4000),
                'behind the last column': dict(col=7200), 'far down': dict(down=2 ** 62 - 1), 'beyond 63 bits': dict(row=-2 ** 63)}.items(): refused(name, one(**k), 1)
for name, k in {'land 2': dict(land=[2]), 'land -1': dict(land=[-1]), 'two marks': dict(land=[1, 1]), 'no mark': dict(land=[])}.items(): refused(name, one(**k), 2)
for code in (-1, 8): refused(f'code {code}', one(areas=[(4, cell(0, 0)), (code, cell(0, 0))]), 3)
for p in ((-7201, 0), (7201, 0), (0, -3601), (0, 3601)):
    refused(f'corner {p}', one(areas=[(4, cell(0, 0)), (0, [[[p]]])]), 4); refused(f'mainland {p}', one(mainland=[[[[p]]]]), 4)
check('corners at the ends', one(areas=[(4, cell(0, 0)), (0, [[[(-7200, -3600), (7200, 3600)]]])]), [[4, 0]])
refused('no areas', one(areas=[]), 5)
refused('place before land', one(row=-1, land=[2]), 1); refused('land before code', one(land=[2], areas=[(9, [])]), 2); refused('code before corner', one(areas=[(9, [[[(7201, 0)]]])]), 3)
refused('corner before region', one(areas=[(1, [[[(7201, 0)]]])]), 4)
for name, f in {'unit 0': one(unit=0), 'a unit above 10^16': one(unit=U + 1), 'more land than numbers': one(lands=10 ** 9), 'a number too many': one() + [0], 'one too few': one()[:-1], 'minus one ring': one(areas=[(4, cell(0, 0))])[:12] + [-1],
                'nothing': [], 'one number': [2], 'question 5': [5, 1, 1], 'question -2': [-2]}.items(): refused(name, f, 0)

# ---------------------------------------------------------------- Section 3.
wet = lambda days: [[15000] * 12 if d in days else [0] * 12 for d in range(117)]
from14 = wet(range(14, 117))
def rain(f, cells=1): return [[f(d)] * cells if not isinstance(f(d), list) else f(d) for d in range(117)]
from_day = lambda k, v=500: rain(lambda d: v if d >= k else 0)
def rule3(name, rains, wanted, stations=None, region=4, row=740, season=None, k=15, **more):
    n = len(rains[0][0])
    check(name, onset(season or 1980 + len(rains), row, 5140, 1, n, [region] * n, more.pop('india', [1] * n), stations or [from14] * len(rains), rains, **more), [[k]] + wanted)


rule3('3.1', [from_day(0, 0)], [[21, 21, 22, 3]])
refused('3.1 a single pair before 22 May', onset(1981, 740, 5140, 1, 1, [4], [1], [wet([13, 14])], [from_day(0)]), 7)
rule3('3.2', [from_day(30)], [[21, 31, 23, 1]])
rule3('3.3', [rain(lambda d: 500 if d in (20, 21) else 0)], [[21, 21, 22, 1]])
rule3('3.4', [from_day(0, 499)], [[21, 21, 22, 3]]); rule3('3.4 with 500', [from_day(0)], [[21, 21, 22, 1]])
rule3('3.5', [from_day(0)], [[47, 47, 25, 2]], region=7, row=320); rule3('3.5 dry', [from_day(0, 0)], [[47, 47, 25, 2]], region=7, row=320)
rule3('3.6', [from_day(40), from_day(45), from_day(20)], [[39, 39, 24, 1]])
rule3('3.7', [from_day(0)], [[120, 116, 35, 3]], [wet([113, 114])], k=114); rule3('3.7 region 7', [from_day(0)], [[118, 116, 35, 2]], [wet([113, 114])], region=7, k=114)
rule3('3.8', [rain(lambda d: [1000, -1, 9000])], [[21, 21, 22, 1], [21, 21, 22, 1], [21, 21, 22, 1]], india=[1, 1, 0])
rule3('beside the sea, 999', [rain(lambda d: [999, -1, 9000])], [[21, 21, 22, 3]] * 3, india=[1, 1, 0])
rule3('no cell of the box is in India', [from_day(0)], [[21, 21, 22, 3]], india=[0])
# The box has 10 cells to each side. A cell 10 columns away has 21 * 500, one 11 away has nothing.
far = lambda at, v: rain(lambda d: [v if c == at else 0 for c in range(30)])
got = run(onset(1981, 740, 5140, 1, 30, [4] * 30, [1] * 30, [from14], [far(15, 500 * 21)])); done += 1
need([l[3] for l in got[1:]] == [1 if 5 <= c <= 25 else 3 for c in range(30)], 'the box', got)
got = run(onset(1981, 740, 5140, 30, 1, [4] * 30, [1] * 30, [from14], [far(15, 500 * 21)])); done += 1
need([l[3] for l in got[1:]] == [1 if 5 <= c <= 25 else 3 for c in range(30)], 'the box', got)
got = run(onset(1981, 740, 5140, 1, 30, [4] * 30, [1] * 30, [from14], [far(15, 500 * 21 - 1)])); done += 1
need([l[3] for l in got[1:]] == [1 if c in range(5, 10) or c in range(20, 26) and c > 19 and min(30, c + 11) - max(0, c - 10) < 21 else 3 for c in range(30)], 'the box', got)
six = [[15000] * 6 + [-1] * 6 if d in (30, 31) else [15000] * 5 + [14999] * 7 for d in range(117)]
rule3('six stations, the others missing', [from_day(0)], [[37, 37, 24, 1]], [six], k=31)
rule3('a pair on 21 and 22 May', [from_day(0)], [[21, 21, 22, 1]], [wet([14, 15])]); rule3('a pair on 22 and 23 May', [from_day(0)], [[22, 22, 22, 1]], [wet([15, 16])], k=16)
rule3('the last pair', [from_day(0)], [[122, 116, 35, 3]], [wet([115, 116])], k=116); refused('a pair behind the end', onset(1981, 740, 5140, 1, 1, [4], [1], [wet([116])], [from_day(0)]), 7)
rule3('rain on the last two days', [from_day(115)], [[21, 116, 35, 1]]); rule3('rain on the last day', [from_day(116)], [[21, 21, 22, 3]])
rule3('e is day 116', [from_day(0)], [[116, 116, 35, 1]], [wet([109, 110])], k=110); rule3('e is day 117', [from_day(0)], [[117, 116, 35, 3]], [wet([110, 111])], k=111)
rule3('no way north from row 800 on', [from_day(0)], [[15, 15, 20 + 1, 1]], row=800); rule3('the last row with a way', [from_day(0)], [[16, 16, 21, 1]], row=799)
rule3('a way of 4.95 and of 5.05 days', [from_day(0)], [[20, 20, 21, 1]], row=750); rule3('5.05', [from_day(0)], [[21, 21, 22, 1]], row=749)
for g, (limit, speed, _) in enumerate(TABLE, 1):
    e = 15 + -(-959 // (10 * speed))
    if limit > 0: rule3(f'limit of region {g}', [from_day(0, limit)], [[e, e, 19 + e // 7, 1]], region=g, row=320); rule3(f'below it {g}', [from_day(0, limit - 1)], [[e, e, 19 + e // 7, 3]], region=g, row=320)
rule3('an even number of lags', [from_day(40), from_day(46), from_day(20)], [[39, 39, 24, 1]]); rule3('an odd number', [from_day(40), from_day(46), from_day(60), from_day(20)], [[42, 42, 25, 1]])
rule3('the first year', [from_day(40)] * 2, [[21, 41, 24, 1]], season=1981); rule3('later years do not count', [from_day(40), from_day(20), from_day(90)], [[36, 36, 24, 1]], season=1982)
rule3('a lag of a year without rain', [from_day(0, 0), from_day(0, 0), from_day(20)], [[21, 21, 22, 1]])
rule3('a margin above the lag', [from_day(40), from_day(20)], [[21, 21, 22, 1]], table=[[500, 2, 60]] * 7); rule3('a margin of 0', [from_day(40), from_day(20)], [[41, 41, 24, 1]], table=[[500, 2, 0]] * 7)
check('region 0 has no answer', onset(1981, 740, 5140, 1, 2, [0, 4], [0, 1], [from14], [rain(lambda d: [500, 500])]), [[15], None, [21, 21, 22, 1]])
base = lambda **k: onset(**{**dict(season=1981, row=740, col=5140, down=1, across=1, region=[4], india=[1], stations=[from14], rain=[from_day(0)]), **k})
for name, k in {'season 1980': dict(season=1980), 'season 1982': dict(season=1982), 'no years': dict(years=0), '121 years': dict(years=121)}.items(): refused(name, base(**k), 1)
for name, k in {'row': dict(row=4000), 'column': dict(col=-1), 'rows': dict(down=1001), 'columns': dict(across=0)}.items(): refused(name, base(**k), 2)
for name, k in {'region 8': dict(region=[8]), 'region -1': dict(region=[-1]), 'mark 2': dict(india=[2]), 'a mark without a region': dict(region=[0]), 'two regions': dict(region=[4, 4]), 'no mark': dict(india=[])}.items(): refused(name, base(**k), 3)
T = lambda at, v: [[v if i == at and g == 6 else x for i, x in enumerate(l)] for g, l in enumerate(TABLE)]
for name, t in {'six lines': TABLE[:6], 'eight lines': TABLE + TABLE[:1], 'limit 0': T(0, 0), 'limit -2': T(0, -2), 'limit 1000001': T(0, 1000001), 'speed 0': T(1, 0), 'speed 41': T(1, 41), 'margin -1': T(2, -1), 'margin 61': T(2, 61)}.items(): refused(name, base(table=t), 4)
for t in (T(0, 1), T(0, 1000000), T(1, 1), T(1, 40), T(2, 0), T(2, 60)): check('the ends of the table', base(table=t), [[15], [21, 21, 22, 1]])
for name, k in {'116 days': dict(rain=[from_day(0)[:116]]), '118 days': dict(rain=[from_day(0) + [[0]]]), 'two numbers a day': dict(rain=[rain(lambda d: 0, 2)]), '11 stations': dict(stations=[[d[:11] for d in from14]]), '116 days of stations': dict(stations=[from14[:116]]),
                'two years of stations': dict(stations=[from14] * 2), 'a year of rain more': dict(rain=[from_day(0)] * 2, years=1)}.items(): refused(name, base(**k), 5)
for v in (-2, 2000001):
    refused(f'rain {v}', base(rain=[from_day(116, v)]), 6); refused(f'station {v}', base(stations=[from14[:-1] + [[0] * 11 + [v]]]), 6)
check('the most rain', base(rain=[from_day(0, 2000000)]), [[15], [21, 21, 22, 1]])
refused('a later year without a Kerala day', base(rain=[from_day(0)] * 2, stations=[from14, wet([])]), 7)
refused('years before place', base(season=0, row=-1), 1); refused('place before cells', base(row=-1, region=[9]), 2); refused('cells before table', base(region=[9], table=[]), 3); refused('table before days', base(table=[], rain=[from_day(0)[:5]]), 4)
refused('days before values', base(rain=[from_day(0, -7)[:5]]), 5); refused('values before Kerala', base(rain=[from_day(0, -7)], stations=[wet([])]), 6); refused('a number too many', base() + [0], 0); refused('one too few', base()[:-1], 0)
# Every length of the arrays: parts of 1 to 40 columns and of 1 to 40 rows, south of 10 degrees north, and each of the first five years.
for n in range(1, 41):
    for down, across in ((1, n), (n, 1)): check(f'{down} by {across} cells', onset(1981, 800, 5140, down, across, [4] * n, [1] * n, [from14], [[[500] * n] * 117]), [[15]] + [[15, 15, 21, 1]] * n)
for y in range(1, 6): check(f'year {y} of 5', onset(1980 + y, 800, 5140, 1, 2, [4] * 2, [1] * 2, [from14] * 5, [[[500] * 2] * 117] * 5), [[15]] + [[15, 15, 21, 1]] * 2)
# Wide and long parts with rain in one column or row alone, nine years, and rain of metres a day.
for at in (0, 499, 500, 550, 599):
    marks = [1 if n == at else 0 for n in range(600)]
    for down, across in ((1, 600), (600, 1)): check(f'600 cells, rain in {at}', onset(1981, 800, 5140, down, across, [4] * 600, marks, [from14], [[[500] * 600] * 117]), [[15]] + [[15, 15, 21, 1 if abs(n - at) <= 10 else 3] for n in range(600)])
check('nine years', onset(1989, 800, 5140, 1, 1, [4], [1], [from14] * 9, [from_day(0)] * 9), [[15], [15, 15, 21, 1]])
for v in (1_000_000, 1_000_001, 1_500_000, 1_999_999): check(f'{v} micrometres a day', onset(1981, 800, 5140, 1, 1, [4], [1], [from14], [from_day(0, v)], table=[[1_000_000, 40, 0]] * 7), [[15], [15, 15, 21, 1]])

# ---------------------------------------------------------------- Sections 4 and 5. The exact q is compared as a fraction.
first = lambda v: [v] + [0] * 27
def rule4(name, cells, wanted, **k):
    global done
    (d, c, top, bottom), = run(deviation(cells, **k)); done += 1
    if (d, c) != wanted: sys.exit(f'{name}: {(d, c)} and not {wanted}')
    need((bottom == 0) == (d == -1000000) and (bottom == 0 or d == (200 * top + bottom) // (2 * bottom)), name)
for r, both in {81: (-1900, 0), 80: (-2000, 1), 41: (-5900, 1), 40: (-6000, 2), 0: (-10000, 2), 250: (15000, 0)}.items():
    for o in (0, 1): rule4(f'4.1 {r}', [(1, first(r), [first(100)])], both, older=o)
rule4('4.2', [(1, first(405), [first(1000)])], (-5950, 1)); rule4('4.2 older', [(1, first(405), [first(1000)])], (-5950, 2), older=1)
rule4('4.3', [(1, first(799999), [first(1999997)])], (-6000, 1))
rule4('4.4', [(1, first(1), [first(1), first(0), first(1)])], (5000, 0))
five = [(1, first(100), [first(100)]), (1, first(0), [first(300)])]; six_ = [five[0], (1, [-1] + [0] * 27, [first(300)])]
rule4('4.5', five, (-7500, 2)); rule4('4.5 ratios', five, (-5000, 1), ratios=1)
rule4('4.6', six_, (-5000, 1)); rule4('4.6 strict', six_, (-1000000, -1), strict=1); rule4('4.6 ratios', six_, (0, 0), ratios=1); rule4('4.6 ratios strict', six_, (-1000000, -1), ratios=1, strict=1)
rule4('4.7', [(1, first(5), [first(0)])], (-1000000, -1)); rule4('4.7 ratios', [(1, first(5), [first(0)])], (-1000000, -1), ratios=1)
rule4('a normal of 0 in one cell', [five[0], (1, first(5), [first(0)])], (0, 0), ratios=1); rule4('and strict', [five[0], (1, first(5), [first(0)])], (-1000000, -1), ratios=1, strict=1)
rule4('weights', [(3, first(100), [first(100)]), (1, first(0), [first(100)])], (-2500, 1)); rule4('weights, ratios', [(3, first(100), [first(100)]), (1, first(0), [first(300)])], (-2500, 1), ratios=1)
for day in range(28):
    at = lambda v: [v if i == day else 0 for i in range(28)]
    rule4(f'day {day}', [(1, at(50), [at(100)])], (-5000, 1)); rule4(f'gap on day {day}', [(1, at(-1), [first(100)])], (-1000000, -1)); rule4(f'gap of a past year on day {day}', [(1, first(5), [first(100), at(-1)])], (-1000000, -1))
rule4('a half goes up', [(1, first(100005), [first(200000)])], (-5000, 1)); rule4('a half above 0', [(1, first(200001), [first(200000)] )], (0, 0)); rule4('a half up to 1', [(1, first(20001), [first(20000)])], (1, 0))
rule4('just below -19', [(1, first(1619999), [first(2000000)])], (-1900, 1)); rule4('just above -59, older', [(1, first(820001), [first(2000000)])], (-5900, 1), older=1); rule4('just below', [(1, first(819999), [first(2000000)])], (-5900, 2), older=1)
rule4('just below -60', [(1, first(799999), [first(2000000)])], (-6000, 2))
rule4('120 years and the largest numbers', [(1000000, [2000000] * 28, [[2000000] * 28] * 120)] * 3, (0, 0)); rule4('the same, ratios', [(1000000, [2000000] * 28, [[2000000] * 28] * 120)] * 3, (0, 0), ratios=1)
one = [(1, first(1), [first(1)])]
for name, f, why in [('ratios 2', deviation(one, ratios=2), 0), ('strict -1', deviation(one, strict=-1), 0), ('older 2', deviation(one, older=2), 0), ('no past years', deviation([(1, first(1), [])]), 1), ('121 years', deviation(one, past=121), 1),
                     ('no cells', deviation(one, shape=(0, 2, 28))[:8], 2), ('weight 0', deviation([(0, first(1), [first(1)])]), 2), ('weight 1000001', deviation([(1000001, first(1), [first(1)])]), 2), ('a year too few', deviation([(1, first(1), [first(1)])], past=2), 3),
                     ('27 days', deviation([(1, first(1)[:27], [first(1)[:27]])]), 3), ('rain -2', deviation([(1, first(-2), [first(1)])]), 4), ('rain 2000001', deviation([(1, first(1), [first(2000001)])]), 4),
                     ('years before cells', deviation([(0, first(1), [])]), 1), ('cells before days', deviation([(0, first(1), [first(1)])], past=2), 2), ('days before values', deviation([(1, first(-2), [first(1)])], past=2), 3), ('one too many', deviation(one) + [0], 0)]: refused(name, f, why)

# Files of 90 and 112 MB, in which the last cells count.
rule4('90 MB', [(1, first(81), [first(100)] * 3)] * 100_000, (-1900, 0)); rule4('112 MB', [(1, first(81 if k < 50_000 else 0), [first(100)] * 4) for k in range(100_000)], (-5950, 1))
# Large ones: 46 MB, the most cells, and an answer of more than 5,000 digits.
many = [(1 + i % 5, first(81 + i % 7), [first(100 + i % 3)]) for i in range(100_000)]
F = fractions.Fraction; share = 100 * (F(sum(w * a[0] for w, a, _ in many), sum(w * n[0] for w, _, (n,) in many)) - 1)
(d, c, top, bottom), = run(deviation(many)); need(F(top, bottom) == share and d == (200 * top + bottom) // (2 * bottom) and c == 0, 'the most cells'); done += 1
long = [(1, first(81 + i % 7), [first(1_999_993 - 2 * i)]) for i in range(900)]; share = 100 * (sum(F(a[0], n[0]) for _, a, (n,) in long) / 900 - 1)
(d, c, top, bottom), = run(deviation(long, ratios=1)); need(F(top, bottom) == share and len(str(bottom)) > 5_000, 'a long line'); done += 1

# ---------------------------------------------------------------- Section 6, step 2.
def year(y, f): return [f(d) for d in range(1, 366 + (y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)))]
def rule6(name, years, wanted, **k): check(name, older(years, **k), [wanted])
y81 = year(1981, lambda d: 1100 if 154 <= d <= 161 else 1000 if 162 <= d <= 300 else 0); y82 = lambda t: year(1982, lambda d: 1 if t <= d <= 300 else 0)
rule6('6.3 155', [y81, y82(155)], [22, 155, 1, 0]); rule6('6.3 158', [y81, y82(158)], [22, 157, 1, 1]); rule6('6.3 161', [y81, y82(161)], [22, 155, 1, 0]); rule6('6.3 on', [y81, y82(158)], [22, 158, 1, 1], on=1); rule6('6.3 seven', [y81, y82(158)], [22, 157, 1, 1], seven=1)
rule6('6.4', [year(1981, lambda d: 9 if d < 50 else 0)], [18, 127, 0, 0], percent=95); rule6('6.5', [year(1981, lambda d: 0)], [18, 127, 1, 0])
for k in range(1, 6): rule6(f'a rise of day {k}', [year(1981, lambda d: 5 if d > 126 + k else 0)], [18, 126 + k, 1, 1], percent=0); rule6(f'without a bin, {k}', [year(1981, lambda d: 9 if d < 50 else d == 127 + k)], [18, 127 + k, 0, 1], percent=100, on=1)
rule6('a rise on the seventh day', [year(1981, lambda d: 5 if d > 132 else 0)], [18, 127, 1, 0], percent=0, on=1)
# 51 bins with 0 to 50 and the last with 51: with seven days a bin the order is that of the bins.
steps = year(1981, lambda d: (d - 1) // 7 if d <= 364 else 0)
for p, line, step in [(0, 18, 18), (50, 26, 25), (75, 39, 38), (69, 36, 35), (98, 50, 50), (99, 51, 51), (100, 51, 51)]:
    rule6(f'line {p}', [steps], [line, 7 * line + 1, 1, 0], percent=p, seven=1); rule6(f'step {p}', [steps], [step, 7 * step + 1, 1, 0], percent=p, seven=1, step=1)
rule6('eight days: the first day of the next bin counts', [year(1981, lambda d: 9 if d == 140 else 0)], [19, 134, 1, 0], percent=99); rule6('seven days', [year(1981, lambda d: 9 if d == 140 else 0)], [19, 134, 1, 0], percent=99, seven=1)
rule6('day 133 in bins 18 and 19', [year(1981, lambda d: 9 if d == 133 else 0)], [18, 127, 1, 0], percent=98); rule6('days 365 and 366 are in no bin', [year(1981, lambda d: 0)] * 3 + [year(1984, lambda d: 9 if d > 364 else 0)], [18, 127, 1, 0], percent=100)
rule6('without the season', [y81, year(1982, lambda d: 10 ** 12 if d == 200 else 0)], [22, 155, 1, 0], own=0, percent=95); rule6('with it', [y81, year(1982, lambda d: 10 ** 12 if d == 200 else 0)], [28, 199, 1, 1], percent=99)
rule6('the largest numbers', [year(1981 + y, lambda d: 10 ** 12) for y in range(120)], [18, 127, 1, 0], percent=100)
z = lambda y=1981: year(y, lambda d: 0)
for name, f, why in [('step 2', older([z()], step=2), 0), ('seven -1', older([z()], seven=-1), 0), ('on 2', older([z()], on=2), 0), ('own 2', older([z()], own=2), 0), ('a list that is too long', older([z()])[:-1], 0), ('one more', older([z()]) + [1], 0), ('no years', older([]), 1), ('121 years', older([z()], count=121), 1),
                     ('one year without the season', older([z()], own=0), 1), ('percent -1', older([z()], percent=-1), 2), ('percent 101', older([z()], percent=101), 2), ('364 days', older([z()[:-1]]), 3), ('366 days in 1981', older([z() + [0]]), 3), ('365 days in 1984', older([z()] * 4), 3), ('a list more', older([z()] * 2, count=1), 3),
                     ('rain -1', older([z()[:-1] + [-1]]), 4), ('rain above 10^12', older([[10 ** 12 + 1] + z()[1:]]), 4), ('years before percent', older([], percent=101), 1), ('percent before days', older([z()[:-1]], percent=101), 2), ('days before values', older([[-1] * 364]), 3)]: refused(name, f, why)

# ---------------------------------------------------------------- Section 6, step 1. In the tables that are made here a unit is a degree, or what is said.
F = fractions.Fraction
def rect(w, s, e, n): return [[(w, s), (e, s), (e, n), (w, n)]]
def rule7(name, parts, first, largest, **k):
    """The zone with both picks. The percent is that of its line."""
    table = k.get('table', RULE_BOXES)
    for pick, z in ((0, first), (1, largest)): check(f'{name}, pick {pick}', zone(parts, pick, **k), [[z, table[z - 1][4]]] if z else [('refused', 3)])
rule7('6.1 one', [rect(820, 265, 825, 269)], 1, 4, unit=10); rule7('6.1 two', [rect(7400, 2580, 7440, 2615)], 1, 2, unit=100); rule7('6.1 three', [rect(92, 11, 93, 12)], 0, 0, unit=1)
for z, (x, y) in enumerate([(75, 30), (70, 22), (79, 22), (90, 22), (78, 12)], 1): rule7(f'inside box {z}', [rect(x, y, x + 1, y + 1)], z, z, unit=1)
rule7('all of India', [rect(60, 5, 100, 40)], 1, 4, unit=1)
unit_boxes = [[0, 0, 1, 1, 10], [1, 0, 2, 1, 20], [2, 0, 3, 1, 30]]
ones = dict(unit=60, table=unit_boxes, table_unit=1)
rule7('a tie goes to the first', [rect(30, 0, 90, 60)], 1, 1, **ones); rule7('one unit more on the east', [rect(30, 0, 91, 60)], 1, 2, **ones); rule7('one unit more on the west', [rect(29, 0, 90, 60)], 1, 1, **ones)
rule7('a tie of the second and the third', [rect(40, 0, 180, 60)], 1, 2, **ones); rule7('the third by its height', [rect(50, 0, 110, 60), rect(120, 0, 180, 51)], 1, 3, **ones); rule7('the third as large as the second', [rect(50, 0, 110, 60), rect(120, 0, 180, 50)], 1, 2, **ones)
rule7('only a side in common', [rect(-60, 0, 0, 60)], 0, 0, **ones); rule7('only a side of the first', [rect(60, 0, 120, 60)], 2, 2, **ones); rule7('only a corner', [rect(180, 60, 240, 120)], 0, 0, **ones); rule7('only a side to the north', [rect(0, 60, 180, 70)], 0, 0, **ones)
rule7('an outline without area', [[[(0, 30), (180, 30)], [(20, 20)], []], []], 0, 0, **ones); rule7('there and back', [[[(0, 0), (90, 50), (0, 0)]]], 0, 0, **ones); rule7('no parts', [], 0, 0, **ones)
rule7('two parts that overlap count once', [rect(0, 0, 40, 60), rect(0, 0, 40, 60), rect(60, 0, 110, 60)], 1, 2, **ones)
rule7('parts that overlap in a corner', [rect(0, 0, 40, 60), rect(20, 0, 50, 60), rect(60, 0, 111, 60)], 1, 2, **ones); rule7('and as large as the second', [rect(0, 0, 40, 60), rect(20, 0, 50, 60), rect(60, 0, 110, 60)], 1, 1, **ones)
rule7('a hole', [rect(0, 0, 60, 60) + rect(10, 10, 50, 50), rect(60, 0, 94, 60)], 1, 2, **ones); rule7('the box lies in the hole', [rect(-60, -60, 120, 120) + rect(0, 0, 60, 60)], 2, 2, **ones)
rule7('a part in the hole of another', [rect(0, 0, 60, 60) + rect(10, 10, 50, 50), rect(20, 20, 40, 40), rect(60, 0, 100, 60)], 1, 1, **ones)
rule7('a triangle is as large as half its box', [[[(0, 0), (60, 0), (0, 60)]], rect(60, 0, 90, 60)], 1, 1, **ones); rule7('and a little smaller', [[[(0, 0), (60, 0), (0, 59)]], rect(60, 0, 90, 60)], 1, 2, **ones); rule7('and a little larger', [rect(0, 0, 30, 60), [[(60, 0), (120, 0), (61, 60), (60, 60)]]], 1, 2, **ones)
bow = [[(60, 0), (120, 60), (120, 0), (60, 60)]]     # two triangles that meet in the middle, half of the box
rule7('a ring that crosses itself', [rect(0, 0, 30, 60), bow], 1, 1, **ones); rule7('and one more', [rect(0, 0, 29, 60), bow], 1, 2, **ones)
rule7('an area far below that of a unit', [[[(59, 0), (61, 0), (60, 1)]]], 1, 1, **ones); rule7('and a sliver to the west', [[[(0, 0), (10 ** 16, 1), (10 ** 16, 0)]]], 1, 1, unit=10 ** 16, table=[[0, 0, 1, 1, 7]], table_unit=1)
rule7('a border of one of 10^16', [rect(10 ** 16 - 1, 0, 2 * 10 ** 16, 10 ** 16)], 1, 2, unit=10 ** 16, table=unit_boxes, table_unit=1); rule7('and none', [rect(10 ** 16, 0, 2 * 10 ** 16, 10 ** 16)], 2, 2, unit=10 ** 16, table=unit_boxes, table_unit=1)
rule7('two units', [rect(1, 0, 3, 2)], 1, 1, unit=2, table=[[3, 0, 6, 10 ** 3, 4], [6, 0, 9, 10 ** 3, 5]], table_unit=6); rule7('a finer table', [rect(1, 0, 3, 2)], 1, 2, unit=2, table=[[3, 0, 5, 10 ** 3, 4], [5, 0, 9, 10 ** 3, 5]], table_unit=6)
rule7('degrees and not square metres', [rect(0, 0, 1, 1), rect(1, 80, 2, 81)], 1, 1, unit=1, table=[[1, 80, 2, 81, 1], [0, 0, 1, 1, 2]], table_unit=1)
rule7('boxes that overlap', [rect(0, 0, 180, 60)], 1, 2, unit=60, table=[[0, 0, 1, 1, 0], [0, 0, 3, 1, 100], [1, 0, 3, 1, 50]], table_unit=1); rule7('the corners at the ends', [rect(-180, -90, 180, 90)], 1, 1, unit=1, table=[[-180, -90, 180, 90, 3]], table_unit=1)
# South of the equator and west of Greenwich, rings with more than four corners, and many parts.
south = dict(table=[[-1, -1, 1, 1, 7]], table_unit=1)
rule7('a little south of the equator', [rect(10, -505, 20, -501)], 1, 1, unit=1000, **south); rule7('south of it', [rect(10, -60, 20, -10)], 1, 1, unit=60, **south); rule7('south of the box', [rect(10, -90, 20, -60)], 0, 0, unit=60, **south)
rule7('boxes on both sides of the equator', [rect(0, -40, 60, 20)], 1, 2, unit=60, table=[[0, 0, 1, 1, 1], [0, -1, 1, 0, 2]], table_unit=1); rule7('boxes south of it', [rect(-60, -100, 0, -50)], 1, 2, unit=60, table=[[-1, -1, 0, 0, 1], [-1, -2, 0, -1, 2]], table_unit=1)
rule7('a square with a fifth corner', [rect(20, 0, 60, 60), [[(60, 0), (90, 0), (120, 0), (120, 60), (60, 60)]]], 1, 2, **ones)
rule7('a ring with 120 corners', [rect(20, 0, 60, 60), [[(60 + k, 0) for k in range(60)] + [(120, 0), (120, 60)] + [(119 - k, 60) for k in range(58)]]], 1, 2, **ones)
rule7('21 islands before the largest part', [rect(0, 0, 20, 60)] + [rect(60 + k, 0, 61 + k, 1) for k in range(20)] + [rect(90, 0, 120, 60)], 1, 2, **ones)
rule7('60 parts, one for each unit', [rect(20, 0, 60, 60)] + [rect(60 + k, 0, 61 + k, 60) for k in range(60)], 1, 2, **ones)
big = 2 ** 62 - 1
rule7('a box larger than the earth', [rect(0, 0, 1, 1)], 1, 1, unit=1, table=[[-big, -big, big, big, 3]], table_unit=1)
twenty = [[k, 0, k + 1, 1, k] for k in range(20)]
for k in range(20): rule7(f'box {k + 1} of 20', [rect(60 * k + 1, 0, 60 * k + 60, 60), rect(60 * k + 60, 0, 60 * k + 61, 60)], k + 1, k + 1, unit=60, table=twenty, table_unit=1)
# The shares against another way to find them: triangles without a common point, cut at the sides of a box one by one, and the area by the sum of the products of the corners.
def cut(poly, axis, at, sign):
    out = []
    for a, b in zip(poly, poly[1:] + poly[:1]):
        i, j = sign * (a[axis] - at) >= 0, sign * (b[axis] - at) >= 0
        if i: out.append(a)
        if i != j: t = (at - a[axis]) / (b[axis] - a[axis]); out.append(tuple(p + t * (q - p) for p, q in zip(a, b)))
    return out
def clipped(poly, l):
    for axis, at, sign in ((0, l[0], 1), (1, l[1], 1), (0, l[2], -1), (1, l[3], -1)): poly = cut(poly, axis, at, sign)
    return abs(sum(a[0] * b[1] - b[0] * a[1] for a, b in zip(poly, poly[1:] + poly[:1]))) / 2
rng = random.Random(1); seen = set()
for n in range(150):
    u, v = rng.choice([(7, 3), (10, 10), (2 ** 40 + 1, 10 ** 15)]); span = 6
    parts = [[[(rng.randint(i * u, (i + 1) * u), rng.randint(0, span * u)) for _ in range(3)]] for i in range(span) if rng.random() < 0.7]; table = []
    for _ in range(rng.randint(1, 6)):
        w, e = sorted(rng.sample(range(-v, span * v + v) if v < 100 else [rng.randint(-v, 7 * v) for _ in range(9)], 2)); s, t = sorted(rng.sample(range(-v, span * v + v) if v < 100 else [rng.randint(-v, 7 * v) for _ in range(9)], 2)); table.append([w, s, e, t, rng.randint(0, 100)])
    if n % 4 == 0: table.append(table[0][:4] + [0])
    if n % 4 == 1: table.insert(0, [-v, -v, 0, 0, 0])
    # Two of three are moved to the south, over the equator and all of it, and to the west. Every second one has a corner in the middle of each side.
    down, left = [(0, 0), (3, 2), (20, 30)][n % 3]; parts = [[[(x - left * u, y - down * u) for x, y in p[0]]] for p in parts]; table = [[l[0] - left * v, l[1] - down * v, l[2] - left * v, l[3] - down * v, l[4]] for l in table]
    if n % 2: u *= 2; parts = [[[c for a, b in zip(p[0], p[0][1:] + p[0][:1]) for c in ((2 * a[0], 2 * a[1]), (a[0] + b[0], a[1] + b[1]))]] for p in parts]
    shares = [sum(clipped([(F(x, u), F(y, u)) for x, y in p[0]], [F(z, v) for z in l[:4]]) for p in parts) for l in table]
    first = next((k for k, a in enumerate(shares, 1) if a > 0), 0); most = shares.index(max(shares)) + 1 if first else 0; seen.add((bool(first), first == most)); rule7(f'triangles {n}', parts, first, most, unit=u, table=table, table_unit=v)
need(seen == {(True, True), (True, False), (False, True)}, 'the triangles are all of one kind')
# Rings that cross themselves and parts with many rings, all within a hundredth of a degree too: the unit is 1/120 of a degree and then 1/600,000.
bars = lambda n: rect(0, 0, 120, 120) + [ring for k in range(n) for ring in rect(10 * k + 1, 2, 10 * k + 9, 118)]
for unit in (120, 600_000):
    two = dict(unit=unit, table=[[0, 0, 120, 120, 10], [120, 0, 240, 120, 20]], table_unit=unit)
    for n in range(1, 13):
        left = 120 * 120 - n * 8 * 116     # the second box has a part as wide, but for one unit of the area
        rule7(f'{n} holes in one part, less', [bars(n), [[(120, 0), (240, 0), (240, F(left, 120).__ceil__()), (120, F(left, 120).__ceil__())]]], 1, 2 if left % 120 else 1, **two)
        rule7(f'{n} holes in one part, more', [bars(n), rect(120, 0, 240, left // 120 - 1)], 1, 1, **two)
    # The two triangles of the ring have 118 * 60 / 2 each, 7,080 in all. A program that does not cut at the crossing finds the width of the middle of the whole slab.
    crossed = [[(0, 0), (120, 118), (120, 0), (0, 118)]]
    rule7('a ring that crosses itself and more', [crossed, rect(120, 0, 179, 120)], 1, 1, **two); rule7('as much', [crossed, rect(120, 0, 179, 120), rect(179, 0, 180, 0)], 1, 1, **two)
    rule7('and a little less', [crossed, [[(120, 0), (179, 0), (180, 120), (120, 120)]]], 1, 2, **two)
rule7('two parts of which one crosses itself', [[[(10, 5), (1, 4), (8, 0), (2, 1)]], [[(6, 12), (4, 3), (7, 9), (0, 5)]]], 1, 2, unit=5000, table=[[0, 0, 3, 11, 10], [3, 0, 12, 3, 20]], table_unit=5000)
rule7('a part far away before the one in the box', [rect(600, 600, 660, 660), rect(0, 0, 60, 60)], 1, 1, **ones); rule7('a box over the outline by one unit', [rect(0, 0, 60, 60)], 0, 0, unit=60, table=[[0, 1, 1, 2, 10]], table_unit=1)
square = [rect(0, 0, 60, 60)]; one_box = lambda *l, **k: zone(square, **{**ones, 'table': [list(l)], **k})
for name, f, why in [('pick 2', one_box(0, 0, 1, 1, 5, largest=2), 0), ('pick -1', one_box(0, 0, 1, 1, 5, largest=-1), 0), ('unit 0', one_box(0, 0, 1, 1, 5, unit=0), 0), ('a unit above 10^16', one_box(0, 0, 1, 1, 5, unit=10 ** 16 + 1), 0), ('table unit 0', one_box(0, 0, 1, 1, 5, table_unit=0), 0),
                     ('a table unit above 10^16', one_box(0, 0, 1, 1, 5, table_unit=10 ** 16 + 1), 0), ('-1 boxes', one_box(0, 0, 1, 1, 5, lines=-1), 0), ('very many boxes', one_box(0, 0, 1, 1, 5, lines=2 ** 62), 0), ('a box too many', one_box(0, 0, 1, 1, 5, lines=2), 0), ('one more', one_box(0, 0, 1, 1, 5) + [0], 0),
                     ('one too few', one_box(0, 0, 1, 1, 5)[:-1], 0), ('five numbers', [61, 0, 1, 1, 0], 0), ('-1 parts', one_box(0, 0, 1, 1, 5)[:5] + [-1], 0), ('no boxes', zone(square, **{**ones, 'table': []}), 2), ('21 boxes', zone(square, **{**ones, 'table': [[0, 0, 1, 1, 5]] * 21}), 2),
                     ('west is east', one_box(1, 0, 1, 1, 5), 2), ('west behind east', one_box(1, 0, 0, 1, 5), 2), ('south is north', one_box(0, 1, 1, 1, 5), 2), ('south behind north', one_box(0, 1, 1, 0, 5), 2), ('percent -1', one_box(0, 0, 1, 1, -1), 2), ('percent 101', one_box(0, 0, 1, 1, 101), 2),
                     ('west beyond 63 bits', one_box(2 ** 62, 0, 1, 1, 5), 2), ('south beyond 63 bits', one_box(0, -2 ** 63, 1, 1, 5), 2), ('north beyond 63 bits', one_box(0, 0, 1, 2 ** 62, 5), 2), ('east beyond 63 bits', one_box(0, 0, 2 ** 63 - 1, 1, 5), 2), ('the last box', zone(square, **{**ones, 'table': twenty[:19] + [[0, 0, 1, 1, 101]]}), 2),
                     ('table before zone', one_box(5, 0, 6, 1, 101), 2), ('zone', one_box(5, 0, 6, 1, 5), 3), ('fit before corner', zone([[[(181, 0)]]], unit=1) + [0], 0)]: refused(name, f, why)
for p in ((-181, 0), (181, 0), (0, -91), (0, 91)): refused(f'corner {p}', zone([rect(75, 30, 76, 31), [[p]]], unit=1), 1); refused(f'corner {p} before the table', zone([[[p]]], unit=1, table=[]), 1); refused(f'corner {p} before no zone', zone([[[p]]], unit=1), 1)
check('percent 0', one_box(0, 0, 1, 1, 0), [[1, 0]]); check('percent 100', one_box(0, 0, 1, 1, 100), [[1, 100]])
print(f'{done} examples')
