"""Every worked example of rule_1.md and rule_2.md, numbers that stand in their text, and
limits and refusals that the examples leave out. Prints what differs, and a count."""
import random
import sys
from datetime import date
from fractions import Fraction as F
from math import isqrt

import rule_1 as one
import rule_2 as two

M = one.M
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
    except one.Refused as e:
        return str(e)
    return 'accepted'


def in_order(function, good, *steps):
    """steps: (reason, faults). Each fault alone gives its reason, and with a fault of each
    later reason too the earlier one is given."""
    name = function.__name__
    check('own', f'{name}: the good input', why(function, **good), 'accepted')
    for i, (reason, faults) in enumerate(steps):
        for fault in faults:
            check('own', f'{name}: {reason}, {list(fault)}', why(function, **{**good, **fault}), reason)
        for later, others in steps[i + 1:]:
            if not set(faults[0]) & set(others[0]):
                check('own', f'{name}: {reason} before {later}',
                      why(function, **{**good, **others[0], **faults[0]}), reason)


def day(y, m, d):
    return one.day_number(date(y, m, d))


def time(y, m, d):
    return day(y, m, d) * 86_400


# ================================================================ rule 1, section 2

T = 10**10


def ring(*corners, unit=T):
    return [(int(F(x) * unit), int(F(y) * unit)) for x, y in corners]


def box(west, south, east, north, unit=T):
    return ring((west, south), (east, south), (east, north), (west, north), unit=unit)


def ask(sheds, *points, t=T):
    """sheds: each a list of rings, which are one part."""
    return one.tehsil([[rings] for rings in sheds], t, ring(*points))


A = [box(0, 0, 100, 100)]
B = [box(102, 0, 200, 100)]
points = (101, 50), (100, 50), (50, 50), (101, 100), (101, '100.5'), (300, 50)
check('example', '2.1', ask([A, B], *points), [2, 1, 1, 2, 0, 0])
check('example', '2.1, t = 0', ask([A, B], *points, t=0), [0, 1, 1, 0, 0, 0])
east = [[(x + (x == 102 * T), y) for x, y in B[0]]]
check('example', '2.2, one unit', one.tehsil([[A], [east]], T, ring((101, 50))), [0])
check('own', '2.2, one unit less', one.tehsil([[A], [[[(x - (x == 102 * T), y) for x, y in B[0]]]]], T, ring((101, 50))), [2])
check('example', '2.2, 103', ask([A, [box(103, 0, 200, 100)]], ('101.5', 50)), [0])


def slanted(h):
    return [[ring((0, 0), (100, 0), (100, 100))], [ring((0, h), (100, 100 + h), (0, 100 + h))]]


check('example', '2.3, h = 4', ask(slanted(4), (50, 52)), [2])
check('example', '2.3, h = 5', ask(slanted(5), (50, '52.5')), [0])
check('own', '2.3, just above 4', ask(slanted(4 + F(1, T)), (50, 52)), [0])
notch = [[ring((0, 0), (20, 0), (20, 15), (10, 5), (0, 15))]]
check('example', '2.4', ask(notch, (10, 5), (10, '5.5'), (10, 6), (10, '6.5')), [1, 2, 2, 0])
check('text', '2.4, just above 6', ask(notch, (10, 6 + F(1, T))), [0])
check('own', '2.4, beside the middle', ask(notch, ('9.5', 6), ('8.9', '6.15'), ('8.9', '6.1')), [2, 0, 1])


def holed(side):
    return [[box(0, 0, 10, 10), box(4, 4, 4 + side, 4 + side)]]


check('example', '2.5, side 2', ask(holed(2), (5, 5)), [2])
check('example', '2.5, side 3', ask(holed(3), ('5.5', '5.5'), ('4.01', '4.01'), (4, 5)), [0, 0, 1])
check('own', 'the hole, just above 2', ask(holed(2 + F(1, T)), (5, 5)), [0])
check('own', 'a part in the hole', one.tehsil([[[box(0, 0, 10, 10), box(2, 2, 8, 8)], [box(4, 4, 6, 6)]]], 0,
                                              ring((5, 5), (3, 5), (1, 5))), [1, 0, 1])
check('own', 'the same ring in two watersheds is land', ask([A, A], (50, 50)), [1])
check('own', 'the same ring twice in one part is only its edge', ask([A + A], (50, 50), (0, 50)), [0, 1])
check('own', 'two rings of one part that overlap', ask([[box(0, 0, 10, 10), box(5, 0, 15, 10)]], (7, 5), (2, 5), (12, 5)), [0, 1, 1])
check('own', 'a ring that crosses itself', ask([[ring((0, 0), (10, 10), (10, 0), (0, 10))]], (1, 5), (9, 5), (5, 1), (5, 5), t=0), [1, 1, 0, 1])
check('own', 'a ring without area', ask([[ring((0, 0), (9, 0), (3, 0))]], (5, 0), (0, 0), (10, 0), (5, 1)), [1, 1, 0, 0])
check('own', 'a ring of one place three times', ask([[ring((0, 0), (0, 0), (0, 0))]], (0, 0), (1, 0), t=0), [1, 0])
check('own', 'a ring with its first corner again', ask([[box(0, 0, 9, 9) + ring((0, 0))]], (4, 4), (0, 4), (-4, 4)), [1, 1, 0])
check('own', 'a ray through corners', ask([[ring((0, 0), (10, 5), (0, 10), (-10, 5))]], (-5, 5), (-20, 5), (-20, 10), (-20, 0), t=0), [1, 0, 0, 0])
check('own', 'a gap on both sides of the date line', one.tehsil(
    [[[box(179, 0, 180, 1, 10**15)]], [[box(-180, 0, -179, 1, 10**15)]]], 10**12, [(180 * 10**15, 5 * 10**14), (-179 * 10**15 + 1, 0)]), [1, 0])
check('own', 'a square that has no whole corners', one.tehsil([[[box(-9, -9, 0, 9, 1)]], [[box(3, -9, 9, 9, 1)]]], 1, [(1, 0), (2, 0)]), [0, 0])
check('own', 'and one that does not fit', one.tehsil([[[box(-9, -9, 0, 9, 1)]], [[box(2, -9, 9, 9, 1)]]], 1, [(1, 0)]), [2])
check('own', 'no point', ask([A]), [])
check('own', 'land in one watershed closes the gap of another', ask([A, B, [box(101, 101, 101, 101)]], (101, '100.5')), [2])
in_order(one.tehsil, dict(watersheds=[[A]], t=T, points=[(0, 0)]),
         ('Width', [dict(t=-1), dict(t=10**12 + 1), dict(t=M)]), ('Empty', [dict(watersheds=[])]),
         ('Shape', [dict(watersheds=[[A], []]), dict(watersheds=[[[]]]), dict(watersheds=[[[A[0][:2]]]])]),
         ('Corner', [dict(watersheds=[[[A[0] + [(180 * 10**15 + 1, 0)]]]]), dict(watersheds=[[[A[0] + [(0, -90 * 10**15 - 1)]]]])]),
         ('Point', [dict(points=[(0, 0), (-180 * 10**15 - 1, 0)]), dict(points=[(0, 90 * 10**15 + 1)])]))
check('own', 'Shape before Corner in one list', why(one.tehsil, [[[A[0] + [(0, 10**18)]]], []], T, []), 'Shape')
check('own', 'the limits are accepted', one.tehsil([[[box(-180, -90, 180, 90, 10**15)]]], 10**12, [(180 * 10**15, -90 * 10**15)]), [1])

# Two other ways to the same answer, on made-up outlines. A square that is found by trial must
# make the point outside. With sides along the axes only, the free squares can be pushed to
# places between the sides of the land, so all of them can be tried, and both ways must agree.
# The answer must also stay the same when x and y are exchanged, or an axis is turned round.
r = random.Random(7)


def is_free(cx, cy, t, edges):
    """Whether an edge has no point in the square, by cutting the edge at the four sides."""
    for (x1, y1), (x2, y2) in edges:
        begin, end = F(0), F(1)
        for d, room_low, room_high in ((x2 - x1, cx - t - x1, cx + t - x1), (y2 - y1, cy - t - y1, cy + t - y1)):
            if d == 0:
                if not room_low <= 0 <= room_high:
                    begin, end = 1, 0
            else:
                a, b = sorted((F(room_low) / d, F(room_high) / d))
                begin, end = max(begin, a), min(end, b)
        if begin <= end:
            return False
    return True


agree = lost = symmetric = asked = 0
for trial in range(100):
    straight = trial % 2 == 0
    t = r.choice([1, 2, 3])
    some = lambda: r.randint(0, 12)  # noqa: E731
    sheds = [[[box(some(), some(), some(), some(), 1) if straight else [(some(), some()) for _ in range(r.randint(3, 5))]
               for _ in range(r.choice([1, 1, 2]))]] for _ in range(r.randint(1, 3))]
    edges = [e for shed in sheds for part in shed for a_ring in part for e in one.edges_of(a_ring)]
    places = [(some(), some()) for _ in range(4)]
    answer = one.tehsil(sheds, t, places)
    # Between any two limits of the centres next to each other one try is enough.
    tries = [sorted({v + s for e in edges for v in (e[0][axis], e[1][axis]) for s in (-t, t)}) for axis in (0, 1)]
    for (px, py), got in zip(places, answer):
        if got == 1:
            continue
        asked += straight
        xs, ys = (sorted({p - t, p + t} | {v for v in limits if p - t < v < p + t}) for p, limits in ((px, tries[0]), (py, tries[1])))
        found = any(is_free(F(a + b, 2), F(c + d, 2), t, edges) for a, b in zip(xs, xs[1:]) for c, d in zip(ys, ys[1:]))
        agree += straight and found == (got == 0)
        lost += found and got == 2
    for change in (lambda x, y: (y, x), lambda x, y: (-x, y), lambda x, y: (x, -y), lambda x, y: (x + 5, y - 7)):
        turned = [[[[change(*c) for c in a_ring] for a_ring in part] for part in shed] for shed in sheds]
        symmetric += one.tehsil(turned, t, [change(*p) for p in places]) == answer
check('own', 'all squares tried, sides along the axes', agree, asked)
check('own', 'no free square is overlooked', lost, 0)
check('own', 'exchanged, turned round and moved', symmetric, 400)

# ================================================================ rule 1, section 3
RECORDS = [(5, 1, 100, 8, 50), (5, 1, 200, 6, 40), (5, 1, 200, 7, 30), (5, 1, 200, 7, 30), (5, 1, M, 9, 90),
           (6, 1, M, M, 10), (6, 1, M, 5, 1), (6, 0, 300, 9, 20), (0, 1, 1, 1, 1), (0, 1, 2, 1, 1)]


def kept(records, cut, blank):
    got = one.farms(records, cut, blank)
    return [i for i, k in enumerate(got['kept'], 1) if k], got['twice'], got['left_out']


check('example', '3.1', kept(RECORDS, 1, 'drop'), ([3, 7], 2, 2))
check('example', '3.2', kept(RECORDS, 0, 'drop'), ([3, 8], 2, 2))
check('example', '3.3', kept(RECORDS, 1, 'one'), ([3, 7, 10], 3, 0))
check('example', '3.4', one.farms([], 1, 'drop'), {'kept': [], 'twice': 0, 'left_out': 0})
check('own', '3, the area settles', kept([(1, 1, 5, 5, M), (1, 1, 5, 5, 0), (1, 1, 5, 5, 3)], 1, 'drop'), ([3], 1, 0))
check('own', '3, a missing time after a time below 0', kept([(1, 1, M, 9, 9), (1, 1, -10**12, M, M)], 1, 'drop'), ([2], 1, 0))
check('own', '3, all missing', kept([(1, 1, M, M, M), (1, 1, M, M, M)], 1, 'drop'), ([1], 1, 0))
check('own', '3, outside and without a number', kept([(0, 0, 1, 1, 1), (0, 1, 1, 1, 1)], 1, 'drop'), ([], 0, 1))
check('own', '3, one record outside', kept([(1, 0, 1, 1, 1), (1, 1, 0, 1, 1)], 1, 'drop'), ([2], 0, 0))
good = (1, 1, 1, 1, 1)


def records_with(i, v):
    return dict(records=[good, good[:i] + (v,) + good[i + 1:]])


in_order(one.farms, dict(records=[good, (10**9, 0, 10**12, 10**18, 10**18), (0, 0, -10**12, 0, 0)], cut=0, blank='drop'),
         ('Farm', [records_with(0, -1), records_with(0, 10**9 + 1), records_with(0, M)]),
         ('Inside', [records_with(1, 2), records_with(1, -1)]),
         ('Value', [records_with(2, 10**12 + 1), records_with(2, -10**12 - 1), records_with(3, -1), records_with(3, 10**18 + 1),
                    records_with(4, -1), records_with(4, 10**18 + 1)]))
bad = [(1, 1, 10**13, 1, 1), (1, 3, 1, 1, 1), (-1, 1, 1, 1, 1)]
check('own', '3, order over the whole input', [why(one.farms, bad[:n], 1, 'drop') for n in (1, 2, 3)], ['Value', 'Inside', 'Farm'])
check('own', '3, a wrong record outside is refused too', why(one.farms, [(1, 0, 1, -5, 1)], 1, 'drop'), 'Value')

# ================================================================ rule 1, section 4
year = one.crop_year
check('text', '4, days of 1 July', [one.JULY[y] for y in (1970, 2018, 2019, 2020, 2021)], [181, 17_713, 18_078, 18_444, 18_809])
check('text', '4, beginnings', [one.begin_of(y, 0) for y in (2019, 2020)], [1_561_939_200, 1_593_561_600])
check('text', '4, limits', [time(1900, 1, 1), time(2100, 1, 1) - 1], [one.FIRST_TIME, one.LAST_TIME])
B19, B20 = one.begin_of(2019, 0), one.begin_of(2020, 0)
check('example', '4.1', year(time(2019, 7, 5), time(2019, 11, 1), 0), (2019, 10_281_600))
check('example', '4.2', year(B20 - 30 * 86_400, B20 + 30 * 86_400, 0), (2019, 2_592_000))
check('example', '4.2, one more', year(B20 - 30 * 86_400, B20 + 30 * 86_400 + 1, 0), (2020, 2_592_001))
check('example', '4.3', year(one.begin_of(2018, 0), one.begin_of(2021, 0), 0), (2019, 31_622_400))
check('example', '4.4', [year(B19 - 1, B19, 0), year(B19, B19 + 1, 0)], [(2018, 1), (2019, 1)])
check('example', '4.5', [year(1_561_919_400, 1_561_919_401, s) for s in (0, 19_800)], [(2018, 1), (2019, 1)])
check('example', '4.6', year(B19, B19, 0), None)
check('own', '4, end before start', year(B19 + 1, B19, 0), None)
check('own', '4, equal full years', year(one.begin_of(2016, 0), one.begin_of(2019, 0), 0), (2016, 365 * 86_400))
check('own', '4, all of it', year(one.FIRST_TIME, one.LAST_TIME, 0), (1903, 366 * 86_400))
check('own', '4, the first second', year(one.FIRST_TIME, one.FIRST_TIME + 1, -50_400), (1899, 1))
check('own', '4, the last second', year(one.LAST_TIME - 1, one.LAST_TIME, 50_400), (2099, 1))
check('own', '4, a clock behind UTC', [year(B19 + d, B19 + d + 1, -50_400) for d in (50_399, 50_400)], [(2018, 1), (2019, 1)])
in_order(one.crop_year, dict(start=one.FIRST_TIME, end=one.LAST_TIME, shift=50_400),
         ('Time', [dict(start=one.FIRST_TIME - 1), dict(start=one.LAST_TIME + 1), dict(end=one.LAST_TIME + 1), dict(end=M)]),
         ('Shift', [dict(shift=50_401), dict(shift=-50_401), dict(shift=M)]))

# ================================================================ rule 1, section 5
E16 = 10**16


def crop(start, end, c1=1, s1=M, farm=7, c2=0, c3=0, s2=M, s3=M):
    return (farm, start, end, c1, c2, c3, s1, s2, s3)


rice = crop(time(2019, 7, 5), time(2019, 11, 1), 1, 95 * E16)
nuts = crop(time(2019, 12, 1), time(2020, 4, 5), 2, 40 * E16, c2=1, s2=30 * E16)
check('example', '5.1 long', one.crops([rice, nuts], 0, 'long'),
      [(7, 2019, 2, 2, 1, 0, 40 * E16, 30 * E16, M, 18_231, 18_357, 10_886_400, 2)])
check('example', '5.1 sure', one.crops([rice, nuts], 0, 'sure'), [(7, 2019, 1, 1, 0, 0, 95 * E16, M, M, 18_082, 18_201, 10_281_600, 2)])
ties = [crop(B19 + a, B19 + a + n, s1=s) for a, n, s in
        ((50, 100, M), (50, 100, 5), (40, 100, 5), (40, 100, 5), (0, 99, 9))]


def taken(predictions, first, shift=0):
    return [line[:3] for line in one.crops(predictions, shift, first)]


check('example', '5.2', taken(ties, 'long'), [(7, 2019, 3)])
check('own', '5.2 sure', [taken(ties, 'sure'), taken(ties[:4], 'sure')], [[(7, 2019, 5)], [(7, 2019, 3)]])
check('example', '5.3', taken([crop(B19 + 50, B19 + 150), crop(B19 + 40, B19 + 140)], 'long'), [(7, 2019, 2)])
check('own', '5.3 sure', taken([crop(B19 + 50, B19 + 150), crop(B19 + 40, B19 + 140), crop(B19, B19 + 9, s1=0)], 'sure'), [(7, 2019, 3)])
check('own', '5, equal s1, the overlap settles', taken([crop(B19, B19 + 9, s1=3), crop(B19 + 5, B19 + 15, s1=3)], 'sure'), [(7, 2019, 2)])
check('example', '5.4', one.crops([crop(B19, B19 + 9, c1=0, c2=3), crop(B19, B19), crop(B19, B19 + 9, farm=0)], 0, 'long'), [])
check('example', '5.5', taken([crop(B20, B20 + 9, farm=8), crop(one.begin_of(2021, 0), one.begin_of(2021, 0) + 9),
                               crop(B20, B20 + 9)], 'long'), [(7, 2020, 3), (7, 2021, 2), (8, 2020, 1)])
check('text', '5, the overlap counts', taken([crop(B19 - 140 * 86_400, B19 + 160 * 86_400), crop(B19, B19 + 170 * 86_400)], 'long'), [(7, 2019, 2)])
check('own', '5, a day of the local clock', [one.crops([crop(1_561_919_400, 1_561_919_400 + n)], 19_800, 'long')[0][9:]
                                             for n in (86_399, 86_400)], [(18_078, 18_078, 86_399, 1), (18_078, 18_079, 86_400, 1)])
check('own', '5, a day before 1970', one.crops([crop(-1, 1)], 0, 'long')[0][9:11], (-1, 0))
check('own', '5, no prediction', one.crops([], 0, 'sure'), [])
check('own', '5, unusable ones are not counted', one.crops([crop(B19, B19 + 9), crop(B19, B19 + 99, c1=0)], 0, 'long')[0][-1], 1)


def predictions_with(i, v):
    return dict(predictions=[rice, rice[:i] + (v,) + rice[i + 1:]])


in_order(one.crops, dict(predictions=[rice, (10**9, one.LAST_TIME, one.FIRST_TIME, 10**9, 0, 0, 10**18, 0, 0)], shift=0, first='long'),
         ('Shift', [dict(shift=50_401), dict(shift=M)]), ('Farm', [predictions_with(0, -1), predictions_with(0, 10**9 + 1)]),
         ('Time', [predictions_with(1, one.FIRST_TIME - 1), predictions_with(2, one.LAST_TIME + 1), predictions_with(1, M)]),
         ('Crop', [predictions_with(i, v) for i in (3, 4, 5) for v in (-1, 10**9 + 1, M)]),
         ('Sure', [predictions_with(i, v) for i in (6, 7, 8) for v in (-1, 10**18 + 1)]))
check('own', '5, order over the whole input', why(one.crops, [crop(B19, 0, s1=-1), crop(0, 9, c1=-1), crop(M, 0), crop(0, 0, farm=-1)], 0, 'long'), 'Farm')
check('own', '5, order over the whole input', why(one.crops, [crop(B19, 0, s1=-1), crop(0, 9, c1=-1), crop(M, 0)], 0, 'long'), 'Time')
check('own', '5, order over the whole input', why(one.crops, [crop(B19, 0, s1=-1), crop(0, 9, c1=-1)], 0, 'long'), 'Crop')
check('text', '5, one that is not usable is refused too', why(one.crops, [crop(0, 0, farm=0, c1=0, s1=-1)], 0, 'long'), 'Sure')

# ================================================================ rule 1, section 6
got = one.windows(day(2017, 7, 1), day(2026, 6, 30))
check('example', '6.1', (len(got['windows']), got['windows'][:2], one.date_of(got['reached']), len(got['dates'])),
      (9, [(17_348, 17_712, 2017), (17_712, 18_076, 2018)], date(2026, 6, 20), 235))
check('text', '6, the ninth window', day(2025, 7, 1) - got['windows'][8][0], 10)
check('text', '6, the published series', [len([d for d in got['dates'] if d <= day(2025, 6, 21)]), day(2025, 6, 21) in got['dates']], [209, True])
check('text', '6, all dates 14 days apart', {b - a for a, b in zip(got['dates'], got['dates'][1:])}, {14})
check('example', '6.2', one.windows(100, 464), {'windows': [(100, 464, 1970)], 'reached': 464, 'dates': list(range(100, 465, 14))})
check('example', '6.2, one day less', one.windows(100, 463), {'windows': [], 'reached': 100, 'dates': []})
check('text', '6, last before first', one.windows(100, 99), {'windows': [], 'reached': 100, 'dates': []})
check('own', '6, two windows in one calendar year', one.windows(day(2018, 1, 1), day(2018, 1, 1) + 728)['windows'],
      [(17_532, 17_896, 2018), (17_896, 18_260, 2018)])
check('own', '6, the last day', one.windows(47_481 - 364, 47_481)['windows'], [(47_117, 47_481, 2099)])
check('text', '6, limits', [day(1900, 1, 1), day(2099, 12, 31)], [-25_567, 47_481])
in_order(one.windows, dict(first=-25_567, last=47_481),
         ('Day', [dict(first=-25_568), dict(first=47_482), dict(last=47_482), dict(last=-25_568), dict(last=M)]))

# ================================================================ rule 2, section 1
check('text', '1, R', [two.R(5, 2), two.R(-5, 2), two.R(F(7, 2), 2), two.R(4, 3)], [3, -2, 2, 1])
check('text', '1, days', [two.days_of_months(y) for y in (2019, 2018, 1999, 1900)],
      [[31, 31, 30, 31, 30, 31, 31, feb, 31, 30, 31, 30] for feb in (29, 28, 29, 28)])
check('own', '1, 2098', sum(two.days_of_months(2098)), 365)

# ================================================================ rule 2, section 2
MAPS = [[[-9_999_000_000, 5, M, -1], [7, M, M, 8]], [[2, 3, M, 4], [6, 6, M, 6]]]


def maps(low, by, given=MAPS):
    return one_answer(two.one_map(given, len(given[0]), len(given[0][0]), low, by))


def one_answer(got):
    return got['value'], got['place']


check('example', '2.1', maps('mark', 'band'), ([[2, 5, M, -1], [7, 6, M, 8]], [[2, 1, 0, 1], [1, 2, 0, 1]]))
check('example', '2.2', maps('zero', 'band'), ([[2, 5, M, 4], [7, 6, M, 8]], [[2, 1, 0, 2], [1, 2, 0, 1]]))
check('example', '2.3', maps('zero', 'pixel'), ([[M, 5, M, M], [7, M, M, 8]], [[0, 1, 0, 0], [1, 0, 0, 1]]))
check('own', '2, mark and pixel', maps('mark', 'pixel'), ([[M, 5, M, -1], [7, M, M, 8]], [[0, 1, 0, 1], [1, 0, 0, 1]]))
check('own', '2, limits of low', [maps(low, 'band', [[[-9_999_000_001, -9_999_000_000, -9_998_999_999, -1, 0]]])[1] for low in ('mark', 'zero')],
      [[[0, 0, 1, 1, 1]], [[0, 0, 0, 0, 1]]])
check('own', '2, the third map', maps('zero', 'pixel', [[[M], [M]], [[-1], [-1]], [[M], [0]], [[1], [1]]]), ([[M], [0]], [[0], [3]]))
in_order(two.one_map, dict(maps=[[[10**12, -10**12]]] * 100, B=1, P=2, low='zero', by='band'),
         ('Size', [dict(maps=[]), dict(B=0), dict(B=101), dict(P=0), dict(P=10**8 + 1), dict(maps=[[[1, 1]]] * 101)]),
         ('Map', [dict(maps=[[[1, 1]], [[1]]]), dict(maps=[[[1, 1]] * 2]), dict(P=10**8)]),
         ('Value', [dict(maps=[[[10**12 + 1, 0]]]), dict(maps=[[[0, 0]], [[0, -10**12 - 1]]])]))
check('own', '2, Size before Value', why(two.one_map, [[[10**13]]], 1, 0, 'zero', 'band'), 'Size')
check('own', '2, Map before Value', why(two.one_map, [[[10**13]], [[]]], 1, 1, 'zero', 'band'), 'Map')

# ================================================================ rule 2, section 3


def table_entry(m):
    """The formula in units of 10^-10 mm. sin and cos are 0, 1/2, 1 or half the root of 3."""
    ninety = [(0, 0), (1, 0), (0, 1), (2, 0), (0, 1), (1, 0), (0, 0)]      # of sin: halves, half roots of 3
    halves, roots = (ninety[m % 12] if m % 12 <= 6 else tuple(-v for v in ninety[m % 12 - 6]))
    c = (m + 3) % 12
    c_halves, c_roots = (ninety[c] if c <= 6 else tuple(-v for v in ninety[c - 6]))
    whole = 6_500_000_000 - F('819421836.584') * halves / 2 - 4_700_000_000 * F(c_halves, 2)
    root = -F('819421836.584') * F(roots, 2) - 4_700_000_000 * F(c_roots, 2)
    low, high = (F(isqrt(3 * 10**60) + up, 10**30) for up in (0, 1))
    ends = {two.R(whole + root * s, 1) for s in (low, high)}
    return ends.pop() if len(ends) == 1 else 'not settled'


check('text', '3, the table is the formula', {m: table_entry(m) for m in range(1, 13)}, two.K_OF)
got = two.corrected(2019, [10_000] * 12, 10_000, 'skip')
check('example', '3.1', (got['months'], got['year'], got['count']),
      ([20_980, 19_560, 17_319, 14_860, 12_839, 11_800, 12_020, 13_440, 15_681, 18_140, 20_161, 21_200], 6_041_620, 12))
check('text', '3.1, two parts', two.R(sum(two.K_OF[m] * d for m, d in zip(two.MONTHS, two.days_of_months(2019))), 10**6), 2_381_620)
december = [M] * 5 + [10_000] + [M] * 6
for gaps, expected in (('skip', 365_800), ('scale', 4_318_800), ('empty', M)):
    got = two.corrected(2019, december, 10_000, gaps)
    check('example', f'3.2 {gaps}', (got['months'], got['year'], got['count']), ([M] * 5 + [11_800] + [M] * 6, expected, 1))
got = two.corrected(2019, [M] * 5 + [0] + [M] * 6, 25, 'skip')
check('example', '3.3', (got['W'][5], got['months'][5]), (45 * 10**9, 5))
aet = [100 * i for i in range(12)]
got = two.corrected(2018, aet, 0, 'empty')
check('example', '3.4, 0', (got['months'], got['year'], got['count']),
      (aet, sum(a * d for a, d in zip(aet, [31, 31, 30, 31, 30, 31, 31, 28, 31, 30, 31, 30])), 12))
for gaps in ('skip', 'scale', 'empty'):
    got = two.corrected(2018, aet, M, gaps)
    check('example', '3.4, missing', (got['months'], got['year'], got['count']), ([M] * 12, M, 0))
got = two.corrected(2018, [1, 2] + [M] * 10, 0, 'scale')
check('own', '3, scale, 365 days', (got['W_year'], got['year']), (F(3 * 31 * 365 * 10**10, 62), 548))
check('own', '3, the largest', two.corrected(2019, [10**6] * 12, 30_000, 'skip')['W_year'] <= 2 * 10**19, True)


def twelve(v, rest=1):
    return [rest] * 11 + [v]


in_order(two.corrected, dict(year=2098, aet=twelve(10**6), x=30_000, gaps='skip'),
         ('Year', [dict(year=1899), dict(year=2099)]), ('Months', [dict(aet=[1] * 11), dict(aet=[1] * 13)]),
         ('AET', [dict(aet=twelve(-1)), dict(aet=twelve(10**6 + 1))]), ('Intensity', [dict(x=-1), dict(x=30_001)]))
check('own', '3, Months before AET', why(two.corrected, 2000, [-1] * 11, 0, 'skip'), 'Months')
check('own', '3, 1900', why(two.corrected, 1900, twelve(0), 0, 'skip'), 'accepted')

# ================================================================ rule 2, section 4


def index(aet=(), pet=(), x=0, water='mixed', annual='band', decide='exact', aetyear=M, petyear=M, W_year=M):
    aet, pet = (list(v) + [M] * (12 - len(v)) for v in (aet, pet))
    W = two.corrected(2019, aet, x, 'skip')['W']
    return two.adequacy(aet, pet, W, W_year, aetyear, petyear, water, annual, decide)


def month(*args, **named):
    got = index(*args, **named)
    return got['mai'][0], got['class'][0]


for a, mai, exact, rounded in ((20_000, 5_000, 1, 1), (20_001, 5_000, 0, 1), (20_002, 5_001, 0, 0), (10_000, 2_500, 2, 2),
                               (10_001, 2_500, 1, 2), (50_000, 10_000, 0, 0), (0, 0, 2, 2)):
    check('example', f'4, table, {a}', [month([a], [40_000], decide=d) for d in ('exact', 'rounded')], [(mai, exact), (mai, rounded)])
check('example', '4.8', [month([5], [0]), month([5], [M])], [(M, M)] * 2)
check('example', '4.9', [month([20_000], [40_000], 10_000), month([20_000], [40_000], 10_000, water='raw')], [(7_745, 0), (5_000, 1)])
check('example', '4.10', [month([20_000], [40_000], M, water=w) for w in ('mixed', 'only', 'raw')], [(5_000, 1), (M, M), (5_000, 1)])
got = index([20_000, 20_002], [40_000, 40_000])
check('example', '4.11', (got['mai'][:4], got['season']), ([5_000, 5_001, M, M], 5_001))
check('example', '4.12', [index(annual=a, aetyear=6_000_000, petyear=8_000_000, W_year=9_000_000 * 10**10)['year'] for a in ('band', 'corrected')], [7_500, 10_000])
check('own', '4, corrected below 1', index(annual='corrected', petyear=8_000_000, W_year=2_000_000 * 10**10)['year'], 2_500)
check('own', '4, November is not in the season', index([1] * 5, [1, 1, 1, 1, 4])['season'], 10_000)
check('own', '4, October is in the season', index([1] * 5, [1, 1, 1, 4, 4])['season'], 8_125)
check('own', '4, ratios above 1', index([5, 5, 5, M], [5, 4, 6, 1])['above'], 1)
check('own', '4, year missing', [index(annual=a, aetyear=y, petyear=p, W_year=w)['year'] for a, y, p, w in
                                 (('band', M, 5, 5), ('band', 5, 0, 5), ('band', 5, M, 5), ('corrected', 5, 5, M), ('band', 0, 5, 5))], [M, M, M, M, 0])
check('own', '4, W without AET is used', two.adequacy([M] * 12, [1] * 12, [10**9] * 12, M, M, M, 'mixed', 'band', 'exact')['mai'][0], 1_000)
check('own', '4, no month at all', index(), {'mai': [M] * 12, 'class': [M] * 12, 'season': M, 'year': M, 'above': 0})
in_order(two.adequacy, dict(aet=twelve(10**6), pet=twelve(10**6), W=twelve(5 * 10**16), W_year=2 * 10**19, aetyear=10**9, petyear=10**9,
                            water='only', annual='band', decide='exact'),
         ('Months', [dict(aet=[1] * 11), dict(pet=[1] * 13), dict(W=[])]),
         ('Rate', [dict(pet=twelve(-1)), dict(aet=twelve(10**6 + 1)), dict(aet=twelve(-1)), dict(pet=twelve(10**6 + 1))]),
         ('Corrected', [dict(W=twelve(-1)), dict(W=twelve(5 * 10**16 + 1))]),
         ('Year', [dict(W_year=-1), dict(W_year=2 * 10**19 + 1), dict(W_year=2 * 10**19 + F(1, 2)), dict(aetyear=-1), dict(petyear=10**9 + 1), dict(aetyear=10**9 + 1), dict(petyear=-1)]))

# ================================================================ rule 2, sections 5 and 6
a = ([3_000, 4_000, 8_000, 9_000], [1, 1, 0, 0])
b = ([2_000, 7_000, 7_000, 7_000], [2, 0, 0, 0])
c = ([7_000] * 4, [0] * 4)
d = ([M] * 4, [M] * 4)
e = ([2_000, 3_000, M, M], [2, 1, M, M])
FIVE = [a, b, c, d, e]
check('example', '5.1', two.droughts(FIVE, 1, 1), ('drought', 4, 3, 133, 4_750))
check('example', '5.2', two.droughts(FIVE, 3, 1), ('drought', 3, 2, 150, 5_875))
check('example', '5.3', two.droughts(FIVE, 1, 2), ('drought', 4, 2, 200, 4_250))
check('example', '5.4', two.droughts([a] * 8 + [c], 1, 1), ('drought', 9, 8, 113, 6_000))
check('example', '5.5', [two.droughts(y, 1, 1) for y in ([c], [d], [])], [('none', 1, 0, M, M), ('no data', 0, 0, M, M), ('no data', 0, 0, M, M)])
check('text', '5, the order of the years', two.droughts(FIVE[::-1], 1, 1), two.droughts(FIVE, 1, 1))
check('text', '5, dry above need', two.droughts([e], 1, 3), ('none', 1, 0, M, M))
check('text', '5, the only half up to 9 years', [(n, k) for n in range(1, 10) for k in range(1, n + 1) if F(100 * n, k).denominator == 2], [(9, 8)])
check('text', '7, 9 years', [two.R(900, k) for k in (8, 7, 6, 1)], [113, 129, 150, 900])
check('own', '5, need 4', two.droughts(FIVE, 4, 1), ('drought', 3, 2, 150, 5_875))
check('own', '5, rounded once', two.droughts([([1, 2, M, M], [2, 2, M, M]), ([1, 1, M, M], [2, 2, M, M])], 1, 1)[-1], 1)
check('own', '5, a half goes up', two.droughts([([1, 2, M, M], [2, 2, M, M])], 1, 1)[-1], 2)
check('own', '5, MAI and class need not fit', two.droughts([([10_000] * 4, [2] * 4)], 4, 4), ('drought', 1, 1, 100, 10_000))
two_types = two.moderate_and_severe
check('example', '6.1', two_types(FIVE, 1, 'mode'), {'moderate': ('drought', 4, 1, 400, 6_000), 'severe': ('drought', 4, 1, 400, 2_500)})
check('example', '6.2', two_types(FIVE, 1, 'worst'), {'moderate': ('drought', 4, 1, 400, 6_000), 'severe': ('drought', 4, 2, 200, 4_125)})
check('example', '6.3', two_types(FIVE, 3, 'mode'), {'moderate': ('drought', 3, 1, 300, 6_000), 'severe': ('none', 3, 0, M, M)})
check('example', '6.4', two_types([([2_000, 4_000, 8_000, M], [2, 1, 0, M])], 1, 'mode')['severe'], ('drought', 1, 1, 100, 4_667))


def types(classes, kind='mode'):
    got = two_types([([5_000] * 4, classes)], 1, kind)
    return [got[name][2] for name in ('moderate', 'severe')]


check('text', '6, two of 2 and two of 0', types([2, 2, 0, 0]), [0, 1])
check('text', '6, one of 1, one of 2, two of 0', types([1, 2, 0, 0]), [0, 0])
check('own', '6, more', [types([1, 1, 2, 2]), types([1, 1, 1, 2]), types([1, 1, 1, 2], 'worst'), types([0, 0, 0, 1], 'worst')], [[0, 1], [1, 0], [0, 1], [1, 0]])
check('own', '6, no year', two_types([], 1, 'mode'), {'moderate': ('no data', 0, 0, M, M), 'severe': ('no data', 0, 0, M, M)})
short = ([1, 1, 1], [0, 0, 0, 0])
steps = [('Years', [dict(years=[c] * 1001)]), ('Months', [dict(years=[c, short]), dict(years=[(short[1], short[0])])]),
         ('Value', [dict(years=[([10_001, 0, 0, 0], [0] * 4)]), dict(years=[([-1, 0, 0, 0], [0] * 4)]),
                    dict(years=[([0] * 4, [0, 0, 0, 3])]), dict(years=[([0] * 4, [0, 0, 0, -1])])]),
         ('Pair', [dict(years=[([M, 0, 0, 0], [0] * 4)]), dict(years=[([0] * 4, [0, 0, M, 0])])])]
need = ('Need', [dict(need=0), dict(need=5)])
in_order(two.droughts, dict(years=[c] * 1000, need=4, dry=4), need, ('Dry', [dict(dry=0), dict(dry=5)]), *steps)
in_order(two_types, dict(years=[c] * 1000, need=1, kind='mode'), need, *steps)
pair, value = steps[3][1][0]['years'][0], steps[2][1][0]['years'][0]
for function, rest in ((two.droughts, 1), (two_types, 'mode')):
    check('own', '5 and 6, order over the whole input', [why(function, y, 1, rest) for y in
          ([pair, value, short] * 334, [pair, value, short], [pair, value], [pair])], ['Years', 'Months', 'Value', 'Pair'])

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'),
                   ('own', 'worked out by hand here')):
    good_ones, bad_ones = tally[kind]
    print(f'{good_ones:4} of {good_ones + bad_ones} checks agree: {name}')
sys.exit(any(v for _, v in tally.values()))
