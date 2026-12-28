"""Every worked example of rule_1.md and rule_2.md, numbers that stand in their text, and
limits and refusals that the examples leave out. Prints what differs, and a count."""
import random
import sys
from fractions import Fraction as F

import made_up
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
    except one.Refused as e:
        return str(e)
    return 'accepted'


# ================================================================ rule 1

M = one.M
D = 10**15
H = D // 100              # a hundredth of a degree


def box(west, south, east, north, unit=H):
    return [(west * unit, south * unit), (east * unit, south * unit), (east * unit, north * unit), (west * unit, north * unit)]


def land(*boxes):
    """An outline with one part for each box."""
    return [[box(*b)] for b in boxes]


def at(x, y, unit=H):
    return round(F(x) * unit), round(F(y) * unit)


# ---------------------------------------------------------------- section 1

check('text', '1.1 cleaning', one.clean('\t-B_b\r\n  CC-'), 'b b cc')
for sign in ('\u00a0', '\u2013', '\u2014', '\u00c9', '\u0915', '(', '\x0b', '\x0c', '\x85', '\u2003', '\u200b', '\u212a', '\u0130'):
    check('text', f'1.1 the sign {ord(sign)} stays', one.clean(sign + 'A' + sign), sign + 'a' + sign)
check('text', '1.1 blank', [one.is_blank(t) for t in (M, '', ' \t', '-_', '\n\r', '\u00a0', '.')], [True] * 5 + [False] * 2)
check('text', '1.1 nearest', [one.nearest(v) for v in (F(1, 2), F(-1, 2), F(-3, 2), F(49, 100))], [1, 0, -1, 0])

# ---------------------------------------------------------------- section 2

ten = land((0, 0, 10, 10))
check('text', '1.2 of a rectangle the west and the south side are in',
      [one.is_in(at(*p), ten) for p in ((0, 5), (5, 0), (0, 0), (10, 5), (5, 10), (10, 0), (0, 10), (10, 10))], [True] * 3 + [False] * 5)
check('text', '1.2 every side touches', [one.point_touches(at(*p), ten) for p in ((0, 5), (10, 5), (5, 10), (10, 10), (11, 10))], [True] * 4 + [False])
hole = [[box(0, 0, 10, 10), box(2, 2, 6, 6)]]
check('own', '1.2 a hole', [one.is_in(at(*p), hole) for p in ((3, 3), (2, 3), (6, 3), (1, 1))], [False, False, True, True])
check('own', '1.2 the area with a hole', one.shared_area(hole), 84 * H * H)
bow = [[[at(0, 0), at(10, 10), at(10, 0), at(0, 10)]]]
check('own', '1.2 a ring that crosses itself has two triangles', one.shared_area(bow), 50 * H * H)
check('own', '1.2 its share', one.shared_area(bow, land((0, 0, 5, 10))), 25 * H * H)
twice = [[[at(0, 0), at(10, 0), at(10, 10), at(0, 10)] * 2]]
check('own', '1.2 a ring that goes round twice has no land', [one.shared_area(twice), one.is_in(at(5, 5), twice)], [0, False])
check('own', '1.2 two equal rings in one part, and in two', [one.shared_area([[box(0, 0, 10, 10)] * 2]), one.shared_area(land((0, 0, 10, 10)) * 2)], [0, 100 * H * H])
check('own', '1.2 two parts that overlap count once', one.shared_area(land((0, 0, 10, 10), (5, 0, 15, 10))), 150 * H * H)
star = [[[at(0, 0), at(10, 0), at(10, 10)]]]
check('own', '1.2 two triangles', one.shared_area(star, [[[at(10, 0), at(0, 0), at(0, 10)]]]), 25 * H * H)
diamond = [[[at(5, -5), at(15, 5), at(5, 15), at(-5, 5)]]]
check('own', '1.2 a diamond over a square', one.shared_area(diamond, ten), 100 * H * H)
check('own', '1.2 a small diamond over a square', one.shared_area([[[at(5, -2), at(12, 5), at(5, 12), at(-2, 5)]]], ten), 82 * H * H)
check('text', '1.2 one corner', [one.edges_of_ring([at(1, 1)]), one.outlines_touch([[[at(10, 10)]]], ten), one.outlines_touch([[[at(11, 10)]]], ten)],
      [[(at(1, 1), at(1, 1))], True, False])
check('text', '1.2 no corner touches nothing', [one.outlines_touch(o, ten) for o in ([], [[]], [[[]]])], [False] * 3)
check('own', '1.2 crossing without a corner inside', one.outlines_touch(land((-5, 4, 15, 6)), ten), True)
check('own', '1.2 one wholly in the other, both ways', [one.outlines_touch(land((4, 4, 6, 6)), ten), one.outlines_touch(ten, land((4, 4, 6, 6)))], [True, True])


def by_cells(outlines, size):
    """The shared area of outlines with sides along a grid, by the middles of its cells."""
    return sum(all(one.is_in((2 * x + 1, 2 * y + 1), o) for o in outlines) for x in range(size) for y in range(size)) * 4


r = random.Random(1)
for _ in range(60):
    pair = [[[box(*(r.randint(0, 6) for _ in range(4)), unit=2) for _ in range(r.randint(0, 3))] for _ in range(r.randint(0, 3))] for _ in 'ab']
    check('own', f'1.2 areas by cells {pair}', one.shared_area(*pair), by_cells(pair, 6))


def by_turning(outline):
    """The area of one ring that does not cross itself, by its corners."""
    return abs(sum(F(a[0] * b[1] - b[0] * a[1], 2) for a, b in one.edges_of(outline)))


for _ in range(30):
    a, b, c = ([r.randint(0, 50) for _ in 'xy'] for _ in range(3))
    check('own', '1.2 a triangle', one.shared_area([[[tuple(a), tuple(b), tuple(c)]]]), by_turning([[[tuple(a), tuple(b), tuple(c)]]]))

# ---------------------------------------------------------------- section 3

tehsil = [('Aa', 'Bb', 'Cc', ten)]
asked = ('Aa', 'Bb', 'Cc')
sheds = [(1, land((2, 2, 4, 4))), (2, land((10, 0, 20, 10))), (3, land((10, 10, 12, 12))), (4, land((-9, 0, 1, 10))), (5, land((30, 0, 40, 10)))]


def three(tehsils=tehsil, asked=asked, watersheds=sheds, meet='share', least=0):
    got = one.watersheds_of_tehsil(tehsils, asked, watersheds, meet, least)
    return got['found'], got['blank'], got['without_area'], got['chosen']


P = 10_000                # one percent
as_1 = (1, 0, 0, [(1, 100 * P), (4, 10 * P)])
as_2 = (1, 0, 0, [(1, 100 * P), (2, 0), (3, 0), (4, 10 * P)])
check('example', '1.3.1', three(), as_1)
check('example', '1.3.2', three(meet='touch'), as_2)
check('example', '1.3.3', three(least=100_000), as_1)
check('example', '1.3.3 b', three(least=100_001), (1, 0, 0, [(1, 100 * P)]))
check('example', '1.3.4', three(asked=('aa ', 'B_b', 'CC')), (0, 0, 0, []))
check('example', '1.3.4 b', three(asked=('aa ', ' BB', 'CC')), as_1)
check('example', '1.3.5', three(asked=('Aa', 'Bb', 'Cc (North)')), (0, 0, 0, []))
check('example', '1.3.6', three(tehsil + [('aa', 'bb', 'cc', land((10, 0, 20, 10)))]), (2, 0, 0, [(1, 100 * P), (2, 100 * P), (4, 10 * P)]))
check('example', '1.3.7', three(watersheds=[(1, land((2, 2, 4, 4))), (1, land((12, 2, 14, 4)))]), (1, 0, 0, [(1, 50 * P)]))
line6 = sheds + [(6, [[[at(5, 5), at(6, 6)]]])]
check('example', '1.3.8', three(watersheds=line6), (1, 0, 1, as_1[3]))
check('example', '1.3.8 b', three(watersheds=line6, meet='touch'), (1, 0, 1, as_2[3] + [(6, M)]))
check('example', '1.3.9', three(tehsil + [(M, 'Bb', 'Cc', land((10, 0, 20, 10)))]), (1, 1, 0, as_1[3]))
check('example', '1.3.10', why(three, meet='touch', least=1_000_001), 'Argument')
check('example', '1.3.10 b', why(three, asked=('--', 'Bb', 'Cc')), 'Argument')
check('example', '1.3.11', three([('Aa', 'Bb', 'Cc', [[box(0, 0, 10, 10), box(1, 1, 5, 5)]])], meet='touch')[3], as_2[3][1:])
check('text', '1.3 `Kota (North)` and `Kota North`', three([('Aa', 'Bb', 'Kota (North)', ten)], ('Aa', 'Bb', 'Kota North'))[0], 0)
check('own', '1.3 names in another script', three([('\u0905', 'Bb', 'Cc', ten), ('\u0906', 'Bb', 'Cc', ten)], ('\u0906', 'Bb', 'Cc'))[:2], (1, 0))
check('own', '1.3 no line, one watershed without area', three([], watersheds=line6), (0, 0, 1, []))
check('own', '1.3 a line with three blanks counts once', three([(M, '', '-', ten), ('Zz', ' ', 'Cc', ten)])[1], 2)
check('own', '1.3 least 1,000,000', three(least=1_000_000), (1, 0, 0, [(1, 100 * P)]))
check('own', '1.3 the least is compared with the exact share', three(watersheds=[(1, land((-2, 0, 1, 10)))], least=333_333)[3], [(1, 333_333)])
check('own', '1.3 and is not met by a third', three(watersheds=[(1, land((-2, 0, 1, 10)))], least=333_334)[3], [])
check('own', '1.3 two thirds are given as 666,667, and are not enough for it',
      [three(watersheds=[(1, land((-1, 0, 2, 10)))], least=v)[3] for v in (666_666, 666_667)], [[(1, 666_667)], []])

# ---------------------------------------------------------------- section 4

W = [(1, land((0, 0, 10, 10))), (2, land((10, 0, 20, 10))), (3, land((20, 0, 30, 10)))]


def four(feature, pick, watersheds=W):
    (state, number, share, others), = one.watershed_of_features(watersheds, [feature], pick)
    return state, number, share if share is M else F(share, P), others


none = (2, 0, M, 0)
for name, feature, largest, first, watersheds in (
        ('4.1', land((9, 2, 19, 8)), (1, 2, 90, 1), (1, 1, 10, 1), W),
        ('4.2', land((5, 2, 15, 8)), (1, 1, 50, 1), (1, 1, 50, 1), W),
        ('4.3', land((5, 2, 15, 8)), (1, 1, 50, 1), (1, 2, 50, 1), [W[1], W[0], W[2]]),
        ('4.4', at(10, 5), (1, 2, 100, 0), (1, 1, 0, 1), W),
        ('4.5', at(30, 5), none, (1, 3, 0, 0), W),
        ('4.6', land((30, 0, 40, 10)), none, (1, 3, 0, 0), W),
        ('4.7', [[[at(5, 5), at(15, 5)]]], none, (1, 1, M, 0), W),
        ('4.8', M, (3, 0, M, 0), (3, 0, M, 0), W),
        ('4.8 b', [], (3, 0, M, 0), (3, 0, M, 0), W),
        ('4.9', land((5, 0, 25, 10)), (1, 2, 50, 2), (1, 1, 25, 2), W),
        ('4.10', at(50, 50), none, none, W),
        ('4.10 b', at(5, 5), none, none, []),
        ('4.11', land((-10, 0, 10, 10)), (1, 1, 50, 0), (1, 1, 50, 0), W)):
    check('example', f'1.{name} largest', four(feature, 'largest', watersheds), largest)
    check('example', f'1.{name} first', four(feature, 'first', watersheds), first)
check('own', '1.4 no corner', [four(f, 'first') for f in ([[]], [[[]]])], [(3, 0, M, 0)] * 2)
check('own', '1.4 a position in two', four(at(5, 5), 'largest', [(7, ten), (2, ten)]), (1, 2, 100, 1))
check('own', '1.4 the place of a number is that of its first line', four(land((5, 2, 25, 8)), 'first', [W[2], W[0], (3, land((0, 0, 10, 10)))]), (1, 3, 50, 1))
check('own', '1.4 a position in one watershed with two lines', four(at(5, 5), 'largest', [(7, ten), (7, ten)]), (1, 7, 100, 0))

# ---------------------------------------------------------------- section 5

area = [ten, land((10, 0, 20, 10))]
works = [at(5, 5), at(10, 5), at(20, 5), at(0, 0), at(20, 10), M]


def five(area, works):
    got = one.works_in_area(area, works)
    return got['works'], got['in'], got['out'], got['missing']


check('example', '1.5.1', five(area, works), ([1, 1, 0, 1, 0, M], 3, 2, 1))
check('example', '1.5.2', five([], [at(5, 5), M]), ([0, M], 0, 1, 1))
check('example', '1.5.3', five(area, []), ([], 0, 0, 0))
check('example', '1.5.4', five([ten, ten], [at(5, 5)] * 2), ([1, 1], 2, 0, 0))

# ---------------------------------------------------------------- section 6

V = [(11, land((0, 0, 10, 10))), (12, land((10, 0, 20, 10))), (13, land((15, 0, 20, 10))), (M, land((18, 0, 30, 10)))]


def six(facilities, villages=V):
    got = one.facilities_in_villages(villages, facilities)
    return got['pairs'], (got['inside'], got['in_two'], got['repeats'], got['without_place'])


check('example', '1.6.1', six([(1, at(5, 5), 'f'), (2, at(10, 5), 'f'), (3, at(16, 5), 'f')]), ([(1, 11, 1), (2, 12, 1), (3, 12, 1), (3, 13, 1)], (3, 1, 0, 0)))
check('example', '1.6.2', six([(1, at(19, 5), 'f'), (2, at(25, 5), 'f'), (3, at(30, 5), 'f')]), ([(1, 12, 1), (1, 13, 1), (2, 0, 1)], (2, 1, 0, 0)))
check('example', '1.6.3', six([(4, at(5, 5), 'f'), (4, at(16, 5), 'f'), (5, M, 'f')]), ([(4, 11, 1)], (1, 0, 1, 1)))
check('example', '1.6.4', six([(4, M, 'f'), (4, at(5, 5), 'f')]), ([], (0, 0, 1, 1)))
check('example', '1.6.5', six([(1, at(5, 5), '_ '), (2, at(5, 5), M), (3, at(5, 5), 'f')]), ([(1, 11, 0), (2, 11, 0), (3, 11, 1)], (3, 0, 0, 0)))
check('example', '1.6.6', six([(1, at(6, 5), 'f')], V + [(11, land((5, 0, 15, 10)))])[0], [(1, 11, 1)])
as_missing = [(1, at(19, 5), 'f'), (2, at(25, 5), 'f')]
for number in (0, -1, -10**9):
    check('example', '1.6.7', six(as_missing, V[:3] + [(number, V[3][1])]), six(as_missing))
check('own', '1.6 two lines without a number are one land', six([(1, at(25, 5), 'f')], V + [(-3, V[3][1])]), ([(1, 0, 1)], (1, 0, 0, 0)))

check('own', '1.6 a repeat without a place is a repeat only', six([(4, at(5, 5), 'f'), (4, M, 'f')]), ([(4, 11, 1)], (1, 0, 1, 0)))

# ---------------------------------------------------------------- section 7

for name, outline, point in (
        ('7.1', ten, (5, 5)),
        ('7.2', [[box(0, 0, 10, 10), box(2, 4, 9, 6)]], (1, 5)),
        ('7.3', [[box(0, 0, 10, 10), box(3, 4, 7, 6)]], (F(3, 2), 5)),
        ('7.4', land((0, 0, 4, 2), (10, 0, 16, 8)), (13, 4)),
        ('7.5', [[[at(0, 0), at(10, 0), at(0, 10)]]], (F(5, 2), 5)),
        ('7.6', [[[at(0, 0), at(10, 0), at(10, 4), at(0, 10)]]], (F(5, 2), 7)),
        ('7.7', [[[at(0, 0), at(5, 5)]]], M),
        ('7.8', [[[at(0, 5), at(4, 5), at(2, 5)]]], M),
        ('7.9', [], M)):
    check('example', f'1.{name}', one.point_of_village(outline), point and at(*point))
check('example', '1.7.10', one.point_of_village([[box(0, 0, 1, 1, unit=1)]]), (1, 1))
check('own', '1.7 of equal pieces that of the earlier part', one.point_of_village(land((20, 0, 24, 4), (0, 0, 4, 4))), at(22, 2))
check('own', '1.7 pieces that meet stay two', one.point_of_village([[box(0, 0, 5, 10), box(5, 0, 10, 10)]]), at(F(5, 2), 5))
check('text', '1.7 the corners of a hole count for the level', one.point_of_village([[box(0, 0, 10, 10), box(2, 3, 8, 4)]]), at(5, 7))
check('own', '1.7 halves below 0 go up', one.point_of_village([[box(-1, -1, 0, 0, unit=1)]]), (0, 0))

# ---------------------------------------------------------------- section 8

place = at(77, 28, D)


def eight(facilities, place=place, K=2):
    return one.nearest_facilities([place], K, facilities)[0]


nothing = (2, 0, M, 0)
near_two = [(1, at(F('76.9'), 28, D)), (1, at(F('77.1'), 28, D))]
check('example', '1.8.1', eight([(1, at(F('77.105'), 28, D)), (1, at(77, F('28.1'), D)), (2, place)]), [(1, 1, 10_309, 0), (1, 3, 0, 0)])
check('example', '1.8.1 code', one.distance(place, at(77, F('28.1'), D)), 11_120)
check('example', '1.8.2', eight(near_two), [(1, 1, 9_818, 1), nothing])
check('example', '1.8.3', eight(near_two[::-1]), [(1, 1, 9_818, 1), nothing])
check('example', '1.8.4', eight([(1, M), (2, at(77, F('27.9'), D))]), [nothing, (1, 2, 11_120, 0)])
check('example', '1.8.5', eight([]), [nothing] * 2)
check('example', '1.8.6', [eight(f, M) for f in ([], near_two)], [[(3, 0, M, 0)] * 2] * 2)
for units, metres in ((4_496_601_818, 0), (4_496_601_819, 1), (13_489_805_455, 1), (13_489_805_456, 2)):
    check('example', f'1.8.7 {units}', eight([(1, (0, units))], (0, 0), 1), [(1, 1, metres, 0)])
ends = [(1, (0, 4_496_601_819)), (1, (0, 4_496_601_900))]
check('example', '1.8.8', [eight(f, (0, 0), 1) for f in (ends, ends[::-1])], [[(1, 1, 1, 1)]] * 2)
for a, b, metres in (((180, 0), (-180, 0), 0), ((0, 0), (180, 0), 20_015_114), ((0, 60), (180, 60), 6_671_705)):
    check('example', f'1.8.9 {a} {b}', one.distance(at(*a, D), at(*b, D)), metres)
check('own', '1.8 opposite each other, also at 60 degrees', one.distance(at(20, 60, D), at(-160, -60, D)), 20_015_114)
check('own', '1.8 a second facility at the same place is a tie', eight([(1, place), (1, place)], K=1), [(1, 1, 0, 1)])
check('own', '1.8 a quarter of the way round', one.distance((0, 0), at(90, 0, D)), 10_007_557)
PI = made_up.PI
low, high = one.pi_bounds(30)
check('own', '1.8 bounds of pi', low < PI < high and high - low < F(1, 10**28), True)
for units in (0, 1, 30 * D, 45 * D, 60 * D, 90 * D, 90 * D + 1, 120 * D, 180 * D - 1, 180 * D):
    low, high = one.cosine_of_units(units, 30)
    check('own', f'1.8 the bounds of the cosine of {units}', low <= high and high - low < F(1, 10**27) and -1 <= low and high <= 1, True)
for units, square in ((30, F(3, 4)), (45, F(1, 2)), (60, F(1, 4)), (120, F(1, 4)), (150, F(3, 4))):
    low, high = sorted(abs(v) for v in one.cosine_of_units(units * D, 30))
    check('own', f'1.8 the cosine of {units} degrees', low**2 <= square <= high**2, True)

# ---------------------------------------------------------------- section 9

known = [3000, M, 1000, 3000]


def nine(group, take, gaps):
    return one.group_distances(4, known, [group], take, gaps)[0]


for take, gaps, name, group, answer in (
        ('far', 'skip', '9.1', [3, 1, 4], (3000, 1, 3, 3)), ('near', 'skip', '9.1', [3, 1, 4], (1000, 3, 3, 3)),
        ('far', 'strict', '9.1', [3, 1, 4], (3000, 1, 3, 3)), ('near', 'strict', '9.1', [3, 1, 4], (1000, 3, 3, 3)),
        ('far', 'skip', '9.2', [4, 3, 1], (3000, 4, 3, 3)), ('near', 'skip', '9.2', [4, 3, 1], (1000, 3, 3, 3)),
        ('far', 'skip', '9.3', [1, 2], (3000, 1, 1, 2)), ('near', 'skip', '9.3', [1, 2], (3000, 1, 1, 2)),
        ('far', 'strict', '9.3', [1, 2], (M, 0, 1, 2)), ('near', 'strict', '9.3', [1, 2], (M, 0, 1, 2)),
        *((take, gaps, name, group, (M, 0, 0, len(group))) for take in ('far', 'near') for gaps in ('skip', 'strict')
          for name, group in (('9.4', [2]), ('9.5', [])))):
    check('example', f'1.{name} {take} {gaps}', nine(group, take, gaps), answer)

# ---------------------------------------------------------------- section 10

beyond = [(6, [[[(0, 60 * D + D // 1000)]]])]
check('example', '1.10 a', why(three, least=1_000_001, watersheds=beyond), 'Argument')
check('example', '1.10 b', why(three, asked=(' ' * 1001, 'Bb', 'Cc')), 'Argument')
check('example', '1.10 c', why(three, asked=('a' * 1001, 'Bb', 'Cc')), 'Size')
check('example', '1.10 d', why(three, watersheds=[(0, ten)]), 'Range')
check('example', '1.10 e', six([(1, at(5, 5), 'f')], [(0, ten)])[0], [(1, 0, 1)])
check('example', '1.10 f', why(one.group_distances, 2, [1, 2, -1], [], 'far', 'skip'), 'Size')
check('example', '1.10 g', [why(one.group_distances, 2, [1, 2], [g], 'far', 'skip') for g in ([3], [3, 3])], ['Range', 'Size'])
for x, y in ((180, 60), (-180, -60)):
    s = x // abs(x)
    check('example', '1.10 h', [why(one.works_in_area, [], [p]) for p in ((x * D, y * D), (x * D + s, 0), (0, y * D + s))], ['accepted', 'Range', 'Range'])
check('example', '1.10 i', why(six, [(4, at(5, 5), 'f'), (4, (0, 60 * D + 1), 'f')]), 'Range')
check('own', '1.10 a tehsil that is not asked for', why(three, tehsil + [('Zz', 'Zz', 'Zz', beyond[0][1])]), 'Range')
check('own', '1.10 1,000 characters of two bytes', [why(three, asked=('\u00e9' * n, 'Bb', 'Cc')) for n in (1000, 1001)], ['accepted', 'Size'])
check('own', '1.10 a name of 1,001 spaces', why(three, tehsil + [('Zz', ' ' * 1001, 'Zz', ten)]), 'Size')
check('own', '1.10 K and the groups', [why(one.nearest_facilities, [], K, []) for K in (0, 1, 1000, 1001)]
      + [why(one.group_distances, K, [M] * K, [], 'far', 'skip') for K in (0, 1, 1000, 1001)]
      + [why(one.group_distances, 1, [M], [[1]] * n, 'far', 'skip') for n in (1000, 1001)],
      ['Argument', 'accepted', 'accepted', 'Argument'] * 2 + ['accepted', 'Size'])
check('own', '1.10 the largest distance', [why(one.group_distances, 1, [d], [], 'far', 'skip') for d in (0, 20_015_114, 20_015_115)], ['accepted', 'accepted', 'Range'])
check('own', '1.10 parts, rings and corners are added', [why(one.point_of_village, ten, {'shapes': n}) for n in (6, 5)], ['accepted', 'Size'])

# ================================================================ rule 2

M = two.M
LAYER, NONE, DIFFER, BLANK, NOTHING, NUMBER = [(M, reason) for reason in (1, 2, 3, 4, 5, 7)]


def ok(*values):
    return [(v, 0) for v in values]


check('text', '2.1 R', [two.R(1, 2), two.R(-1, 2), two.R(-3, 2)], [1, 0, -1])
lines = two.by_key([(1, (50,)), (2, (M,)), (3, (7,)), (3, (8,)), (4, (6,)), (4, (6,))])
check('example', '2.2.1', [two.cell(lines, k, 0) for k in (1, 2, 3, 4, 5)], [(50, 0), BLANK, DIFFER, (6, 0), NONE])
check('example', '2.2.2', [two.cell(lines, k, 0) for k in (0, M)], [NUMBER] * 2)
check('example', '2.2.3', two.cell(None, M, 0), LAYER)
check('own', '2.2 a known value and M differ', two.cell(two.by_key([(1, (5,)), (1, (M,))]), 1, 0), DIFFER)

# ---------------------------------------------------------------- section 3

R3 = [(1, (50,)), (2, (M,)), (3, (7,)), (3, (8,)), (9, (1,))]


def three(rows, records=R3, F=1):
    got = two.records_of_rows(rows, F, records)
    return got['rows'], got['of_rows'], got['of_villages'], got['unused']


def row(state, *values):
    return state, list(values)


gone, unnumbered, layerless = row(2, NONE), row(7, NUMBER), row(1, LAYER)
check('example', '2.3.1', three([1, 2, 3, 4]), ([row(0, (50, 0)), row(0, BLANK), row(0, DIFFER), gone], (4, 0, 3, (750_000, 0)), (4, 3, (750_000, 0)), 1))
check('example', '2.3.2', three([1, 1, 4]), ([row(0, (50, 0))] * 2 + [gone], (3, 0, 2, (666_667, 0)), (2, 1, (500_000, 0)), 3))
check('example', '2.3.3', three([1, M, 0, -5]), ([row(0, (50, 0))] + [unnumbered] * 3, (4, 3, 1, (250_000, 0)), (1, 1, (1_000_000, 0)), 3))
check('example', '2.3.4', three([M]), ([unnumbered], (1, 1, 0, (0, 0)), (0, 0, NOTHING), 4))
check('example', '2.3.5', three([]), ([], (0, 0, 0, NOTHING), (0, 0, NOTHING), 4))
check('example', '2.3.6', three([1, M], None), ([layerless] * 2, (2, 1, 0, LAYER), (1, 0, LAYER), 0))
check('example', '2.3.7', three([1, M], []), ([gone, unnumbered], (2, 1, 0, (0, 0)), (1, 0, (0, 0)), 0))
check('example', '2.3.8', three([], None), ([], (0, 0, 0, LAYER), (0, 0, LAYER), 0))
check('own', '2.3 no field', three([1, 4], [(1, ())], 0), ([row(0), row(2)], (2, 0, 1, (500_000, 0)), (2, 1, (500_000, 0)), 0))
check('own', '2.3 a coverage of 7,812.5 goes up', three([1] + list(range(100, 227)))[1], (128, 0, 1, (7_813, 0)))
check('text', '2.3 the number -10^12 is not known', three([1], [(1, (-10**12,))])[0], [row(0, BLANK)])

# ---------------------------------------------------------------- section 4

ten_counts = tuple(range(1, 11))
blank_cow = (1, M) + ten_counts[2:]
pigs = ten_counts[:8] + (11, 10)


def four(quiet, *lines, village=5):
    got = two.animals_of_village([(5, values) for values in lines], village, quiet)
    return got['figures'], got['known']


check('example', '2.4.1', [four(q, ten_counts) for q in (0, 1)], [(ok(3, 7, 11, 15, 19, 10, 45, 55), 10)] * 2)
check('example', '2.4.2', four(0, blank_cow), ([BLANK, *ok(7, 11, 15, 19), BLANK, *ok(45), BLANK], 9))
check('example', '2.4.3', four(1, blank_cow), (ok(1, 7, 11, 15, 19, 8, 45, 53), 9))
check('example', '2.4.4', [four(q, ten_counts, village=6) for q in (0, 1)], [([NONE] * 8, 0)] * 2)
check('example', '2.4.5', [four(q, (M,) * 10) for q in (1, 0)], [(ok(*[0] * 8), 0), ([BLANK] * 8, 0)])
check('example', '2.4.6', [four(q, ten_counts, pigs) for q in (0, 1)], [([*ok(3, 7, 11, 15), DIFFER, *ok(10), DIFFER, DIFFER], 9)] * 2)
check('example', '2.4.7', four(0, blank_cow, (1, M) + pigs[2:]), ([BLANK, *ok(7, 11, 15), DIFFER, BLANK, DIFFER, BLANK], 8))
check('example', '2.4.8', two.animals_of_village(None, 5, 1), {'figures': [LAYER] * 8, 'known': 0})
check('example', '2.4.9', four(0, (0,) * 10), (ok(*[0] * 8), 10))

# ---------------------------------------------------------------- section 5

E15, E18, N = 10**15, 10**18, two.MARK_N


def numbers(lo, hi, *entries):
    got = two.numbers_allowed(list(entries), lo, hi)
    return got['ok'][0], got['missing'], got['no_number'], got['below'], got['above'], got['first']


def names(allowed, *entries):
    got = two.names_allowed(list(entries), allowed)
    return got['ok'][0], got['allowed'], got['missing'], got['other'], got['first']


HML = ['HIGH', 'MEDIUM', 'LOW']
check('example', '2.5.1', numbers(0, E15, 0, E15, E15 + 1, -1, None, N), (0, 1, 1, 1, 1, 3))
check('example', '2.5.2', numbers(0, 'none', 0, E18, None), (1, 1, 0, 0, 0, 0))
check('example', '2.5.3', numbers(0, 1), (1, 0, 0, 0, 0, 0))
check('example', '2.5.4', [two.numbers_allowed(None, 0, 1), two.names_allowed(None, HML)], [{'ok': LAYER}] * 2)
check('example', '2.5.5', [why(two.numbers_allowed, column, 2, 1) for column in ([], None)], ['Argument'] * 2)
check('example', '2.5.5 b', numbers(1, 1, 1, 2), (0, 0, 0, 0, 1, 2))
check('example', '2.5.6', names(HML, 'high', ' High_', 'LOW', 'Very High', None, '', 'No-Data', 'none'), (0, [2, 0, 1], 3, 2, 4))
check('example', '2.5.7', names(HML, 'High\u00a0'), (0, [0, 0, 0], 0, 1, 1))
check('example', '2.5.8', [why(names, allowed) for allowed in (['high', 'HIGH'], ['--'])], ['Argument'] * 2)
check('example', '2.5.9', numbers('none', 'none', N), (0, 0, 1, 0, 0, 1))
check('example', '2.5.10', numbers('none', 5, -10**12), (1, 0, 0, 0, 0, 0))
check('own', '2.5 allowed names', [why(names, a) for a in ([], ['No Data'], [None], [f'n{i}' for i in range(100)], [f'n{i}' for i in range(101)])],
      ['Argument', 'Argument', 'Argument', 'accepted', 'Argument'])

# ---------------------------------------------------------------- section 6

R6 = [(1, (10, 200_000, 100, 1)), (2, (20, 600_000, 300, 3)), (3, (M, 900_000, M, M)), (4, (5, M, 0, 2))]


def six(rows, repeat='once', gaps='skip', weigh='equal', records=R6):
    return [(g['group'], (g['rows'], g['places'], g['matched']), g['animals'], g['animals_k'], g['mean'], g['mean_k'], g['classes'])
            for g in two.summary_of_groups(rows, records, repeat, gaps, weigh)]


def in_7(*villages):
    return [(v, 7) for v in villages]


for repeat in ('once', 'each'):
    for gaps in ('skip', 'strict'):
        for weigh, mean in (('equal', 400_000), ('people', 500_000)):
            check('example', '2.6.1', six(in_7(1, 2), repeat, gaps, weigh), [(7, (2, 2, 2), (30, 0), 2, (mean, 0), 2, [1, 0, 1, 0])])
check('example', '2.6.2', six(in_7(1, 1, 2)), [(7, (3, 2, 2), (30, 0), 2, (400_000, 0), 2, [1, 0, 1, 0])])
check('example', '2.6.2 b', six(in_7(1, 1, 2), 'each'), [(7, (3, 3, 3), (40, 0), 3, (333_333, 0), 3, [2, 0, 1, 0])])
check('example', '2.6.3', six(in_7(1, 3, 8)), [(7, (3, 3, 2), (10, 0), 1, (550_000, 0), 2, [1, 0, 0, 2])])
check('example', '2.6.4', six(in_7(1, 3, 8), gaps='strict'), [(7, (3, 3, 2), BLANK, 1, NONE, 2, [1, 0, 0, 2])])
check('example', '2.6.4 b', six(in_7(1, 3, 8), gaps='strict', weigh='people'), [(7, (3, 3, 2), BLANK, 1, BLANK, 1, [1, 0, 0, 2])])
for weigh in ('equal', 'people'):
    check('example', f'2.6.5 {weigh}', six(in_7(4), weigh=weigh), [(7, (1, 1, 1), (5, 0), 1, BLANK, 0, [0, 1, 0, 0])])
check('example', '2.6.6', six(in_7(M, 0, 1)), [(7, (3, 3, 1), (10, 0), 1, (200_000, 0), 1, [1, 0, 0, 2])])
check('example', '2.6.7', [(g[0], g[2]) for g in six([(1, M), (1, 9), (2, 7)])], [(7, (20, 0)), (9, (10, 0)), (M, (10, 0))])
check('example', '2.6.8', six(in_7(1), records=None), [(7, (1, 1, 0), LAYER, 0, LAYER, 0, [0, 0, 0, 1])])
check('example', '2.6.9', six(in_7(1), weigh='people', records=[(1, (0, 500_000, 0, 1))])[0][4:6], (NOTHING, 1))
check('text', '2.6 no rows', six([]), [])
check('text', '2.6 rows without a number all stay', six(in_7(M, M, 0, 0))[0][1], (4, 4, 0))
both = [(1, (0, M, 1, 1)), (1, (0, M, 2, 1)), (2, (0, 1, M, 1)), (2, (0, 2, M, 1))]
check('text', '2.6 the index is named before the people', [six(in_7(v), weigh='people', records=both)[0][4] for v in (1, 2)], [BLANK, DIFFER])
check('own', '2.6 strict, nobody and a missing one', six(in_7(1, 2), gaps='strict', weigh='people', records=[(1, (0, 5, 0, 1))])[0][4:6], (NONE, 1))

# ---------------------------------------------------------------- section 7

ha = 100_000_000
own = [(1, 500), (2, M), (3, 400)]
shape = {1: 480, 2: 450, 3: 401}


def areas_of(own):
    return [(w, (a if a == M else a * ha, shape[w] * ha)) for w, a in own]


labels = [(w, (w - 1,)) for w in (1, 2, 3, 4)]


def seven(from_, areas=areas_of(own), terrain=labels, W=4, least=400 * ha):
    return [list(column) for column in zip(*two.large_watersheds(W, areas, terrain, from_, least))]


def in_ha(*values):
    return [v if type(v) is tuple else (v * ha, 0) for v in values]


one_, zero = (1, 0), (0, 0)
by_shape = [in_ha(480, 450, 401, NONE), [one_, one_, zero, NONE], [one_, zero, zero, NONE]]
check('example', '2.7.1', seven('each'), [in_ha(500, 450, 400, NONE), [one_, one_, zero, NONE], [one_, zero, zero, NONE]])
check('example', '2.7.2', seven('column'), [in_ha(500, BLANK, 400, NONE), [one_, BLANK, zero, NONE], [one_, BLANK, zero, NONE]])
check('example', '2.7.3', seven('shape'), by_shape)
check('example', '2.7.4', seven('column', areas_of([(1, M), (2, M), (3, M)])), by_shape)


def alone(from_, terrain, *lines, least=400 * ha):
    return two.large_watersheds(1, [(1, values) for values in lines], terrain, from_, least)[0]


check('example', '2.7.5', alone('own', [(1, (3,))], (400 * ha + 1, M)), ((400 * ha + 1, 0), one_, one_))
check('text', '2.7 exactly 400 ha is too small', alone('own', [(1, (3,))], (400 * ha, M)), ((400 * ha, 0), zero, zero))
check('example', '2.7.6', [alone('own', None, (n * ha, M)) for n in (300, 500)], [((300 * ha, 0), zero, zero), ((500 * ha, 0), LAYER, LAYER)])
check('example', '2.7.7', alone('own', [(1, (M,))], (500 * ha, M)), ((500 * ha, 0), BLANK, BLANK))
check('example', '2.7.8', alone('each', labels, (500 * ha, 480 * ha), (600 * ha, 480 * ha))[0], (480 * ha, 0))
check('own', '2.7 both are missing: the reason of the outline', alone('each', labels, (5, M), (6, M)), (BLANK,) * 3)
check('own', '2.7 column looks at 1 to W only', alone('column', labels, (M, 9)), ((9, 0), zero, zero))
check('own', '2.7 column, the known one is beyond W', seven('column', [(1, (M, 9)), (2, (5, 9))], W=1), [[(9, 0)], [zero], [zero]])
check('own', '2.7 W', [why(two.large_watersheds, w, [], [], 'own', 0) for w in (0, 1, 100_000, 100_001)], ['Argument', 'accepted', 'accepted', 'Argument'])

# ---------------------------------------------------------------- section 8


def eight(pixels, gaps='skip'):
    got = two.heights_of_watershed(pixels, gaps)
    return got['lowest'], got['highest'], got['mean'], got['k'], got['n']


check('example', '2.8.1', eight([70_025, 70_075, M, 71_050]), (*ok(700_250, 710_500, 703_833), 3, 4))
check('example', '2.8.1 b', eight([70_025, 70_075, M, 71_050], 'strict'), (*[BLANK] * 3, 3, 4))
check('example', '2.8.2', [eight([], g) for g in ('skip', 'strict')], [(*[NOTHING] * 3, 0, 0)] * 2)
check('example', '2.8.3', eight([M, M]), (*[BLANK] * 3, 0, 2))
check('example', '2.8.4', eight([-5, 4]), (*ok(-50, 40, -5), 2, 2))
check('example', '2.8.5', eight([0] * 19 + [1]), (*ok(0, 10, 1), 20, 20))
check('example', '2.8.5 b', eight([-1] + [0] * 19), (*ok(-10, 0, 0), 20, 20))
check('example', '2.8.6', [eight(None, g) for g in ('skip', 'strict')], [(*[LAYER] * 3, 0, 0)] * 2)

# ---------------------------------------------------------------- section 9

most = 10**14
for from_ in ('shape', 'own'):
    check('example', '2.9 a', [why(alone, from_, [], (v, 5)) for v in (most, most + 1, -1)], ['accepted', 'Range', 'Range'])
check('example', '2.9 b', why(alone, 'own', [], (-1, 5), least=-1), 'Argument')
check('example', '2.9 c', why(two.animals_of_village, [(6, (-1,) + (0,) * 9)], 5, 0), 'Range')
check('example', '2.9 d', why(six, in_7(1), records=[(1, (0, 0, -1, 1))]), 'Range')
check('example', '2.9 e', [why(six, [pair]) for pair in ((1, 0), (0, 1))], ['Range', 'accepted'])
check('example', '2.9 f', why(three, [], [(0, (1,))]), 'Range')
check('example', '2.9 g', [why(eight, [], 'none'), why(six, [], gaps='none')], ['Argument'] * 2)
check('example', '2.9 h', why(alone, 'own', []), 'accepted')
check('example', '2.9 i', why(two.large_watersheds, 0, [], [], 'own', 0), 'Argument')
check('example', '2.9 j', [why(numbers, 0, E18 + 1), why(numbers, 0, E18, E18 + 1), why(numbers, 2, 1, E18 + 1)], ['Argument', 'Range', 'Argument'])
check('example', '2.9 k', [why(names, [sign * 1001]) for sign in ' a'], ['Argument', 'Size'])
check('text', '2.9 not whole', [why(numbers, F(1, 2), 1), why(numbers, 0, 1, F(1, 2)), why(eight, [F(1, 2)]), why(two.records_of_rows, [], F(1, 2), [])],
      ['Argument', 'Range', 'Range', 'Argument'])
check('own', '2.9 heights', [why(eight, [v]) for v in (-100_000, 1_000_000, -100_001, 1_000_001)], ['accepted'] * 2 + ['Range'] * 2)
check('own', '2.9 more heights than allowed', [why(two.heights_of_watershed, [0] * 3, 'skip', {'heights': n}) for n in (3, 2)], ['accepted', 'Size'])

# ================================================================ each fault of made_up.py alone, and the reasons together

for kind, _, answer, _, _ in made_up.KINDS:
    for reason, faults in made_up.FAULTS[kind].items():
        for fault in faults:
            got = set()
            for i in range(8):
                r = random.Random(i)
                case = made_up.good_case(kind, r, small=True)
                fault(r, case)
                got.add(why(answer, **case))
            check('own', f'{kind}: {fault.__doc__}', got, {reason})
    for reasons in made_up.subsets(kind):
        got = set()
        for i in range(20):
            r = random.Random(i)
            case = made_up.good_case(kind, r, small=True)
            made_up.spoil(r, kind, case, reasons)
            got.add(why(answer, **case))
        check('own', f'{kind}: {reasons} in one input', got, {reasons[0]})

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'),
                   ('own', 'worked out by hand here')):
    good_ones, bad_ones = tally[kind]
    print(f'{good_ones:4} of {good_ones + bad_ones} checks agree: {name}')
sys.exit(any(v for _, v in tally.values()))
