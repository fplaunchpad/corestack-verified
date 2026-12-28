"""Every worked example of rule_1.md and rule_2.md, numbers that stand in their text, and limits
and refusals that the examples leave out. Prints what differs, and a count."""
import sys
from fractions import Fraction as F
from itertools import product
from math import atan2, degrees

import rule_1 as one
import rule_2 as two
from made_up import Claimed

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
        return str(e) if e.place is None else (str(e), e.place)
    return 'accepted'


def in_order(function, *steps):
    """Each step is (reason, what is wrong, what puts it right). All later faults are there
    while a reason is asked for, so the order of the reasons is tried."""
    good, wrong = {}, {}
    for _, bad, right in steps:
        wrong.update(bad)
        good.update(right)
    for reason, bad, right in steps:
        case = {**good, **wrong}
        check('own', f'{function.__name__}, order, {reason}', why(function, **case), reason)
        wrong = {key: value for key, value in wrong.items() if key not in bad}
    check('own', f'{function.__name__}, all put right', why(function, **good), 'accepted')


def box(west, south, east, north, unit=1):
    return [(west * unit, south * unit), (east * unit, south * unit), (east * unit, north * unit),
            (west * unit, north * unit)]


D = one.DEGREE
SMALL, LARGE = [[[(0, 0)]]], [[[(180 * D, 60 * D), (-180 * D, -60 * D)]]]

# ================================================================ rule 1

check('text', '1 nearest', [one.nearest(F(5, 2)), one.nearest(F(-5, 2)), one.nearest(F(-26, 10))], [3, -2, -3])
SQUARE = [[box(0, 0, 10, 10)]]
check('text', '1 sides', [one.in_outline(x, y, SQUARE) for x, y in ((0, 5), (5, 0), (10, 5), (5, 10), (0, 0), (10, 10))],
      [True, True, False, False, True, False])
check('own', '1 turned round', [one.in_outline(x, y, [[SQUARE[0][0][::-1]]]) for x, y in ((0, 5), (10, 5), (5, 5))],
      [True, False, True])
check('own', '1 short rings', [one.in_outline(5, 5, [[ring]]) for ring in ([], [(5, 5)], [(5, 0), (5, 10)])],
      [False] * 3)
check('own', '1 two parts, two rings', [one.in_outline(5, 5, o) for o in (SQUARE * 2, [SQUARE[0] * 2], [])],
      [True, False, False])

# ---- section 2
M = D // 1000                              # a thousandth of a degree


def line(order, *corners, unit=M):
    return order, [[(x * unit, y * unit) for x, y in corners]]


def drained(lines, outline=[[box(0, 0, 10, 10, M)]], area=10**10, times=1, kx=10**8, ky=10**8):
    return one.streams(outline, kx, ky, area, lines, times)


def three(got):
    return got['lengths'][0], got['plain'], got['weighted']


check('example', '2.1', three(drained([line(1, (-10, 5), (30, 5))])), (1_000_000, 1_000_000, 155_844))
check('example', '2.1, 100', drained([line(1, (-10, 5), (30, 5))], times=100)['weighted'], 15_584_416)
for name, ends, plain in (('west', ((0, 0), (0, 10)), 1_000_000), ('south', ((0, 0), (10, 0)), 1_000_000),
                          ('east', ((10, 0), (10, 10)), 0), ('north', ((0, 10), (10, 10)), 0)):
    check('example', f'2.2 {name}', drained([line(1, *ends)])['plain'], plain)
got = drained([line(3, (0, 0), (10, 10))])
check('example', '2.3', (got['lengths'][2], got['plain'], got['weighted']), (1_414_214, 1_414_214, 183_664))
HOLED = [[box(0, 0, 10, 10, M), box(4, 4, 6, 6, M)]]
check('example', '2.4', [drained([line(1, *ends)], HOLED)['plain'] for ends in
                         (((0, 5), (10, 5)), ((4, 4), (4, 6)), ((6, 4), (6, 6)))], [800_000, 0, 200_000])
FOUR = [line(1, (0, 1), (10, 1)), line(11, (0, 2), (10, 2)), line(12, (0, 3), (10, 3)), line(0, (0, 4), (5, 4))]
got = drained(FOUR)
check('example', '2.5', (got['plain'], got['other'], got['orders'], got['weighted']),
      (2_000_000, 1_500_000, [155_844] + [0] * 9 + [25_974], 181_818))
got = drained(FOUR, area=0)
check('example', '2.6', (got['plain'], got['orders'], got['weighted'], got['lengths'][0]),
      (None, [None] * 11, None, 1_000_000))
for units, plain in ((D // 2000, 10_000_000), (D // 2000 - 1, 0)):
    check('example', '2.7', drained([line(1, (0, 0), (units, 0), unit=1)], [[box(0, 0, 1, 1, D)]], 1, 1, 1, 1)['plain'], plain)
for lines in ([], [line(1, (1, 1))]):
    check('example', '2.8', drained(lines), dict(lengths=[0] * 11, other=0, plain=0, orders=[0] * 11, weighted=0))
FAR = [line(1, (0, 60_001))]
check('example', '2.9', [why(drained, [], kx=0, area=-1), why(drained, [], area=-1, times=7),
                         why(drained, FAR, times=7)], ['Scale', 'Area', 'Corner'])
check('example', '2.9 orders', [drained([line(10**6, (0, 5), (10, 5))])['other'], why(drained, [(10**6 + 1, [])]), why(drained, [(10**6 + 1, [])], times=7)],
      [1_000_000, 'Order', 'Times'])
got = drained([line(1, (-6, 0), (6, 0), unit=D // 10_000)], [[box(0, 0, 1, 1, D)]], 1, 1, 1, 1)
check('example', '2.10', (got['lengths'][0], got['plain']), (0, 5_000_000))
check('text', '2 times and plain', drained([line(1, (0, 5), (10, 5))], times=100)['plain'], 1_000_000)
check('own', '2 order limits', [why(drained, [(k, [])]) for k in (-10**6, -10**6 - 1, F(1, 2))], ['accepted', 'Order', 'Order'])
# A box counts 1 + 1 + 4 = 6, and a line with one part 1 + 1 beside its corners.
MANY = 10**8
check('own', '2 Long', [why(drained, *c) for c in (([(1, [Claimed(MANY - 8)])],), ([(1, [Claimed(MANY - 7)])],), ([(1, Claimed(MANY - 7))],), ([(1, Claimed(MANY - 6))],),
      (Claimed(MANY - 6),), (Claimed(MANY - 5),), ([], [[Claimed(MANY - 2)]]), ([], [[Claimed(MANY - 1)]]), ([], [Claimed(MANY - 1)]), ([], [Claimed(MANY)]), ([], Claimed(MANY + 1)))],
      ['accepted', 'Long'] * 5 + ['Long'])
check('text', '2 weights', [sum(map(one.weight_of_order, one.ORDERS)), one.weight_of_order(1), one.weight_of_order(11)],
      [1, F(60, 385), F(10, 385)])
check('own', '2 roots', [one.nearest_root(v) for v in (0, F(1, 4), F(24, 100), F(9, 4), F(224, 100), 2, 3, 10**30)],
      [0, 1, 0, 2, 1, 1, 2, 10**15])
check('own', '2 given twice', three(drained([line(1, (0, 5), (10, 5))] * 2)), (2_000_000, 2_000_000, 311_688))
got = drained([line(3, (0, 5), (10, 5)), line(4, (0, 5), (10, 5))], area=7 * 10**10)
check('own', '2 the weighted density is rounded once', (got['orders'][2:4], got['weighted']), ([18_553, 16_698], 35_250))
check('own', '2 two scales', [drained([line(1, *ends)], kx=10**8, ky=5 * 10**7)['lengths'][0]
                              for ends in (((0, 5), (10, 5)), ((5, 0), (5, 10)))], [1_000_000, 500_000])
check('own', '2 each edge is rounded', drained([line(1, (0, 0), (4, 0), (8, 0), unit=D // 10_000)],
                                             [[box(0, 0, 1, 1, D)]], 1, 1, 1, 1)['plain'], 0)
check('own', '2 no outline', drained([line(1, (0, 0), (5, 5))], [])['lengths'][0], 0)
check('own', '2 overlapping parts count once', drained([line(1, (0, 5), (10, 5))], [[box(0, 0, 8, 10, M)], [box(5, 0, 10, 10, M)]])['plain'],
      1_000_000)
check('own', '2 two parts of a line are not joined', drained([(1, [line(1, (0, 5), (2, 5))[1][0], line(1, (8, 5), (10, 5))[1][0]])])['plain'],
      400_000)
check('own', '2 orders', [drained([line(k, (0, 5), (10, 5))])['other'] for k in (-1, 0, 1, 11, 12)],
      [1_000_000, 1_000_000, 0, 0, 1_000_000])
STEP = [[[(0, 0), (6, 0), (6, 4), (3, 4), (3, 8), (0, 8)]]]
check('own', '2 along a side and on', one.share_inside((0, 4), (12, 4), STEP), F(1, 4))
check('own', '2 through a corner', one.share_inside((0, 8), (12, -4), STEP), F(1, 4) + F(1, 6))
check('own', '2 limits', [why(drained, [], **{key: v}) for key, v in (
    ('kx', 1), ('kx', 120_000_000), ('kx', 120_000_001), ('ky', 0), ('ky', 120_000_001), ('area', 10**17),
    ('area', 10**17 + 1), ('area', -1), ('times', 0), ('times', 99))],
    ['accepted', 'accepted', 'Scale', 'Scale', 'Scale', 'accepted', 'Area', 'Area', 'Times', 'Times'])
check('own', '2 corners', [why(drained, [], o) for o in (LARGE, [[[(180 * D + 1, 0)]]], [[[(0, -60 * D - 1)]]], [[[(F(1, 2), 0)]]])],
      ['accepted', 'Corner', 'Corner', 'Corner'])
in_order(one.streams, ('Long', dict(outline=Claimed(MANY + 1)), {}), ('Scale', dict(kx=0), dict(kx=1, ky=1)), ('Area', dict(area=-1), dict(area=1)),
         ('Corner', dict(lines=FAR), dict(lines=[], outline=[])), ('Times', dict(times=7), dict(times=1)))
check('own', '2 order, Order last', why(drained, [(10**7, [[(0, 61 * D)]])], times=7), 'Corner')

# ---- section 3


def mapped(*shapes, edge='whole', take='centre', side=10):
    got = one.map_of_numbers([([[box(*limits)]], v) for limits, v in shapes], side, edge, take)
    return got['values']


check('example', '3.1 cut', mapped(((0, 0, 36, 26), 5), edge='cut'), [[5] * 3] * 2)
check('example', '3.1 whole', mapped(((0, 0, 36, 26), 5)), [[5] * 4] * 3)
check('example', '3.2 centre', mapped(((0, 0, 34, 24), 5)), [[5, 5, 5, None]] * 2 + [[None] * 4])
check('example', '3.2 touched', mapped(((0, 0, 34, 24), 5), take='touched'), [[5] * 4] * 3)
A, B = ((0, 0, 15, 20), 1), ((15, 0, 40, 20), 2)
check('example', '3.3 centre', [mapped(A, B), mapped(B, A)], [[[1, 2, 2, 2]] * 2] * 2)
check('example', '3.3 touched', [mapped(A, B, take='touched'), mapped(B, A, take='touched')],
      [[[1, 2, 2, 2]] * 2, [[1, 1, 2, 2]] * 2])
check('example', '3.4', mapped(((0, 0, 20, 10), 1), ((10, 0, 20, 10), None)), [[1, None]])
check('example', '3.5', mapped(((0, 0, 20, 10), 1), ((20, 0, 30, 10), 2), take='touched'), [[1, 1, 2]])
check('example', '3.6', [why(mapped, ((0, 0, 9, 30), 1), edge='cut'), mapped(((0, 0, 9, 10), 1)), mapped(((0, 0, 5, 10), 1))],
      ['Small', [[1]], [[None]]])
check('example', '3.7', [why(one.map_of_numbers, o, side, 'whole', 'centre') for o, side in
                         (([], 10), ([([[]], 1)], 10), ([], 0))], ['Empty', 'Empty', 'Side'])
CORNER = [([[box(0, 0, 20, 10)]], 1), ([[[(13, 4)]]], 2)]
check('example', '3.8', [one.map_of_numbers(CORNER, 10, 'whole', take)['values'] for take in ('touched', 'centre')], [[[1, 2]], [[1, 1]]])
check('example', '3.9', [mapped(((0, 0, 10, 10), 1), ((20, 0, 30, 10), None)),
                         one.map_of_numbers([([[box(0, 0, 10, 10), box(20, 0, 30, 10)]], 1)], 10, 'whole', 'centre')['values']], [[[1, None, None]], [[1, None, 1]]])
check('example', '3.10', [one.map_of_numbers([([[box(0, 0, 30, 30), box(a, a, b, b)]], 1)], 10, 'whole', take)['values'] for a, b, take in
                          ((12, 18, 'centre'), (12, 18, 'touched'), (10, 20, 'centre'), (10, 20, 'touched'))],
      [[[1] * 3, [1, middle, 1], [1] * 3] for middle in (None, 1, None, None)])
check('example', '3.11', [why(one.map_of_numbers, [([[[(0, 0), (0, 10)]]], 1)], 10, edge, take) for edge, take in
                          (('cut', 'centre'), ('whole', 'centre'), ('whole', 'touched'))], ['Small'] * 3)
check('own', '3 Long', [why(one.size_of_map, outlines, 10, 'whole') for outlines in (
    [([[box(0, 0, 9, 9), Claimed(MANY - 8)]], 1)], [([[box(0, 0, 9, 9), Claimed(MANY - 7)]], 1)], Claimed(MANY + 1))], ['accepted', 'Long', 'Long'])
check('own', '3 order, Long', why(one.size_of_map, Claimed(MANY + 1), 0, 'whole'), 'Long')
check('own', '3 no width', [why(mapped, ((5, 0, 5, 30), 1), edge=e, take='touched') for e in ('cut', 'whole')], ['Small'] * 2)
check('own', '3 north first', mapped(((0, 0, 10, 10), 1), ((0, 10, 10, 20), 2)), [[2], [1]])
HOLE = [[box(0, 0, 50, 50), box(12, 12, 38, 38)]]
ALL = [7] * 5
check('own', '3 a hole', one.map_of_numbers([(HOLE, 7)], 10, 'cut', 'centre')['values'],
      [ALL, [7, None, None, None, 7], [7, None, None, None, 7], [7, None, None, None, 7], ALL])
check('own', '3 the edge of a hole', one.map_of_numbers([(HOLE, 7)], 10, 'cut', 'touched')['values'],
      [ALL, ALL, [7, 7, None, 7, 7], ALL, ALL])
LOW = ([[[(0, 0)], [(30, 30)]]], None)    # sets the map, and takes nothing with `centre`
for name, ring, touched in (('a point', [(15, 15)], [(1, 1)]), ('a point on a side', [(10, 15)], []),
                            ('a line of two corners', [(5, 5), (15, 25)], [(2, 0), (1, 0), (1, 1), (0, 1)]),
                            ('through a corner of pixels', [(5, 5), (25, 25)], [(2, 0), (1, 1), (0, 2)]),
                            ('with its end inside', [(10, 15), (12, 15)], [(1, 1)]),
                            ('no corner', [], [])):
    got = one.map_of_numbers([LOW, ([[ring]], 1)], 10, 'cut', 'touched')['values']
    check('own', f'3 {name}', sorted((r, c) for r in range(3) for c in range(3) if got[r][c] == 1), sorted(touched))
    got = one.map_of_numbers([LOW, ([[ring]], 1)], 10, 'cut', 'centre')['values']
    check('own', f'3 {name}, centre', got, [[None] * 3] * 3)
WIDE = [[box(0, 0, 10**5, 10**4)]]
check('own', '3 pixels', [one.size_of_map([(WIDE, 1)], 1, 'cut')[:2],
                          why(one.size_of_map, [([[box(0, 0, 10**5 + 1, 10**4)]], 1)], 1, 'cut')], [(10**4, 10**5), 'Large'])
check('own', '3 limits', [why(one.size_of_map, [(WIDE, v)], side, 'whole') for v, side in
                          ((10**15, 1), (-10**15, 1), (10**15 + 1, 1), (-10**15 - 1, 1), (1, D), (1, D + 1))],
      ['accepted', 'accepted', 'Value', 'Value', 'accepted', 'Side'])
for reason, outlines, side in (('Corner', [([[[(0, 61 * D)]]], 10**16)], 10), ('Value', [([], 10**16)], 10), ('Empty', [([], 1)], 10),
                               ('Small', [([[box(0, 0, 9, 10**12)]], 1)], 10), ('Large', [([[box(0, 0, 10**6, 10**6)]], 1)], 10)):
    check('own', f'3 order, {reason}', why(one.map_of_numbers, outlines, side, 'cut', 'centre'), reason)

# ---- section 4
S, L, H = ('Sandstone', 'Sandstone', 'Eocene', 1200), ('Limestone', 'Limestone', 'Eocene', 600), ('Shale', 'Shale', 'Eocene', 400)
RECOMMENDED, CODE = ('word', 1, 1), ('part', 0, 0)


def rock(name, aquifers, how=RECOMMENDED, group='QQ', age='ZZ', may=None):
    may = range(1, len(aquifers) + 1) if may is None else may
    got = one.class_of_rock((group, name, age), aquifers, may, *how)
    return got['number'], got['score'], got['rock_class'], got['open']


NOTHING = 0, 0, None, False
check('example', '4.1', [rock('SHALE AND LIMESTONE', [S, L, H], how) for how in (RECOMMENDED, CODE)],
      [(2, 2, 3, False), (1, 2, 2, True)])
check('example', '4.2', [rock('Sand', [S, ('Alluvium', 'Sand', None, 2200)], how) for how in (RECOMMENDED, CODE)],
      [(2, 1, 1, False), (1, 2, 2, False)])
check('example', '4.3', [rock('LIMESTONE (LIMESTONE)/SANDSTONE', [S, L], how) for how in (RECOMMENDED, CODE)],
      [(1, 2, 2, True), (2, 4, 3, False)])
check('example', '4.4', [rock('QX', [S], how, age='EOCENE') for how in (RECOMMENDED, CODE)], [NOTHING] * 2)
check('example', '4.4 age', rock('SHALE LIMESTONE', [L, ('Shale', 'Shale', 'Jurassic', 1200)], age='Jurassic'), (2, 3, 2, False))
check('example', '4.5', [one.class_of_factor(v) for v in (0, 999, 1000, 1500, 1501, None)], [3, 3, 2, 2, 1, None])
check('example', '4.6', [rock('QX', [(None, 'Rock', None, 2000)], how, None, None) for how in (RECOMMENDED, CODE)], [NOTHING] * 2)
check('example', '4.7', rock('SHALE', [H, L], may=[2]), NOTHING)
check('example', '4.8', [why(rock, 'x', [(None, None, None, v)], may=[]) for v in (10_001, 10_000, -1, 0, None)],
      ['Factor', 'accepted', 'Factor', 'accepted', 'accepted'])
check('example', '4.8 May', why(rock, 'x', [(None, None, None, 10_001)], may=[1_000_001]), 'May')
K = 'Shale', 'Shale', 'Eocene', 1200
check('example', '4.9', [rock('SHALE', [H, K], may=may) for may in ([1], [1, 2], [1, 1, 7])], [(1, 2, 3, False), (1, 2, 3, True), (1, 2, 3, False)])
NONE = 'Shale', 'Shale', 'Eocene', None
check('example', '4.10', [rock('SHALE', [NONE, H]), rock('SHALE', [NONE, NONE])], [(1, 2, None, True), (1, 2, None, False)])
check('example', '4.11', rock('SHALE\tLIMESTONE', [L, H]), NOTHING)
check('example', '4.12', [rock('SHALE', [H], how, age='EOCENE OF EOCENE') for how in (RECOMMENDED, CODE)], [(1, 3, 3, False), (1, 4, 3, False)])
check('example', '4.13', [rock('SANDSTONE', [('Sand/stone', 'Sand/stone', 'Eocene', 5)], how) for how in (RECOMMENDED, CODE)], [NOTHING] * 2)
check('text', '4 a no-break space', one.words_of('a\u00a0b\tc d'), ['a\u00a0b\tc', 'd'])
FULL, OVER = 'x' * 10_000, 'x' * 10_001
check('own', '4 long texts', [[why(one.class_of_rock, [t if j == k else None for j in range(3)], [], [], *CODE) for k in range(3)] +
                              [why(one.class_of_rock, [None] * 3, [(*[t if j == k else None for j in range(3)], 5)], [], *CODE) for k in range(3)] for t in (FULL, OVER)],
      [['accepted'] * 6, ['Long'] * 6])
check('own', '4 long lists', [why(one.class_of_rock, [None] * 3, *c, *CODE) for c in (([S] * 10**6, []), ([S] * (10**6 + 1), []), ([], [1] * 10**6), ([], [1] * (10**6 + 1)))],
      ['accepted', 'Long'] * 2)
check('own', '4 May', [why(rock, 'x', [S], may=[k]) for k in (10**6, -10**6, 0, 10**6 + 1, -10**6 - 1)], ['accepted'] * 3 + ['May'] * 2)
in_order(one.class_of_rock, ('Long', dict(rock=(OVER, None, None)), dict(rock=(None,) * 3)), ('May', dict(may=[10**7]), dict(may=[])),
         ('Factor', dict(aquifers=[(None, None, None, -1)]), dict(aquifers=[], how='word', skip=0, once=0)))
check('text', '4 Sandstones', [rock('Sandstones', [S], how) for how in (RECOMMENDED, CODE)], [NOTHING] * 2)
check('own', '4 words', one.words_of('A,b/C\\d(e)f&g*h-I  j.k_L\u00c4'), list('abcdefghi') + ['j.k_l\u00c4'])
check('own', '4 each small word', [one.hits(w, 'and in of or to with', 'word', 1, 0) for w in one.SMALL_WORDS + ('the',)], [0] * 7)
check('own', '4 the words of the aquifer are not skipped', one.hits('AND', 'and', 'word', 0, 0), 1)
check('own', '4 skip and once', [one.hits('a of a', 'a of a', 'word', skip, once) for skip, once in product((0, 1), (0, 1))], [3, 2, 2, 1])
check('own', '4 part across words', one.hits('fine', 'of inert (fi-ne) Fines', 'part', 0, 0), 1)
check('own', '4 four hits', rock('b', [('a b', 'a b', None, 1200)], group='a'), (1, 4, 2, False))
check('own', '4 which hits', [rock(n, [(p, m, None, 1)], group=g)[1] for g, n, p, m in
                              (('a', None, 'a', None), (None, 'a', None, 'a'), (None, 'a', 'a', None), ('a', None, None, 'a'))], [1] * 4)
check('own', '4 the age decides', rock('a', [('a', None, 'x', 1), ('a', None, 'y', 1200)], age='y'), (2, 2, 2, False))
check('own', '4 a tie with a missing factor', [rock('a', [('a', None, None, x), ('a', None, None, y)]) for x, y in ((None, 5), (5, None), (None, None))],
      [(1, 1, None, True), (1, 1, 3, True), (1, 1, None, False)])
check('own', '4 a tie with one that is out', rock('a', [('a', None, None, 5), ('q', None, 'zz', 1200)]), (1, 1, 3, False))
check('own', '4 a tie with one that is not allowed', rock('a', [('a', None, None, 5), ('a', None, None, 1200)], may=[1]), (1, 1, 3, False))

# ---- section 5


def potentials(densities, rock, lineament=0, limits='own'):
    return one.potential([(1, d, lineament, rock) for d in densities], limits)


for k, expected in ((1, [1, 1, 1, 1, 2, 2]), (2, [1, 1, 2, 2, 3, 3]), (3, [2, 2, 3, 3, 3, 3])):
    check('example', f'5.1 rock {k}', potentials([0, 334, 335, 667, 668, 1000], k), expected)
check('example', '5.2', potentials([0, 1000], 3, 1), [1, 1])
check('example', '5.3', potentials([7, 7, 7], 3), [2, 2, 2])
OUT = [(0, 0, 0, 2), (1, 500, 0, 2), (1, 1000, 0, 2)]
check('example', '5.4', [one.potential(OUT, limits) for limits in ('own', (0, 1000))], [[None, 1, 3], [None, 2, 3]])
check('example', '5.5', potentials([-5, 9, 5], 2, 0, (5, 5)), [1, 3, 1])
check('example', '5.6', one.potential([(1, None, 0, 1), (1, 5, None, 1), (1, 5, 0, None), (1, None, 1, 1), (1, 5, 1, None)], 'own'),
      [None] * 5)
check('example', '5.7', why(one.potential, [], (2, 1)), 'Limits')
BEYOND = 10**15 + 1
check('example', '5.7 more', [why(one.potential, [(0, BEYOND, 0, 1)], limits) for limits in ((BEYOND, 1), 'own', (2, 1))], ['Bounds', 'Density', 'Limits'])
check('example', '5.8', [one.potential(first + [(1, 500, 0, 2), (1, 1000, 0, 2)], 'own') for first in ([(1, 0, 0, None)], [(1, 0, None, 1)], [])],
      [[None, 2, 3], [None, 2, 3], [1, 3]])
check('own', '5 bounds', [why(one.potential, [], limits) for limits in ((-BEYOND + 1, BEYOND - 1), (-BEYOND, 0), (0, BEYOND), (0, -BEYOND), (3, 3))],
      ['accepted', 'Bounds', 'Bounds', 'Bounds', 'accepted'])
check('own', '5 densities', [why(one.potential, [(1, d, None, None)], 'own') for d in (BEYOND - 1, 1 - BEYOND, -BEYOND)], ['accepted', 'accepted', 'Density'])
check('own', '5 Long', [why(one.potential, Claimed(n), limits) for n, limits in ((10**9, 'own'), (10**9 + 1, 'own'), (10**9 + 1, (BEYOND, 0)))], ['accepted', 'Long', 'Long'])
check('own', '5 limits from pixels without rock', one.potential([(1, 0, 0, None), (1, 500, 0, 2), (1, 1000, None, 2)], 'own'), [None, 2, None])
check('own', '5 empty', [one.potential([], 'own'), one.potential([(0, 5, 0, 1)], 'own')], [[], [None]])
check('own', '5 above and below the limits', potentials([-10**9, 10**9], 1, 0, (0, 10)), [1, 2])

# ---- section 6


def classes(tangents, its_potential, gap='leave', top='own'):
    return one.clart([(1, its_potential, F(t)**2) for t in tangents], gap, top)


SLOPES = ['1', '0.2', '0.2001', '0.2499', '0.25', '0.3', '0.3001']
for k, expected in ((1, [5, 1, 0, 0, 4, 4, 5]), (2, [5, 2, 2, 2, 4, 4, 5]), (3, [5, 3, 0, 0, 4, 4, 5])):
    check('example', f'6.1 potential {k}', classes(SLOPES, k), expected)
check('example', '6.2', classes(SLOPES, 1, 'fill'), [5, 1, 1, 1, 4, 4, 5])
check('example', '6.3', classes(['0', '0'], 3), [3, 3])
check('example', '6.4', [classes(['0.1', '3'], 1), classes(['0.1', '0.4'], 1), classes(['0.1', '3'], 1, top=4000),
                         classes(['0.1', '0.4'], 1, top=4000)], [[1, 5], [4, 5], [4, 5], [4, 5]])
check('example', '6.5', one.clart([(0, 1, 1), (1, 1, F(1, 100))], 'leave', 'own'), [None, 5])
T = one.slope_squares(2, 3, [[0, 300, 1200]] * 2, [30_000] * 2, [30_000] * 2)
check('example', '6.6', T, [[F(1, 100), F(1, 25), F(9, 100)]] * 2)
check('example', '6.6 classes', one.clart([(1, 1, t) for row in T for t in row], 'leave', 'own'), [5] * 6)
check('example', '6.7', [one.clart(first + [(1, 1, F(1, 100))], 'leave', 'own') for first in ([(1, None, 1)], [])], [[None, 1], [5]])
STEEP = [[10**6, -10**5], [-10**5, -10**5]]
T = one.slope_squares(2, 2, STEEP, [1000] * 2, [1000] * 2)[0][0]
check('example', '6.8', [T, why(one.clart, [(1, 1, T)], 'leave', 'own'), why(one.clart, [(0, None, 242_000_001)], 'leave', 'own'),
                         why(one.clart, [(1, 1, 242_000_001)], 'leave', 1_000_001), why(one.slope_squares, 1, 1, [[1_000_001]], [1000], [1000])],
      [242_000_000, 'accepted', 'Slope', 'Top', 'Height'])
check('own', '6 ranges of T', [why(one.clart, [(1, 1, t)], 'leave', 'own') for t in
                               (F(1, 16 * 10**24), F(1, 16 * 10**24 + 1), F(2, 32 * 10**24), F(-1, 5), 242_000_000 + F(1, 10**9))],
      ['accepted', 'Slope', 'accepted', 'Slope', 'Slope'])
check('own', '6 Long', [why(one.clart, Claimed(n), 'leave', top) for n, top in ((10**9, 5), (10**9 + 1, 5), (10**9 + 1, -1))], ['accepted', 'Long', 'Long'])
check('own', '6 the steepest without a potential', one.clart([(1, None, 1), (1, 1, F(1, 100))], 'leave', 'own'), [None, 1])
check('own', '6 top 0', classes(['0', '0.0001'], 2, top=0), [2, 5])
check('own', '6 missing', one.clart([(1, None, 0), (1, 2, None), (0, 2, 0)], 'fill', 5), [None] * 3)
check('own', '6 empty', one.clart([], 'fill', 'own'), [])
check('own', '6 Top', [why(classes, [], 1, top=v) for v in (-1, 0, 1_000_000, 1_000_001)], ['Top', 'accepted', 'accepted', 'Top'])
check('own', '6 heights', one.slope_squares(3, 3, [[0, None, 240], [0, 120, 0], [None, 360, 0]], [4000, 8000, 12_000], [2400, 2000, 2400]),
      [[None, None, None], [F(9, 400), F(36, 25), F(9, 400) + F(9, 25)], [None, F(9, 100) + 1, F(9, 100)]])
check('own', '6 one row', one.slope_squares(1, 2, [[0, 5]], [1000], [1000]), [[None, None]])

def refusals_of_heights(function):
    ground = dict(H=1, W=1, heights=[[0]], east=[1000], south=[1000])
    check('own', f'{function.__name__}, limits', [why(function, **{**ground, **c}) for c in (
        dict(H=0), dict(H=40_001), dict(W=0), dict(W=40_001), dict(south=[]), dict(east=[999]), dict(south=[1_000_001]), dict(east=[1_000_000]),
        dict(heights=[[0, 0]]), dict(heights=[]), dict(heights=[[-100_001]]), dict(heights=[[1_000_001]]), dict(heights=[[-100_000]]), dict(heights=[[1_000_000]]))],
        ['Size'] * 4 + ['Lists', 'Ground', 'Ground', 'accepted', 'Map', 'Map', 'Height', 'Height', 'accepted', 'accepted'])
    wide = function(1, 40_000, [[0] * 40_000], [1000], [1000])
    check('own', f'{function.__name__}, the widest map', wide == [[None] * 40_000], True)
    in_order(function, ('Size', dict(W=0), dict(H=1, W=1)), ('Lists', dict(south=[]), dict(south=[1000])),
             ('Ground', dict(east=[0]), dict(east=[1000])), ('Height', dict(heights=[[-10**6]]), dict(heights=[[0]])))
    check('own', f'{function.__name__}, order, Map', why(function, 1, 1, [[-10**6, 0]], [1000], [1000]), 'Map')


refusals_of_heights(one.slope_squares)

# ---- section 7
check('example', '7.3 tab', why(one.yields, ['Upto 2%\t'], 'top'), ('Text', 1))
check('example', '7.4', [why(one.yields, [' ' * 10_001], 'top'), one.yields([' ' * 10_000], 'top')], ['Long', [None]])
check('own', '7 Long', [why(one.yields, texts, 'top') for texts in ([None] * 10**6, [None] * (10**6 + 1), ['x', ' ' * 10_001], ['Upto 2%'.ljust(10_001)])],
      ['accepted', 'Long', 'Long', 'Long'])
check('example', '7.1', one.yields(['Upto 2%', ' 2-3% ', '8 - 18%', '-', None, 'Not Explored', '0.08', 'Upto 5-2%'], 'top'),
      [200, 300, 1800, None, None, None, 800, 500])
check('example', '7.2', one.yields(['Upto 2%', '2-3%', '8 - 18%', '1-1.5%', '1-2.5'], 'middle'), [200, 250, 1300, 125, 175])
check('example', '7.3', [why(one.yields, ['-', '2 - 3%', 'x'], 'top'), why(one.yields, ['upto 2%'], 'top')], [('Text', 2), ('Text', 1)])
check('text', '7 the table', [len(one.YIELDS), all(sum(v) % 2 == 0 for v in one.YIELDS.values() if len(v) == 2),
                              [sum(len(v) == n for v in one.YIELDS.values()) for n in (0, 1, 2)]], [37, True, [3, 18, 16]])
ONES = {'Upto 1%': 100, 'Upto 1.2%': 120, 'Upto 1.5%': 150, 'Up to 1.5%': 150, 'Upto 2.5%': 250, 'Upto 3%': 300, 'Upto 3 %': 300,
        'Upto 3.5%': 350, 'Upto -3.5%': 350, 'Upto 4%': 400, 'Upto 5%': 500, 'Upto 6%': 600, 'Upto 8%': 800, 'Upto 9%': 900, 'Upto 15%': 1500}
check('text', '7 numbers', [one.yields(list(ONES), take) for take in ('top', 'middle')], [list(ONES.values())] * 2)
for low, highs in (('6', (8, 10, 12, 15, 16)), ('8', (10, 12, 15, 16, 18, 20))):
    texts = [f'{low} - {high}%' for high in highs]
    check('text', f'7 from {low}', [one.yields(texts, 'top'), one.yields(texts, 'middle')],
          [[100 * high for high in highs], [50 * (int(low) + high) for high in highs]])
check('text', '7 small ranges', [one.yields(['1-1.5%', '1-2%', '1-2.5', '1.5-2%'], take) for take in ('top', 'middle')],
      [[150, 200, 250, 200], [125, 150, 175, 175]])
check('own', '7 blanks and nothing', [one.yields(['   ', ''], 'top'), one.yields([], 'middle')], [[None, None], []])

# ================================================================ rule 2

# ---- section 2
for name, pair, expected in (
        ('1', (0, 1), (0, 0)), ('1', (1, 0), (2, 90_000)), ('1', (0, -1), (4, 180_000)), ('1', (-1, 0), (6, 270_000)),
        ('2', (1, 1), (1, 45_000)), ('2', (1, -1), (3, 135_000)), ('2', (-1, -1), (5, 225_000)), ('2', (-1, 1), (7, 315_000)),
        ('3', (2, 5), (0, 21_801)), ('3', (5, 12), (1, 22_620)), ('3', (12, 5), (1, 67_380)), ('3', (5, 2), (2, 68_199)),
        ('3', (-2, 5), (0, 338_199)), ('3', (-5, 12), (7, 337_380)), ('4', (-1, 10**9), (0, 0))):
    check('example', f'II 2.{name} {pair}', two.direction_of(*pair), (*expected, 1))
for pair, allowed in (((1, 114_591), [(0, 1, 1)]), ((1, 114_592), [(0, 0, 1)]), ((2, 229_183), [(0, 1, 1), (0, 0, 0)])):
    check('example', f'II 2.6 {pair}', two.direction_of(*pair) in allowed, True)
for below in (1, 359_999):   # far closer to the half steps 1.0005 and 359.9995 than any height can be
    low, high = F(2 * below + 1, 2000) - F(1, 10**30), F(2 * below + 1, 2000) + F(1, 10**30)
    keep, two.aspect_bounds = two.aspect_bounds, lambda X, Y: (low, high)
    check('text', 'II 2 not sure', two.direction_of(-1, 10**9)[1:], (below, 0))
    two.aspect_bounds = keep
check('example', 'II 2.1 flat', two.direction_of(0, 0), 'flat')


def facing(heights, east=30_000, south=30_000):
    n = len(heights)
    return two.directions(n, len(heights[0]), heights, [east] * n, [south] * n)


NORTH, WEST = (0, 0, True), (6, 270_000, True)
check('example', 'II 2.5', facing([[0] * 3, [0] * 3, [100] * 3]), [['flat'] * 3, [NORTH] * 3, [NORTH] * 3])
check('example', 'II 2.7', [facing([[0, 100, 200]] * 2), facing([[0, 100, 200]])], [[[WEST] * 3] * 2, [[None] * 3]])
low, high = two.pi_bounds()
check('own', 'II 2 pi', low < F(314159265358979323847, 10**20) and F(314159265358979323846, 10**20) < high and high - low < F(1, 10**17), True)
# A second way to the aspect, with 64-bit numbers. No angle here is so near to a half that they could err.
different = []
for X, Y in product(range(-12, 13), repeat=2):
    if (X, Y) != (0, 0):
        angle = degrees(atan2(X, Y)) % 360
        expected = int(angle * 1000 + 0.5) % 360_000
        if two.direction_of(X, Y) != (int((angle + 22.5) // 45) % 8, expected, True):
            different.append((X, Y))
check('own', 'II 2 all pairs to 12', different, [])
check('own', 'II 2 missing', facing([[None, 0, None], [5, 0, 9], [0, None, 0]]),
      [[None, None, None], [(3, 135_000, True), WEST, (5, 225_000, True)], [None, None, None]])
check('own', 'II 2 other sizes', two.directions(2, 2, [[0, 100], [0, 100]], [1000, 2000], [1000, 1000]), [[WEST] * 2] * 2)
check('own', 'II 2 sizes matter', two.directions(2, 2, [[0, 100], [100, 200]], [2000, 1000], [2000, 5000])[0][0], (7, 315_000, True))
check('own', 'II 2 the size of its own row', [two.directions(2, 2, [[0, 100], [100, 200]], [2000, 1000], [2000, 5000])[1][0]], [(6, 281_310, True)])
check('own', 'II 2 middle and end', facing([[0, 0, 0], [0, 0, 300], [0, 0, 0]])[1][1:], [WEST, WEST])
refusals_of_heights(two.directions)

# ---- section 3
U = 10**6                                  # a unit, in millionths


def of(values, zero='value', percents=(), weights=None):
    values = [None if v is None else int(F(v) * U) for v in values]
    got = two.figures(values, weights or [1] * len(values), zero, percents)
    return got['percentiles'] if percents else (got['count'], got['known'], got['mean'], got['smallest'])


check('example', 'II 3.1', [of(['6.2', 0, '6.4', None], zero) for zero in ('missing', 'value')],
      [(2, 500_000, 63_000, 6_200_000), (3, 750_000, 42_000, 0)])
check('example', 'II 3.2', of([1, 2], weights=[3, 1])[2], 12_500)
check('example', 'II 3.3', [of(['1', '1.0001'])[2], of(['-1', '-1.0001'])[2]], [10_001, -10_000])
check('example', 'II 3.4', [of([]), of([None, None])], [(0, None, None, None), (0, 0, None, None)])
check('example', 'II 3.5', of([40, 10, 30, 20], percents=[0, 5, 10, 50, 90, 95, 100]), [100_000, 115_000, 130_000, 250_000, 370_000, 385_000, 400_000])
check('example', 'II 3.6', [of([7, None], percents=[0, 37, 100]), of([None], percents=[0, 100])], [[70_000] * 3, [None] * 2])
check('example', 'II 3.8', [of([0, '0.0001'], percents=[50]), of([0, '0.000098'], percents=[50])], [[1], [0]])


def winner(codes, listed='before', weights=None, zero='missing', table=(1, 2, 3)):
    return two.most_frequent(codes, weights or [1] * len(codes), table, zero, listed)


check('example', 'II 3.7', [why(two.figures, [None], [w], 'value', [p]) for w, p in ((0, 50), (1, 101), (0, 101))], ['Weight', 'Percent', 'Weight'])
check('text', 'II 3 a percent that is not whole', why(two.figures, [1], [1], 'value', [F(5, 2)]), 'Percent')
check('own', 'II 3 order, Size', [why(two.figures, Claimed(10**9 + 1, [10**14]), Claimed(10**9 + 1, [0]), 'value', [101]),
                                 why(two.most_frequent, Claimed(10**9 + 1), Claimed(10**9 + 1, [0]), [1], 'value', 'after')], ['Size'] * 2)
check('example', 'II 3.9', [winner([3, 3, 1, 1]), winner([9, 9, 9, 2]), winner([9, 9, 9, 2], 'after'), winner([1, 2, 3], weights=[5, 3, 3]),
                            winner([0, None])], [1, 2, None, 1, None])
check('own', 'II 3 weights add up', winner([1, 2, 1], weights=[2, 3, 2]), 1)
check('own', 'II 3 a tie with a code out of the table', [winner([0, 1], listed, zero='value') for listed in ('before', 'after')], [1, None])
check('own', 'II 3 no pixel', winner([], 'after'), None)
check('own', 'II 3 weights play no part in a percentile', of([1, 2, 3], percents=[50], weights=[1, 1, 10**12]), [20_000])
check('own', 'II 3 rounded once', of(['0.00005', '0.00004', '0.00004'])[2], 0)
check('own', 'II 3 known with weights', of([None, 0, 5], 'missing', weights=[1, 1, 1])[:2], (1, 333_333))
check('own', 'II 3 a negative smallest', of([-5, -7, 0])[3], -7 * U)


for n, reason in ((10**9, 'accepted'), (10**9 + 1, 'Size')):
    check('own', 'II 3 Size', why(two.figures, Claimed(n, [1]), Claimed(n, [1]), 'value', []), reason)
check('own', 'II 3 limits', [why(two.figures, [v], [w], 'value', [p]) for v, w, p in (
    (10**13, 1, 0), (-10**13, 10**12, 100), (10**13 + 1, 1, 0), (-10**13 - 1, 1, 0), (1, 0, 0), (1, 10**12 + 1, 0), (1, 1, -1), (1, 1, 101),
    (None, 0, 0), (10**14, 0, 101), (10**14, 1, 101))], ['accepted'] * 2 + ['Value'] * 2 + ['Weight'] * 2 + ['Percent'] * 2 + ['Weight', 'Weight', 'Value'])
check('own', 'II 3 limits of codes', [why(winner, [v]) for v in (10**6, -10**6, 10**6 + 1, -10**6 - 1)], ['accepted'] * 2 + ['Value'] * 2)

# ---- section 4
DRAINS = 'from0', 'from1', 'turned'
NO_SOIL = {name: [] for name in two.SOIL_MEANS + two.SOIL_CLASSES}


def soil(name, values, drains='from0', listed='before'):
    return two.soil({**NO_SOIL, name: values}, drains, listed)[name]


check('example', 'II 4.1', soil('topsoil pH', [2 * U, 0, 3 * U]), 25_000)
check('example', 'II 4.2', [soil('drainage', [0, 0, 4], d) for d in DRAINS[:2]], ['Excessively drained', 'Moderately well drained'])
check('example', 'II 4.3', [soil('drainage', [5], d) for d in DRAINS], ['Poorly drained', 'Imperfectly drained', 'Well drained'])
check('example', 'II 4.4', soil('available water', [7, 7]), 0)
check('example', 'II 4.5', soil('subsoil texture', [13] * 7 + [3] * 3), 'Sand')
for d in DRAINS:
    check('text', f'II 4 no soil, {d}', two.soil(NO_SOIL, d, 'after'), dict.fromkeys(NO_SOIL))
    check('text', f'II 4 every drainage, {d}', [soil('drainage', [k], d) for k in range(9)],
          {'from0': [*two.DRAINED, None, None], 'from1': [None, *two.DRAINED, None], 'turned': [None, *two.DRAINED[::-1], None]}[d])
check('text', 'II 4 water', [soil('available water', [k]) for k in range(9)], [None, 150, 125, 100, 75, 50, 15, 0, None])
check('text', 'II 4 topsoil', [soil('topsoil texture', [k]) for k in range(5)], [None, 'Coarse', 'Medium', 'Fine', None])
check('text', 'II 4 subsoil', [soil('subsoil texture', [k]) for k in range(15)],
      [None, 'Clay (heavy)', 'Silty clay', 'Clay', 'Silty clay loam', 'Clay loam', 'Silt', 'Silt loam', 'Sandy clay', 'Loam', 'Sandy clay loam',
       'Sandy loam', 'Loamy sand', 'Sand', None])
check('example', 'II 4.6', [soil('topsoil texture', [9, 9, 9, 2], listed=x) for x in ('before', 'after')], ['Medium', None])
check('example', 'II 4.7', why(two.soil, {**NO_SOIL, 'topsoil pH': [10**13 + 1], 'drainage': [1_000_001]}, 'from0', 'after'), 'Value')
check('own', 'II 4 order, Size', why(two.soil, {**NO_SOIL, 'topsoil pH': [10**13 + 1], 'drainage': Claimed(10**9 + 1)}, 'from0', 'after'), 'Size')
check('own', 'II 4 listed', [soil('topsoil texture', [9, 9, 2], listed=x) for x in ('before', 'after')], ['Medium', None])
check('own', 'II 4 0 is no drained class but with from0, also with after', [soil('drainage', [0, 0, 4], d, 'after') for d in DRAINS],
      ['Excessively drained', 'Moderately well drained', 'Moderately well drained'])
check('own', 'II 4 0 is no soil, also with after', soil('subsoil texture', [0, 0, 2], listed='after'), 'Silty clay')
check('own', 'II 4 every mean', two.soil({**NO_SOIL, **{name: [0, U] for name in two.SOIL_MEANS}}, 'from0', 'before'),
      {**dict.fromkeys(NO_SOIL), **dict.fromkeys(two.SOIL_MEANS, 10_000)})
check('own', 'II 4 Value', [why(soil, name, [v]) for name, v in (('topsoil pH', 10**13 + 1), ('drainage', 10**6 + 1), ('subsoil pH', 10**6 + 1))],
      ['Value', 'Value', 'accepted'])

# ---- section 5
got = two.nutrients({**dict.fromkeys(two.NUTRIENTS, []), 'N': [0, 0, 50 * U], 'K': [None]})
check('example', 'II 5', [got['N']['count'], got['N']['mean'], got['N']['percentiles'][9], got['N']['percentiles'][5]], [3, 166_667, 400_000, 0])
check('example', 'II 5 known', got['N']['known'], 10**6)
more = two.nutrients({**dict.fromkeys(two.NUTRIENTS, []), 'N': [0, None, 0, 50 * U]})
check('example', 'II 5 with a missing pixel', more['N'], {**got['N'], 'known': 750_000})
check('example', 'II 5 one missing pixel', got['K'], dict(count=0, mean=None, percentiles=[None] * 11, known=0))
check('own', 'II 5 order, Size', why(two.nutrients, {**dict.fromkeys(two.NUTRIENTS, []), 'N': [10**14], 'OC': Claimed(10**9 + 1)}), 'Size')
check('text', 'II 5 nothing known', [got['K'], got['P']], [dict(count=0, mean=None, percentiles=[None] * 11, known=share) for share in (0, None)])
got = two.nutrients({**dict.fromkeys(two.NUTRIENTS, []), 'OC': [v * U for v in range(101)]})['OC']
check('text', 'II 5 which percentiles', got['percentiles'], [10_000 * p for p in (5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95)])

# ---- section 6
NO_SITE = {name: [] for name in (*two.SITE_MEANS, *two.SOIL_MEANS, *two.SOIL_CLASSES, 'direction', *two.DISTANCES)}


def site(name, pixels, drains='from0'):
    return two.site({**NO_SITE, name: [p if isinstance(p, tuple) else (p, 1) for p in pixels]}, drains)[name]


check('example', 'II 6.1', [site('direction', v) for v in ([0, 0, 7], [1, 7])], [0, 1])
check('example', 'II 6.2', [site('direction', v) for v in (['flat', 'flat', 4], ['flat', None], [None], [])], [4, 'flat', None, None])
check('example', 'II 6.3', site('direction', [(1, 2), (5, 3), (1, 2)]), 1)
check('example', 'II 6.4', site('subsoil texture', [(13, 70), (3, 30)]), 'Sand')
check('example', 'II 6.5', site('topsoil pH', [(6_400_000, 40), (0, 60)]), dict(mean=64_000, known=400_000))
check('example', 'II 6.6', [site('settlements', v) for v in ([0, 40 * U], [12_000_500, 40 * U], [None, 40 * U], [None, None])], [0, 12_001, 40_000, None])
check('example', 'II 6.7', [why(two.site, {**NO_SITE, 'rain': [(10**13 + 1, 1)], 'settlements': [(5, 0)]}, 'from0'), why(site, 'direction', [8])], ['Weight', 'Value'])
check('own', 'II 6 order, Size', why(two.site, {**NO_SITE, 'rain': [(1, 0)], 'roads': Claimed(10**9 + 1)}, 'from0'), 'Size')
check('text', 'II 6.5 with 0 as a value', two.figures([6_400_000, 0], [40, 60], 'value', [])['mean'], 25_600)
check('text', 'II 6 no pixel', two.site(NO_SITE, 'turned'),
      {name: dict(mean=None, known=None) if name in two.SITE_MEANS + two.SOIL_MEANS else None for name in NO_SITE})
check('text', 'II 6 0 in the means', [site(name, [0, U])['mean'] for name in two.SITE_MEANS + two.SOIL_MEANS], [5000] * 6 + [10_000] * 8)
check('own', 'II 6 distances', [site(name, [None, 2500, 9000]) for name in two.DISTANCES] + [site('roads', [v, None]) for v in (0, 499, 1499)],
      [3, 3, 3, 0, 0, 1])
check('own', 'II 6 before', site('topsoil texture', [(9, 5), (3, 2)]), 'Fine')
check('own', 'II 6 drains', [site('drainage', [(0, 5), (4, 2)], d) for d in DRAINS], ['Excessively drained', 'Moderately well drained', 'Moderately well drained'])
check('own', 'II 6 Weight before Value', why(two.site, {**NO_SITE, 'rain': [(10**14, 1)], 'roads': [(5, 0)]}, 'from0'), 'Weight')
check('own', 'II 6 Value', [why(site, *c) for c in (('roads', [10**13 + 1]), ('drainage', [10**6 + 1]), ('direction', [8]), ('direction', [-1]))], ['Value'] * 4)

# ---- section 7


def marked(variable, text, drains='from0'):
    return [code for code, mark in two.profile(variable, text, drains) if mark]


check('example', 'II 7.1', [two.profile('topsoil', t, 'from1') for t in ('Coarse', 'Coarse,Medium')],
      [[(1, 1), (2, 0), (3, 0)], [(1, 1), (2, 1), (3, 0)]])
check('example', 'II 7.2', [why(two.profile, *c, 'from0') for c in (('topsoil', 'coarse'), ('topsoil', ' , '), ('slope', ''))],
      [('Name', 1), 'Empty', 'Variable'])
check('example', 'II 7.2 more', [why(two.profile, 'topsoil', t, 'from0') for t in (', ,Fine,x', 'Coarse\t', ' ' * 10_001)], [('Name', 2), ('Name', 1), 'Long'])
check('own', 'II 7 Long', [why(two.profile, *c, 'from0') for c in (('topsoil', 'Fine'.ljust(10_000)), ('topsoil', 'Fine'.ljust(10_001)), ('slope', ' ' * 10_001), ('slope', ' ' * 10_000))],
      ['accepted', 'Long', 'Long', 'Variable'])
check('example', 'II 7.3', two.profile('land', 'Flooded vegetation', 'from0'), [(k, int(k == 6)) for k in range(5, 13)])
check('example', 'II 7.3 snow', two.profile('land', 'Snow and ice', 'from0'), [(k, 0) for k in range(5, 13)])
check('example', 'II 7.4', marked('water', '150, 0'), [1, 7])
check('example', 'II 7.5', [marked('drainage', 'Well drained', d) for d in DRAINS], [[2], [3], [5]])
check('example', 'II 7.6', marked('aspect', 'North, Southwest'), [0, 5])
check('text', 'II 7 land', [marked('land', n) for n in ('Forest', 'Grassland', 'Cropland', 'Shrub and scrub', 'Bare ground')],
      [[6], [12], [5, 8, 9, 10, 11], [12], [7]])
check('text', 'II 7 aspect', [marked('aspect', n) for n in ('North', 'Northeast', 'East', 'Southeast', 'South', 'Southwest', 'West', 'Northwest')],
      [[k] for k in range(8)])
check('text', 'II 7 water', [marked('water', n) for n in ('150', '125', '100', '75', '50', '15', '0')], [[k] for k in range(1, 8)])
check('own', 'II 7 codes', [[code for code, _ in two.profile('drainage', 'Well drained', d)] for d in DRAINS],
      [list(range(7)), list(range(1, 8)), list(range(1, 8))])
check('own', 'II 7 subsoil', [marked('subsoil', n) for n in ('Clay', 'Clay (heavy)', 'Sand,Sand')], [[3], [1], [13]])
check('own', 'II 7 the place is among the names', why(two.profile, 'topsoil', ', ,Fine,,fine,x', 'from0'), ('Name', 2))

if __name__ == '__main__':
    for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'),
                       ('own', 'worked out by hand here')):
        good, bad = tally[kind]
        print(f'{good:4} of {good + bad} checks agree: {name}')
    sys.exit(any(bad for _, bad in tally.values()))
