"""All 38 worked examples of rule_2.md, section 11, and the scales of section 2. Prints
which agree."""
from near import *

good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name
          + ('' if ok else f': program {got}, rule {expected}'))


def P(x, y):
    return Fraction(x), Fraction(y)


def box(x1, y1, x2, y2):
    return [P(x1, y1), P(x2, y1), P(x2, y2), P(x1, y2)]


for y, k in (('13.5', (108_263_475, 110_634_813)), ('0', (111_319_491, 110_574_276)),
             ('60', (55_800_002, 111_412_287)), ('13.0005', (108_484_539, 110_630_490)),
             ('13.49975', (108_263_587, 110_634_811))):
    check_that(f'scales at {y}', flat_map(Fraction(y)), k + (True,))

ring_q = box('78', '13', '78.002', '13.001')
Q, H = [[ring_q]], [[ring_q, box('78.0002', '13.0002', '78.0006', '13.0006')]]
check_that('centre of Q', centre_of(Q), P('78.001', '13.0005'))
KX, KY = 108_484_539, 110_630_490

# section 3
line3 = [[P('78', '13.001000001'), P('78.002', '13.001000001')]]
line5 = [[P('78.0003', '13.0003'), P('78.0005', '13.0005')]]
for n, body, line, touches in (
        (1, Q, [[P('78.002', '13.001'), P('78.003', '13.002')]], True),
        (2, Q, [[P('78', '13.001'), P('78.002', '13.001')]], True),
        (3, Q, line3, False),
        (4, Q, [[P('78.0005', '13.0005'), P('78.0006', '13.0005')]], True),
        (5, H, line5, False)):
    check_that(str(n), on_drainage(body, [line]), touches)
far = distance2(Q, 'line', line3, KX, KY)
check_that('3 0.11 mm', root(far * 100**2), 11)
check_that('5 distance', body_line_distance(H, line5), 10_848)


# section 4
def level(mm, **fields):
    """A level line so many mm north of Q."""
    y = Fraction('13.001') + Fraction(mm, KY)
    return {'kind': 'line', 'shape': [[(Fraction(78), y), (Fraction('78.002'), y)]], **fields}


def kind_of(rivers, canals, **args):
    a = river_or_canal(Q, rivers, canals, **args)
    return a['type'], a['match']


a, b = level(400_000, name='A'), level(100_000, name='B')
nameless, p = level(100_000), level(200_000, name='P')
check_that('6', kind_of([level(500_000)], []), ('river', 0))
check_that('7', kind_of([level(500_001)], []), ('individual', None))
check_that('8', kind_of([a], [level(50_000)]), ('river', 0))
check_that('9', kind_of([a, b], None, pick='nearest'), ('river', 1))
check_that('10', kind_of([a, b], [], pick='first'), ('river', 0))
check_that('11', kind_of([nameless, p], [], unnamed='accept'), ('river', 0))
check_that('11 no name', river_or_canal(Q, [nameless, p], [])['fields']['name'], None)
check_that('12', river_or_canal(Q, [nameless, p], [], unnamed='skip')['fields']['name'], 'P')
check_that('13', kind_of([nameless], [level(300_000, name='C')], unnamed='skip'), ('canal', 0))
check_that('14', kind_of([b, level(100_000, name='B2')], []), ('river', 0))
check_that('15', kind_of([], []), ('individual', None))
check_that('16', kind_of(None, None), ('unknown', None))
check_that('17 plain', kind_of(None, [level(600_000)]), ('individual', None))
check_that('17 unknown', kind_of(None, [level(600_000)], partial='unknown'), ('unknown', None))

# section 6
YEARS = [17, 18, 19]
wet, both = [10_000, 9000, 10_000], [5000, 8000, 8000]
no = [0, 0, 0]
for n, k, kr, krz, lead, total in (
        (18, wet, both, [0, 100, 0], (18, 100), (19, 18_000)),
        (19, wet, both, no, (18, 8000), (19, 18_000)),
        (20, no, no, no, None, None),
        (21, [-1, 3000, 3000], no, no, (18, 3000), (18, 3000))):
    check_that(f'{n} lead', best_year(YEARS, k, kr, krz, 'lead'), lead)
    check_that(f'{n} sum', best_year(YEARS, k, kr, krz, 'sum'), total)


# section 7
def corner(body, parts):
    a = farthest_corner(body, parts)
    return a['corner'], a['distance']


two = Q + [[box('78.004', '13', '78.005', '13.001')]]
check_that('22', corner(Q, 'all'), (P('78', '13'), 121_773))
check_that('23 all', corner(two, 'all'), (P('78.005', '13'), 312_310))
check_that('23 first', corner(two, 'first'), (P('78', '13'), 241_471))

# section 8
GRID = tuple(Fraction(v) for v in ('78', '13.5', '0.0001', '0.0001'))
M = P('78.00025', '13.49975')
for n, water, point, D, expected in (
        (24, [(2, 2)], P('78.00021', '13.49979'), 1500, ('here', P('78.00021', '13.49979'), 0)),
        (25, [(0, 2), (2, 0)], M, 1500, ('near', P('78.00005', '13.49975'), 21_653)),
        (26, [(1, 2), (2, 1), (2, 3), (3, 2)], M, 1500, ('near', P('78.00015', '13.49975'), 10_826)),
        (27, [], M, 1500, ('none', None, -1)),
        (28, [(0, 0)], M, 30, ('none', None, -1)),
        (29, [(0, 0)], P('78.0011', '13.4989'), 1500, ('near', P('78.00005', '13.49995'), 162_534)),
        (30, [(2, 2)], P('78.0003', '13.4998'), 1500, ('near', M, 7740)),
        (31, [(2, 3)], P('78.0003', '13.4998'), 1500, ('here', P('78.0003', '13.4998'), 0))):
    one = [[2 if (r, c) in water else 6 for c in range(5)] for r in range(5)]
    a = nearest_water(point, [one], GRID, D, 1)
    check_that(str(n), (a['answer'], a['position'], a['distance'], a['reaches']), expected + (False,))
a = nearest_water(M, [[[2] + [6] * 4] + [[6] * 5] * 4], GRID, 31, 1)
check_that('28 distance, limit 31 m', f"{a['distance'] / 1000:.2f}", '30.96')

# section 9
beside = P('78.002', '13.0005')
check_that('32', watersheds_near(beside, [Q])['near'], [[0, 0]])
for mm, expected in ((1_500_000, [[0, 1_500_000]]), (1_500_001, [])):
    check_that(f'33 {mm}', watersheds_near((beside[0] + Fraction(mm, KX), beside[1]), [Q])['near'],
               expected)
check_that('34', watersheds_near(P('78.0004', '13.0004'), [H])['near'], [[0, 21_697]])

# section 5
LARGE = tuple(Fraction(v) for v in ('78', '13.5', '0.0003', '0.0003'))
orders = {'grid': LARGE, 'values': [[1, 5]], 'nodata': 255}
hole = {**orders, 'values': [[1, 255]]}
catch = {'grid': LARGE, 'values': [[9, 100]], 'nodata': None}
for n, order_map, body, pick, expected in (
        ('35', orders, [(0, 2)], 'fine', (1, 9, True)),
        ('35 coarse', orders, [(0, 2)], 'coarse', (-1, -1, None)),
        ('36', orders, [(0, 2), (0, 3)], 'fine', (5, 100, False)),
        ('37', hole, [(0, 4)], 'fine', (-1, 100, None))):
    a = order_and_catchment(order_map, catch, pick, pixels=body, grid=GRID)
    check_that(n, (a['order'], a['catchment'], a['fits']), expected)

# section 6, a layer
three = [[YEARS, wet, both, no], [YEARS, [3000, 0, 0], no, no], [YEARS, [2000, 1000, 0], no, no]]
check_that('38 top', year_of_layer(three, 'lead', 'top'), 18)
check_that('38 votes', year_of_layer(three, 'lead', 'votes'), 17)
check_that('38 no year', [year_of_layer([[YEARS, no, no, no]], s, l) for s in ('lead', 'sum')
                          for l in ('top', 'votes')], [None] * 4)
print(f'{good} agree, {bad} differ')
raise SystemExit(bad > 0)
