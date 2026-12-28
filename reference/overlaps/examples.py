"""All 47 worked examples of rule.md, section 15, and the table of K_j of section 3.
Prints which agree. With --all-strips it also shows that K_j is sure for every strip from
60 degrees south to 60 north."""
import sys

from overlaps import *

good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name
          + ('' if ok else f': program {got}, rule {expected}'))


F = Fraction


def P(x, y):
    return F(x), F(y)


def box(x1, y1, x2, y2):
    return [P(x1, y1), P(x2, y1), P(x2, y2), P(x1, y2)]


def ring(a, b):
    """The part of W from a to b of its width."""
    west, wide = F(78), F('0.01')
    return box(west + F(a) * wide, '13.001', west + F(b) * wide, '13.009')


def part(a, b):
    return [[ring(a, b)]]


for j, k in ((0, 1_230_907_202), (-1, 1_230_907_202), (1300, 1_200_148_557), (1349, 1_197_795_383),
             (1350, 1_197_746_466), (2860, 1_083_988_314), (3699, 987_894_388), (5999, 621_773_913)):
    check_that(f'K of strip {j}', K(j), k)

W = part(0, 1)
NONE = 'does not meet'


def one(layer_shape, shape=W, **named):
    """Shared area and share of a layer with one polygon."""
    a = shares_of_layer(shape, [(layer_shape, 1)], **named)
    return (a['keys'][0]['area'], a['keys'][0]['share']) if a['keys'] else NONE


check_that('1', one(W), (9_601_188_456, 1_000_000))
check_that('1 area', shares_of_layer(W, [])['area'], 9_601_188_456)
check_that('2', one(part(0, '1/2')), (4_800_594_228, 500_000))
check_that('3', one(part(1, 2)), NONE)
check_that('4', one([[box('78.01', '13.009', '78.02', '13.02')]]), NONE)
check_that('5', one([[ring(0, 1), ring('1/4', '3/4')]])[1], 500_000)
check_that('6', one([[box('77', '12', '79', '14'), ring(0, 1)]]), NONE)
check_that('7', one(part(0, '1/2') + part('1/4', '3/4')), (7_200_891_342, 750_000))
eight = [P('78', '13.001'), P('78.01', '13.009'), P('78.01', '13.001'), P('78', '13.009')]
check_that('8', one([[eight]])[1], 500_000)
check_that('9', one([[ring(0, '1/2') * 2]]), NONE)
check_that('10', one([[[P('78', '13.001'), P('78.01', '13.001'), P('78.01', '13.009')]]])[1], 500_000)
check_that('11', one([[[P('78', '13.001'), P('78.01', '13.009')]]]), NONE)
up_side = [[[P('78', '13.001'), P('78.01', '13.001'), P('78.005', '13.009')]]]
upside_down = [[[P('78', '13.009'), P('78.01', '13.009'), P('78.005', '13.001')]]]
a = shares_of_layer(up_side, [(upside_down, 1)])
check_that('12', (a['keys'][0]['area'], a['area'], a['exact']['I'][0] / a['exact']['A']),
           (2_400_297_114, 4_800_594_228, F(1, 2)))
tall = [[box('78', '12.995', '78.01', '13.005')]]
halves = [([[box('78', '12.995', '78.01', '13')]], 1), ([[box('78', '13', '78.01', '13.005')]], 2)]
a = shares_of_layer(tall, halves)
check_that('13', ([k['area'] for k in a['keys']], a['area'], [k['share'] for k in a['keys']]),
           ([6_000_978_435, 6_000_742_785], 12_001_721_220, [500_010, 499_990]))
a = shares_of_layer(tall, halves, surface='degrees')
check_that('13 degrees', [k['share'] for k in a['keys']], [500_000, 500_000])


def shares(layer):
    a = shares_of_layer(W, layer)
    return {k['key']: k['share'] for k in a['keys']}, a['open'], a['double']


def top(layer, **named):
    a = largest(W, layer, **named)['largest']
    return a and (a['key'], a['share'], a['tie'], a['enough'])


check_that('14', shares([(part(0, '0.5'), 1), (part('0.5', '0.9'), 2)]), ({1: 500_000, 2: 400_000}, 100_000, 0))
check_that('15', shares([(part(0, '0.6'), 1), (part('0.4', 1), 2)]), ({1: 600_000, 2: 600_000}, 0, 200_000))
sixteen = [(part(0, '0.3'), 7), (part('0.7', 1), 7), (part('0.4', '0.6'), 3)]
check_that('16', shares(sixteen), ({3: 200_000, 7: 600_000}, 200_000, 0))
check_that('16 largest', top(sixteen), (7, 600_000, False, True))
check_that('17', top([(part(0, '1/2'), 9), (part('1/2', 1), 4)]), (4, 500_000, True, True))
check_that('18', top([(part(0, '0.4999999999'), 4), (part('0.4999999999', 1), 9)]), (9, 500_000, False, True))
five = [(part('0.97', 2), 5)]
check_that('19', top(five), (5, 30_000, False, True))
check_that('19 enough 1/2', top(five, enough=HALF), (5, 30_000, False, False))
check_that('20', top([(part(1, 2), 5)]), None)
three = [(part(0, '0.9984'), 4), (part('0.9984', '0.9994'), 6), (part('0.9994', 1), 2)]
check_that('21', [k['key'] for k in listed(W, three, F(1, 1000))['list']], [4, 6])
check_that('21 least 0', [k['key'] for k in listed(W, three, 0)['list']], [4, 6, 2])

for n, polygons, whole, known, double, known_part in (
        (22, [(part(0, '0.6'), 300), (part('0.6', 1), 200)], 26_000, 1_000_000, 0, 26_000),
        (23, [(part(0, '0.6'), 300), (part('0.6', 1), None)], 18_000, 600_000, 0, 30_000),
        (24, [(part(0, '1/2'), 300)], 15_000, 500_000, 0, 30_000),
        (25, [(part(0, '0.4999999'), 300), (part('0.4999999', 1), None)], 15_000, 500_000, 0, None),
        (26, [(part(0, 1), None)], 0, 0, 0, None),
        (27, [(part(0, '0.4'), 300), (part(0, '0.4'), 100)], 16_000, 400_000, 400_000, None),
        (28, [(part(0, '1/2'), 0), (part('1/2', 1), 100)], 5_000, 1_000_000, 0, 5_000)):
    a = specific_yield(W, polygons)
    check_that(str(n), (a['whole'], a['known share'], a['known part'], a['double']),
               (whole, known, known_part, double))

for n, layer, expected, none, classes in (
        (29, [(part(0, '0.3'), 2), (part('0.3', '0.6'), 2), (part('0.6', 1), 14)],
         {2: 600_000, 14: 400_000}, 0, ('Hard-Rock', 'Alluvium')),
        (30, [(part(0, '0.7'), 0), (part('0.7', '0.9'), 14)], {14: 200_000}, 800_000, ('Alluvium',) * 2),
        (31, [(W, 0)], {}, 1_000_000, ('No Data',) * 2),
        (32, [(part(0, '0.6'), 2), (part(0, '0.6'), 2), (part('0.6', 1), 14)],
         {2: 600_000, 14: 400_000}, 0, ('Hard-Rock',) * 2)):
    for by, name in zip(('rock', 'polygon'), classes):
        a = rocks(W, layer, 14, by=by)
        check_that(f'{n} {by}', ({k['key']: k['share'] for k in a['rocks']}, a['none'], a['class']),
                   (expected, none, name))

GRID = (F(78), F('13.003'), F('0.001'), F('0.001'))
farm = [[box('78.0005', '13.0015', '78.0025', '13.0025')]]
middle = [[box('78.001', '13.002', '78.002', '13.003')]]
v33, v34, zero = [[2, 3, 4], [5, 6, 7]], [[2, None, 4], [-1, 6, 7]], [[0] * 3] * 2
corner = [[box('78.002', '13.002', '78.006', '13.003')]]
for n, values, shape, named, expected in (
        ('33', v33, farm, {}, (1_000_000, 45_000)), ('34', v34, farm, {}, (625_000, 50_000)),
        ('35', v33, middle, {}, (1_000_000, 30_000)), ('36', v34, middle, {}, (0, None)),
        ('37', v33, corner, {}, (250_000, 40_000)),
        ('37 enough 1/2', v33, corner, {'enough': HALF}, (250_000, None)),
        ('38', zero, farm, {}, (1_000_000, 0))):
    a = farm_mean(shape, GRID, values, **named)
    check_that(n, (a['known share'], a['mean']), expected)

m39 = [[[8, 10, 6], [6, 6, 6]], [[6, 11, 6], [9, 6, 6]], [[6, 6, 6], [6, 0, 0]]]
m43 = [[[8] * 3] * 2, [[8, 0, 0]] * 2]


def flat(code):
    return [[[code] * 3] * 2]


for n, maps, t, gap, expected in (
        ('39', m39, 0, 'known', (1_000_000, 500_000, 12_500)),
        ('40', m39, 1, 'known', (1_000_000, 500_000, 17_500)),
        ('41', m39, 2, 'known', (625_000, 500_000, 0)),
        ('42', m39[:1], 0, 'known', (1_000_000, 375_000, 16_667)),
        ('43', m43, 1, 'known', (250_000, 250_000, 10_000)),
        ('44', m43, 1, 'zero', (250_000, 1_000_000, 2_500)),
        ('45', flat(6), 0, 'known', (1_000_000, 0, 0)),
        ('46 known', flat(0), 0, 'known', (0, None, None)),
        ('46 zero', flat(0), 0, 'zero', (0, None, None)),
        ('47', flat(11), 0, 'known', (1_000_000, 1_000_000, 30_000))):
    a = farm_intensity(farm, GRID, maps, gap=gap)['years'][t]
    check_that(n, (a['known share'], a['E share'], a['intensity']), expected)

if '--all-strips' in sys.argv:
    assert all(K(j) == K(-1 - j) for j in range(6000))
    least = min(abs(b - floor(b) - HALF) for j in range(6000) for b in strip_bounds(j))
    widest = max(b - a for a, b in map(strip_bounds, range(6000)))
    print(f'K_j is sure for all 12,000 strips. Bounds at most {float(widest):.1g} cm2 apart, '
          f'nearest to a half {float(least):.1g} cm2')
print(f'{good} agree, {bad} differ')
raise SystemExit(bad > 0)
