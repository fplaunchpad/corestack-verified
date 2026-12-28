"""The worked examples of the rule and others, with answers worked out by hand from its words: examples.py PROGRAM. For each limit there is one on it
and one beside it, for each figure a tie, and for each refusal one alone and one with the next. The names of the classes are copied from the rule."""
import pathlib, struct, subprocess, sys, tempfile
M, FLAT, BIG = -10 ** 18, 10 ** 18, 10 ** 13
E = []  # name, the numbers of IN, what is in OUT
def add(name, numbers, want): E.append((name, numbers, want))
def some(v, w): return [1] * len(v) if w is None else w
def five(name, v, want, w=None, zero=0, p=50 * 10 ** 6): add('3 ' + name, [1, zero, p, len(v), *v, *some(v, w)], want)
def code(name, v, want, w=None, zero=1, table=1, listed=0): add('3 classes ' + name, [2, zero, table, listed, len(v), *v, *some(v, w)], want)
def soil(name, maps, want, drains=0, listed=0): l = [maps.get(k, []) for k in range(12)]; add('4 ' + name, [3, drains, listed, *map(len, l), *sum(l, [])], want if isinstance(want, str) else '0 ' + ' '.join(want.get(k, '-') for k in range(12)))
def nutrients(name, maps, want): l = [maps.get(k, []) for k in range(5)]; add('5 ' + name, [4, *map(len, l), *sum(l, [])], want if isinstance(want, str) else '0 ' + ' '.join(want.get(k, '0' + ' -' * 13) for k in range(5)))
def site(name, maps, want, drains=0):
    """The maps are 0 to 21, each its values and weights. In the answer each of the first 14 has two figures."""
    l = [(v, some(v, w)) for v, w in (maps.get(k, ([], [])) for k in range(22))]
    add('6 ' + name, [5, drains, *(len(v) for v, _ in l), *sum((v + w for v, w in l), [])], want if isinstance(want, str) else '0 ' + ' '.join(want.get(k, '- -' if k < 14 else '-') for k in range(22)))
def text(name, variable, names, want, drains=0): add('7 ' + name, [6, drains, len(variable), len(names), *map(ord, variable + names)], want)
def facing(name, heights, want, east=None, south=None): h = len(heights); add('2 ' + name, [7, h, len(heights[0]), h, h, h, len(heights[0]), *(east or [30_000] * h), *(south or [30_000] * h), *sum(heights, [])], want)

# {1 Section 3}
u = lambda *v: [M if x is None else round(x * 10 ** 6) for x in v]
five('1 missing', u(6.2, 0, 6.4, None), '0 2 500000 63000 6200000 63000', zero=1); five('1 value', u(6.2, 0, 6.4, None), '0 3 750000 42000 0 62000')
five('2', u(1, 2), '0 2 1000000 12500 1000000 15000', [3, 1]); five('3', u(1, 1.0001), '0 2 1000000 10001 1000000 10001'); five('3 below 0', u(-1, -1.0001), '0 2 1000000 -10000 -1000100 -10000')
five('4 no pixel', [], '0 0 - - - -'); five('4 two missing', [M, M], '0 0 0 - - -'); five('4 all 0 and missing', [0, 0], '0 0 0 - - -', zero=1)
for p, v in ((0, 100000), (5, 115000), (10, 130000), (50, 250000), (90, 370000), (95, 385000), (100, 400000)): five(f'5 percentile {p}', u(40, 10, 30, 20), f'0 4 1000000 250000 10000000 {v}', p=p * 10 ** 6)
for p in (0, 37, 100): five(f'6 percentile {p} of one', u(7, None), '0 1 500000 70000 7000000 70000', p=p * 10 ** 6)
five('7 a wrong weight of a missing one', [M], '11', [0]); five('7 percent 101', u(1), '13', p=101 * 10 ** 6); five('7 percent 101 and a wrong weight', [M], '11', [0], p=101 * 10 ** 6)
five('8', [0, 100], '0 2 1000000 1 0 1'); five('8 below a half', [0, 98], '0 2 1000000 0 0 0')
# Halves of each figure, also of a single value, and just below them.
five('half of a share', [5, M], '0 1 1 0 5 0', [1, 1_999_999]); five('less than half of a share', [5, M], '0 1 0 0 5 0', [1, 2_000_000])
for v, m in ((50, 1), (49, 0), (-50, 0), (-51, -1), (150, 2), (-150, -1), (-151, -2)): five(f'one value of {v}', [v], f'0 1 1000000 {m} {v} {m}')
five('percentile half between two', [0, 200], '0 2 1000000 1 0 1', p=25 * 10 ** 6); five('percentile below a half between two', [0, 200], '0 2 1000000 1 0 0', p=24 * 10 ** 6); five('percentile half below 0', [-200, 0], '0 2 1000000 -1 -200 0', p=75 * 10 ** 6)
five('weights and no percentile by weight', u(1, 2, 9), '0 3 1000000 88500 1000000 20000', [1, 1, 98]); five('equal values', u(5, 5, 5, 5, 1), '0 5 1000000 42000 1000000 50000', p=25 * 10 ** 6)
five('0 beside a missing one, 0 is missing', [0, 3_000_000, M], '0 1 333333 30000 3000000 30000', zero=1); five('two thirds', [0, 3_000_000, M], '0 2 666667 15000 0 15000')
five('60 values', u(*range(60, 0, -1)), '0 60 1000000 305000 1000000 541000', p=90 * 10 ** 6)  # 59 * 90 = 5310: v(53) = 54, and 10/100 of 1
five('the largest numbers', [BIG, BIG, -BIG], '0 3 1000000 33333333333 -10000000000000 100000000000', [10 ** 12] * 3); five('a value of 10^13', [BIG], '0 1 1000000 100000000000 10000000000000 100000000000'); five('a value of -10^13', [-BIG], '0 1 1000000 -100000000000 -10000000000000 -100000000000')
five('a value above', [BIG + 1], '12'); five('a value below', [-BIG - 1], '12'); five('a weight of 10^12', [1_000_000], '0 1 1000000 10000 1000000 10000', [10 ** 12]); five('a weight above', [1], '11', [10 ** 12 + 1]); five('a weight below 0', [1], '11', [-1])
five('the last value wrong', [1] * 40 + [BIG + 1], '12'); five('the last weight wrong', [1] * 40, '11', [1] * 39 + [0]); five('the first value and the last weight wrong', [BIG + 1] + [1] * 40, '11', [1] * 40 + [0])
five('percent -1', [1], '13', p=-10 ** 6); five('percent 50.5', [1], '13', p=50_500_000); five('percent just above 100', [1], '13', p=10 ** 8 + 1); five('percent 100.5 and a wrong value', [BIG + 1], '12', p=100_500_000)
add('3 n of 10^9, and too short', [1, 0, 0, 10 ** 9, 5], '2'); add('3 n of 10^9 + 1', [1, 0, 0, 10 ** 9 + 1, 5], '10'); add('3 too short and a wrong weight', [1, 0, 0, 2, 5, 0], '2'); add('3 too long', [1, 0, 0, 1, 5, 1, 1], '2'); add('3 n below 0', [1, 0, 0, -1], '1')
code('9', [3, 3, 1, 1], '0 1'); code('9 before', [9, 9, 9, 2], '0 2'); code('9 after', [9, 9, 9, 2], '0 -', listed=1); code('9 weights', [1, 2, 3], '0 1', [5, 3, 3]); code('9 none', [0, M], '0 -')
code('a tie of three', [3, 2, 1, 3, 2, 1], '0 1'); code('a tie of the higher two', [3, 2, 1], '0 2', [5, 5, 4]); code('one more', [3, 3, 1, 1], '0 3', [2, 3, 2, 2]); code('a tie with one that is not in the table', [-5, 2], '0 -', listed=1); code('the same, left out', [-5, 2], '0 2')
code('0 is a code', [0, 0, 1], '0 0', zero=0, table=4); code('0 is missing', [0, 0, 1], '0 1', table=4); code('0 wins and is in no table', [0, 0, 1], '0 -', zero=0, listed=1); code('large weights', [1, 2, 2], '0 2', [10 ** 12, 10 ** 12, 1])
code('no pixel', [], '0 -'); code('no pixel, after', [], '0 -', listed=1); code('a code of 10^6', [10 ** 6, 2, 2], '0 2', listed=1); code('a code of -10^6 wins', [-10 ** 6], '0 -', listed=1); code('a code above', [10 ** 6 + 1], '12'); code('a code below', [-10 ** 6 - 1], '12'); code('a code above and a wrong weight', [10 ** 6 + 1], '11', [0])
for t, low, high in ((1, 1, 3), (2, 1, 13), (3, 1, 7), (4, 0, 6), (5, 1, 7), (6, 1, 7)):
    for c, w in ((low - 1, '-'), (low, low), (high, high), (high + 1, '-')): code(f'table {t} and code {c}', [c], f'0 {w}', zero=0, table=t, listed=c % 2)
code('n of 10^9 + 1', [], '10'); E[-1][1][4] = 10 ** 9 + 1
for name, l in (('no number', []), ('question 0', [0]), ('question 8', [8, 0, 0, 0]), ('a wrong zero', [1, 2, 0, 0]), ('table 0', [2, 1, 0, 0, 0]), ('table 7', [2, 1, 7, 0, 0]), ('a wrong listed', [2, 1, 1, 2, 0]), ('drains 3', [3, 3, 0] + [0] * 12), ('listed 2', [3, 0, 2] + [0] * 12), ('five sizes are four', [4, 0, 0, 0, 0]), ('site drains 3', [5, 3] + [0] * 22), ('site with 21 sizes', [5, 0] + [0] * 21), ('drains -1', [6, -1, 0, 0]), ('no lengths', [6, 0, 7]), ('a length below 0', [6, 0, -1, 0]), ('directions with six numbers', [7, 1, 1, 1, 1, 1])): add('form ' + name, l, '1')

# {1 Section 4}  0 to 7: bulk density, exchange capacity, organic carbon, pH, each topsoil and subsoil. 8 to 11: texture of both, available water, drainage
TOP = 'Coarse Medium Fine'.split(); SUB = 'Clay (heavy)|Silty clay|Clay|Silty clay loam|Clay loam|Silt|Silt loam|Sandy clay|Loam|Sandy clay loam|Sandy loam|Loamy sand|Sand'.split('|'); WATER = '150 125 100 75 50 15 0'.split()
DRAIN = 'Excessively drained|Somewhat excessively drained|Well drained|Moderately well drained|Imperfectly drained|Poorly drained|Very poorly drained'.split('|')
CODES = {0: [0, 1, 2, 3, 4, 5, 6], 1: [1, 2, 3, 4, 5, 6, 7], 2: [7, 6, 5, 4, 3, 2, 1]}
soil('1', {6: u(2, 0, 3)}, {6: '25000'}); soil('2 from0', {11: [0, 0, 4]}, {11: DRAIN[0]}); soil('2 from1', {11: [0, 0, 4]}, {11: DRAIN[3]}, 1); soil('4', {10: [7, 7, 7]}, {10: '0'}); soil('5', {9: [13] * 7 + [3] * 3}, {9: 'Sand'})
for listed, w in ((0, {8: 'Medium'}), (1, {})): soil(f'6 {listed}', {8: [9, 9, 9, 2]}, w, listed=listed)
for d, w in ((0, 5), (1, 4), (2, 2)): soil(f'3 drains {d}', {11: [5]}, {11: DRAIN[w]}, d)
soil('7', {7: [BIG + 1], 11: [10 ** 6 + 1]}, '12'); soil('no soil', {}, {}); soil('no soil, all 0', {k: [0, 0] for k in range(12)}, {}, 1); soil('no soil, all 0, from0', {k: [0, 0] for k in range(12)}, {11: DRAIN[0]})
soil('each map in its place', {k: [(k + 1) * 10 ** 6] for k in range(8)} | {8: [1], 9: [1], 10: [1], 11: [1]}, {k: str((k + 1) * 10 ** 4) for k in range(8)} | {8: 'Coarse', 9: 'Clay (heavy)', 10: '150', 11: DRAIN[1]})
for k, name, codes in ((8, TOP, range(1, 4)), (9, SUB, range(1, 14)), (10, WATER, range(1, 8))):
    for n, c in zip(name, codes): soil(f'map {k}, code {c}', {k: [c]}, {k: n}, listed=c % 2)
    for c in (-1, 0, len(name) + 1): soil(f'map {k}, code {c}', {k: [c]}, {}, listed=c % 2)
for d in range(3):
    for n, c in zip(DRAIN, CODES[d]): soil(f'drainage {d}, code {c}', {11: [c, 9]}, {11: n}, d)
soil('a tie of drainage', {11: [6, 2, 6, 2]}, {11: DRAIN[5]}, 2); soil('texture, 0 and others', {9: [0, 0, 0, 9, 9, 13]}, {9: 'Loam'}, listed=1); soil('-10^6 and a wrong mean', {0: [-BIG - 1], 8: [-10 ** 6]}, '12'); soil('a wrong last map', {11: [-10 ** 6 - 1]}, '12'); soil('a large code of texture', {0: [10 ** 6 + 1], 8: [10 ** 6]}, {0: '10000'})
for k in range(12): soil(f'size of map {k}', {}, '10'); E[-1][1][3 + k] = 10 ** 9 + 1
# The limits of a value on every map.
def limits(add, k, top, on):
    """One number on the limit and one beside it, above and below, behind another one."""
    for s in (1, -1): add(f'map {k}, {s} beside the limit', {k: [1, s * (top + 1)]}, '12'); add(f'map {k}, {s} on the limit', {k: [M, s * top]}, {k: on(s)})
for k in range(12): limits(soil, k, BIG if k < 8 else 10 ** 6, lambda s: str(s * 10 ** 11) if k < 8 else '-')

# {1 Section 5}
three = '3 1000000 166667 0 0 0 0 0 0 100000 200000 300000 400000 450000'  # percentile 60: 2 * 60 = 120, 20/100 of 50
for k in range(5): nutrients(f'map {k}', {k: u(0, 0, 50)}, {k: three})
nutrients('a missing one beside', {0: u(0, 0, 50, None)}, {0: three.replace('1000000', '750000')}); nutrients('one missing', {1: [M]}, {1: '0 0' + ' -' * 12}); nutrients('no pixel', {}, {}); nutrients('a value above', {4: [BIG + 1]}, '12')
nutrients('ten values', {2: u(9, 8, 7, 6, 5, 4, 3, 2, 1, 0)}, {2: '10 1000000 45000 4500 9000 18000 27000 36000 45000 54000 63000 72000 81000 85500'})
for k in range(5): nutrients(f'size of map {k}', {}, '10'); E[-1][1][1 + k] = 10 ** 9 + 1
for k in range(5): limits(nutrients, k, BIG, lambda s: '1 500000' + f' {s * 10 ** 11}' * 12)

# {1 Section 6}  0 to 5: rain, temperature, aridity, evapotranspiration, elevation, slope. 6 to 13: pH, bulk density, organic carbon, exchange capacity, each
# topsoil and subsoil. 14 to 17: texture of both, drainage, available water. 18 the direction. 19 to 21: roads, drainage lines, settlements
turn = lambda name, v, want, w=None: site(name, {18: (v, w)}, {18: want})
turn('1', [0, 0, 7], '0'); turn('1 a tie', [1, 7], '1'); turn('2', [FLAT, FLAT, 4], '4'); turn('2 flat and missing', [FLAT, M], 'flat'); turn('2 missing', [M], '-'); turn('2 no pixel', [], '-'); turn('3', [1, 5, 1], '1', [2, 3, 2])
turn('all flat', [FLAT] * 9, 'flat'); turn('north and flat', [FLAT, 0, FLAT], '0', [9, 1, 9]); turn('a tie of three', [6, 3, 7, 3, 6, 7], '3'); turn('north-west', [7], '7')
for k in range(8): turn(f'sector {k}', [k, k, M], str(k))
for v in (8, -1, FLAT - 1, FLAT + 1, 9): site(f'7 a sector {v}', {18: ([v], None)}, '12')
site('4', {15: ([13, 3], [7, 3])}, {15: 'Sand'}); site('5', {6: (u(6.4, 0), [4, 6])}, {6: '64000 400000'}); site('0 is a value of the elevation', {4: (u(6.4, 0), [4, 6])}, {4: '25600 1000000'})
near = lambda name, v, want, k=19: site('6 ' + name, {k: (v, None)}, {k: want})
near('on it', u(0, 40), '0'); near('a half', u(12.0005, 40), '12001'); near('below a half', [12_000_499, 40_000_000], '12000'); near('a missing one', u(None, 40), '40000', 20); near('only missing ones', [M, M], '-', 21); near('below 0', [-500], '0'); near('below 0, more than a half', [-501], '-1')
site('7 two faults', {0: ([BIG + 1], None), 21: ([5], [0])}, '11'); site('no pixel', {}, {}); site('a missing one', {0: ([M], None), 16: ([M], None)}, {0: '- 0'})
for k in range(22): site(f'0 on map {k}', {k: ([0, 0], None)}, {k: '0 1000000' if k < 6 else '- 0' if k < 14 else DRAIN[0] if k == 16 else '0' if k >= 18 else '-'}); site(f'0 on map {k}, from1', {k: ([0], None)}, {k: '0 1000000' if k < 6 else '- 0' if k < 14 else '0' if k >= 18 else '-'}, 1)
site('each map in its place', {k: ([(k + 1) * 10 ** 6], [5]) for k in range(14)} | {14: ([2, 9, 9], None), 15: ([2, 14, 14], None), 16: ([2, 9, 9], None), 17: ([2, 9, 9], None), 18: ([2], None)} | {k: ([k * 10 ** 6], None) for k in (19, 20, 21)},
     {k: f'{(k + 1) * 10 ** 4} 1000000' for k in range(14)} | {14: 'Medium', 15: 'Silty clay', 16: 'Well drained', 17: '125', 18: '2', 19: '19000', 20: '20000', 21: '21000'})
for d, w in ((1, 1), (2, 5)): site(f'drains {d}', {16: ([2], None)}, {16: DRAIN[w]}, d)
site('a wrong weight in the first map', {0: ([5], [10 ** 12 + 1]), 21: ([BIG + 1], None)}, '11'); site('a large weight of a class', {17: ([7, 1], [10 ** 12, 1])}, {17: '0'}); site('a code above', {16: ([10 ** 6 + 1], None)}, '12'); site('a distance above', {21: ([BIG + 1], None)}, '12')
for k in range(22): site(f'size of map {k}', {}, '10'); E[-1][1][2 + k] = 10 ** 9 + 1
for k in range(22):
    if k != 18: limits(lambda name, maps, want: site(name, {k: (maps[k], None)}, want), k, 10 ** 6 if 14 <= k < 18 else BIG, lambda s: f'{s * 10 ** 11} 500000' if k < 14 else '-' if k < 18 else str(s * 10 ** 10))
    for w in (0, 10 ** 12 + 1): site(f'map {k}, weight {w}', {k: ([M, M], [1, w])}, '11')
    site(f'map {k}, the largest weight', {k: ([1, 2], [10 ** 12, 10 ** 12])}, {k: '0 1000000' if k < 14 else ['Coarse', 'Clay (heavy)', DRAIN[1], '150', '1', '0', '0', '0'][k - 14]})

# {1 Section 7}
def marked(all_, *ones): return '0 ' + ' '.join(f'{c} {int(c in ones)}' for c in all_)
text('1', 'topsoil', 'Coarse', marked(range(1, 4), 1)); text('1 two', 'topsoil', 'Coarse,Medium', marked(range(1, 4), 1, 2)); text('2 small letter', 'topsoil', 'coarse', '33 1'); text('2 empty', 'topsoil', ' , ', '32'); text('2 variable', 'slope', 'x', '31'); text('2 second', 'topsoil', ', ,Fine,x', '33 2')
text('2 tab', 'topsoil', 'Coarse\t', '33 1'); text('2 long', 'topsoil', ' ' * 10_001, '30'); text('not long', 'topsoil', ' ' * 10_000, '32'); text('10,000 with a name', 'topsoil', ' ' * 9_996 + 'Fine', marked(range(1, 4), 3)); text('long and no variable', 'slope', ' ' * 10_001, '30'); text('no variable and no name', 'slope', '', '31'); text('no text', 'land', '', '32')
text('3', 'land', 'Flooded vegetation', marked(range(5, 13), 6)); text('3 none', 'land', 'Snow and ice', marked(range(5, 13))); text('4', 'water', '150, 0', marked(range(1, 8), 1, 7)); text('6', 'aspect', 'North, Southwest', marked(range(8), 0, 5))
for d, c in ((0, 2), (1, 3), (2, 5)): text(f'5 drains {d}', 'drainage', 'Well drained', marked(range(7) if d == 0 else range(1, 8), c), d)
for d in range(3):
    for n, c in zip(DRAIN, CODES[d]): text(f'{n}, {d}', 'drainage', n, marked(sorted(CODES[d]), c), d)
for v, names, all_ in (('topsoil', TOP, range(1, 4)), ('subsoil', SUB, range(1, 14)), ('water', WATER, range(1, 8)), ('aspect', 'North Northeast East Southeast South Southwest West Northwest'.split(), range(8))):
    for n, c in zip(names, all_): text(f'{v} {n}', v, n, marked(all_, c), c % 3)
    text(f'all of {v}, turned round', v, ' , '.join(reversed(names)), marked(all_, *all_))
for n, c in (('Forest', [6]), ('Grassland', [12]), ('Cropland', [5, 8, 9, 10, 11]), ('Shrub and scrub', [12]), ('Bare ground', [7])): text(n, 'land', n, marked(range(5, 13), *c))
text('a name twice', 'land', 'Forest,Flooded vegetation,Forest, Cropland', marked(range(5, 13), 5, 6, 8, 9, 10, 11)); text('two blanks inside', 'subsoil', 'Clay  loam', '33 1'); text('part of a name', 'subsoil', 'Clay (heavy', '33 1'); text('a longer name', 'aspect', 'Northeasts', '33 1'); text('names of section 2', 'aspect', 'north-east', '33 1')
text('a large letter in the variable', 'Topsoil', 'Fine', '31'); text('a blank behind the variable', 'land ', 'Forest', '31'); text('no word for the variable', '', 'Forest', '31'); text('the twelfth name', 'water', '0,,' * 11 + '1', '33 12'); text('two unknown names', 'water', '15,x,y', '33 2'); text('a space that is no blank', 'water', '15\u00a0', '33 1'); text('another writing', 'water', '15,\u0967\u0966\u0966', '33 2'); text('a name of another table', 'topsoil', 'Sand', '33 1')
add('7 a letter too few', [6, 0, 5, 4, *map(ord, 'waterabc')], '2'); add('7 a letter too many', [6, 0, 5, 1, *map(ord, 'water00')], '2'); add('7 a long variable', [6, 0, 10 ** 15, 1, 48], '2'); add('7 long and too short', [6, 0, 5, 10_001], '30')
# Signs that look like others: a Cyrillic C, a wide F, a letter with an accent of its own, an invisible sign, other blanks and another comma, digits of
# other writings, and numbers beyond Unicode.
for w in ('\u0421oarse', '\uff26ine', 'Fine\u0301', 'Fine\u200b', '\ufeffFine', '\u3000Fine', '\u00a0Fine', 'Fine\n', 'Fine\0', '\u202fFine', 'Coarse\uff0cFine', 'Coarse;Fine', 'Fine\U0001d5a0', 'F\u0131ne', 'FINE', 'fine'): text(f'{w!a}', 'topsoil', w, '33 1')
for w in ('\u0661\u0665', '\uff11\uff15', '1\u06f5', '\u00b9\u2075', '15.0', '015', '+15'): text(f'{w!a}', 'water', '0,' + w, '33 2')
for v in ('t\u043epsoil', 'topsoil\u200b', 'topsoi1', 'topso\u0131l', '\uff54opsoil', ' topsoil'): text(f'variable {v!a}', v, 'Fine', '31')
for d in (256, 2 ** 32, 2 ** 61): text(f'a letter with {d} more', 'topsoil', 'Fine', '33 1'); E[-1][1][-1] += d
for v, w in (('subsoil', 'Coarse'), ('subsoil', 'Medium'), ('water', '1'), ('drainage', 'Sand'), ('aspect', 'Forest'), ('land', 'North'), ('land', '6'), ('topsoil', '150'), ('land', 'Well drained')): text(f'{w} is no {v}', v, w, '33 1')

# {1 Section 2}  A pixel is its sector, sure, and the aspect. The pixel in the corner of 2 by 2 has the neighbours to the right and below.
none, flat = '9:2:4294967295', '8:2:4294967295'; one = lambda s, a, sure=1: f'{s}:{sure}:{a}'
def pair(name, x, y, *want, east=30_000, south=30_000):
    """The first pixel falls by x to the right, and the one below is higher by y. The other three are not looked at."""
    own = max(0, x, -y); facing(name, [[own, own - x], [own + y, M]], [' '.join([w]) for w in want], [east] * 2, [south] * 2)
for x, y, s, a in ((0, 1, 0, 0), (1, 0, 2, 90_000), (0, -1, 4, 180_000), (-1, 0, 6, 270_000), (1, 1, 1, 45_000), (1, -1, 3, 135_000), (-1, -1, 5, 225_000), (-1, 1, 7, 315_000), (2, 5, 0, 21_801), (5, 12, 1, 22_620), (12, 5, 1, 67_380), (5, 2, 2, 68_199), (-2, 5, 0, 338_199), (-5, 12, 7, 337_380),
    # Beside the other limits, worked out from those above: 180 and 360 without the angle, and 180 more.
    (5, -2, 2, 111_801), (12, -5, 3, 112_620), (5, -12, 3, 157_380), (2, -5, 4, 158_199), (-2, -5, 4, 201_801), (-5, -12, 5, 202_620), (-12, -5, 5, 247_380), (-5, -2, 6, 248_199), (-5, 2, 6, 291_801), (-12, 5, 7, 292_620),
    # 70 and 169: 239 * 239 = 57121 and 2 * 169 * 169 = 57122. 169 and 408: 577 * 577 = 332929 and 2 * 408 * 408 = 332928.
    (70, 169, 0, 22_499), (169, 408, 1, 22_500), (408, 169, 1, 67_500), (169, 70, 2, 67_501), (-70, 169, 0, 337_501), (-169, 408, 7, 337_500)):
    pair(f'({x}, {y})', x, y, one(s, a))
pair('4', -1, 10 ** 6, one(0, 0), east=10 ** 6, south=1000); pair('flat', 0, 0, flat); pair('6 above', 1, 114_591, one(0, 1)); pair('6 below', 1, 114_592, one(0, 0)); pair('6 close', 2, 229_183, one(0, 1), one(0, 0, 0))
pair('beside the last half step, above it', -1, 114_592, one(0, 0)); pair('beside the last half step, below it', -1, 114_591, one(0, 359_999)); pair('close to the last half step', -2, 229_183, one(0, 359_999), one(0, 359_999, 0))
pair('close to 90.0005', 229_183, -2, one(2, 90_001), one(2, 90_000, 0)); pair('close to 180.0005', -2, -229_183, one(4, 180_001), one(4, 180_000, 0)); pair('close to 270.0005', -229_183, 2, one(6, 270_001), one(6, 270_000, 0)); pair('close to 89.9995', 229_183, 2, one(2, 89_999), one(2, 89_999, 0))
pair('sizes that differ', 1, 1, one(0, 14_036), east=40_000, south=10_000); pair('sizes that differ, turned', 1, 1, one(2, 75_964), east=10_000, south=40_000)
row = lambda l: ' '.join(l)
facing('5', [[0] * 3, [0] * 3, [100] * 3], [row([flat] * 3 + [one(0, 0)] * 6)]); facing('7', [[0, 100, 200]] * 2, [row([one(6, 270_000)] * 6)]); facing('7 one row', [[0, 100, 200]], [row([none] * 3)]); facing('one column', [[0], [5]], [row([none] * 2)]); facing('one pixel', [[0]], [none])
# In the middle both neighbours count and not the pixel itself: X = (0 - 10) / 2, Y = (10 - 0) / 2, so 315 degrees. A missing neighbour is replaced by the pixel.
facing('the middle', [[M, 0, M], [0, 900, 10], [M, 10, M]], [row([none, none, none, none, one(7, 315_000), none, none, none, none])])
facing('a missing neighbour', [[M, 0, M], [M, 6, 10], [M, 10, M]], [row([none] * 4 + [one(7, 321_340)] + [none] * 4)])  # X = -4 and Y = 5: 360 without 38.65981
facing('only one above', [[7, M], [3, 3]], [row([none, none, one(4, 180_000), none])]); facing('missing alone', [[M, 1], [1, 1]], [row([none, none, none, flat])])
facing('a size for each row', [[1, 0, 0], [1, 0, 0]], [row([one(2, 90_000), one(2, 90_000), flat] * 2)], [1000, 10 ** 6], [1000, 10 ** 6]); facing('a size for each row, both', [[1, 0], [2, 1]], [row([one(1, 45_000), one(1, 45_000), one(0, 5_711), one(0, 5_711)])], [30_000, 300_000], [30_000, 30_000])  # 1 to 10: 5.71059
W5 = one(6, 270_000); facing('5 by 6', [[c * 7 for c in range(6)]] * 5, [row([W5] * 30)])
top = [[-100_000, 10 ** 6], [-100_000, 10 ** 6]]; facing('the lowest and the highest', top, [row([W5] * 4)]); facing('too low', [[-100_001, 0]] * 2, '24'); facing('too high', [[0, 0], [0, 10 ** 6 + 1]], '24')
for name, e, s, want in (('east 1,000', [1000] * 2, None, 0), ('east 999', [1000, 999], None, '22'), ('east 10^6', [10 ** 6] * 2, None, 0), ('east above', [10 ** 6 + 1, 1000], None, '22'), ('south 999', None, [999, 1000], '22'), ('south above', None, [1000, 10 ** 6 + 1], '22'), ('south 10^6', None, [10 ** 6, 1000], 0)): facing(name, [[0, 7]] * 2, want or [row([W5] * 4)], e, s)
def spoiled(name, place, value, want, drop=0, heights=((0, 7), (0, 7))):
    facing(name, [list(r) for r in heights], want); l = E[-1][1]
    for p, v in zip(place, value): l[p] = v
    if drop: del l[-drop:]
spoiled('no row', [1], [0], '20'); spoiled('40,001 rows', [1], [40_001], '20'); spoiled('no column', [2], [0], '20'); spoiled('40,001 columns', [2], [40_001], '20'); spoiled('one size too few', [3], [1], '21'); spoiled('one size too many', [4], [3], '21'); spoiled('wrong rows', [5], [3], '23'); spoiled('wrong columns', [6], [1], '23'); spoiled('a height too few', [], [], '2', 1)
spoiled('rows and lists', [1, 3], [0, 9], '20'); spoiled('lists and ground', [3, 7], [9, 0], '21'); spoiled('ground and map', [7, 6], [0, 9], '22'); spoiled('map and height', [6, 11], [9, 10 ** 7], '23'); spoiled('length and height', [11], [10 ** 7], '2', 1); spoiled('lists that do not fit', [], [], '2', 5)
facing('40,000 columns', [[0] * 40_000], [row([none] * 40_000)]); facing('40,000 rows', [[0]] * 40_000, [row([none] * 40_000)])
large = [[0] * 60 for _ in range(60)]; facing('3,600 level pixels', large, [row([flat] * 3600)])  # above 3,000 pixels the program works with tables
facing('3,600 pixels, one way', [[5 * c + 12 * (60 - r) for c in range(60)] for r in range(60)], [row([one(5, 202_620)] * 3600)])
# 1.004 * 10^-9 of a degree above a half step, which is no more close: 44.94350000100354 degrees. It has to be sure.
pair('just not close', 222_372, 222_811, one(1, 44_944))
# 3.3 * 10^-9 of a degree above a half step: 22.4785000033430 degrees. In a large map the first guess of the program is one too low, and has to be tested.
pair('a guess that is too low', 2_241, 5_416, one(0, 22_479))
facing('3,600 pixels, a guess that is too low', [[2_241 * (59 - c) + 5_416 * r for c in range(60)] for r in range(60)], [row([one(0, 22_479)] * 3600)])

def read(numbers, out):
    """What is compared: the words of the lines, or the pixels."""
    if numbers[:1] == [7] and out[:2] == b'0\n' and len(out) > 2: return ' '.join('%d:%d:%d' % struct.unpack_from('<BBI', out, i) for i in range(2, len(out) - 5, 6))
    return ' '.join(out.decode().split('\n')[:-1])
def first_pixel(name): return name.startswith('2 (') or any((name + ' ').startswith('2 ' + w) for w in ('4 ', 'flat', '6 ', 'beside', 'close', 'sizes', 'just', 'a guess'))
if __name__ == '__main__':
    bad = 0
    with tempfile.TemporaryDirectory(prefix='sites-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
        for name, numbers, want in E:
            a.write_bytes(struct.pack(f'<{len(numbers)}q', *numbers)); r = subprocess.run([sys.argv[1], a, b], capture_output=True); got = read(numbers, b.read_bytes()) if r.returncode == 0 else f'exit {r.returncode}'
            if not isinstance(want, str) and first_pixel(name): got = got.split(' ')[0]
            if got not in ([want] if isinstance(want, str) else want): bad += 1; print('WRONG', name, got[:200], 'and not', str(want)[:200])
    print(f'{len(E) - bad} of {len(E)} examples as worked out'); sys.exit(bad > 0)
