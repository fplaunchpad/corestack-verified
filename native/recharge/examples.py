"""Questions with the answers worked out by hand from the words of rule_1.md, and all of its examples: examples.py PROGRAM
Each is asked of the program and of model.py. The names begin with the section and, for an example of the rule, its number."""
import pathlib, struct, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as F
import model as m
M, L = m.M, m.limit
E = []; FILES = []
def put(name, q, w): E.append((name, q if isinstance(q, str) else ' '.join(map(str, q)), w if isinstance(w, str) else ' '.join(map(str, w))))
rect = lambda w, s, e, n: [(w, s), (e, s), (e, n), (w, n)]
area = lambda *rings: [[list(r) for r in rings]]  # an outline of one part

# {1 Section 2}
K = 10 ** 12; D = 10 ** 15; S = area(rect(0, 0, 10 * K, 10 * K))
k = lambda *l: [(x * K, y * K) for x, y in l]
def ask(lines, times=1, a=10 ** 10, r=S, kx=10 ** 8, ky=10 ** 8, total=None): return m.streams(kx, ky, a, times, r, lines, total)
def says(l={}, other=0, plain=0, d={}, weighted=0): return [0, *(l.get(i, 0) for i in range(1, 12)), other, plain, *(d.get(i, 0) for i in range(1, 12)), weighted]
# One line of order 1 of so many mm on 1 km2: 60/385 = 0.155844...
one = lambda mm, w: says({1: mm}, 0, mm, {1: w}, w)
through = [(1, [k((-10, 5), (30, 5))])]
put('2, 1', ask(through), one(1_000_000, 155_844)); put('2, 1 times', ask(through, 100), says({1: 1_000_000}, 0, 1_000_000, {1: 15_584_416}, 15_584_416))
for n, l, w in (('west', ((0, 0), (0, 10)), 1), ('south', ((0, 0), (10, 0)), 1), ('east', ((10, 0), (10, 10)), 0), ('north', ((0, 10), (10, 10)), 0)):
    for way in (l, l[::-1]): put(f'2, 2 {n}', ask([(1, [k(*way)])]), one(1_000_000 * w, 155_844 * w))
put('2, 3', ask([(3, [k((0, 0), (10, 10))])]), says({3: 1_414_214}, 0, 1_414_214, {3: 183_664}, 183_664))
hole = area(rect(0, 0, 10 * K, 10 * K), rect(4 * K, 4 * K, 6 * K, 6 * K))
put('2, 4', ask([(1, [k((0, 5), (10, 5))])], r=hole), one(800_000, 124_675)); put('2, 4 west of the hole', ask([(1, [k((4, 4), (4, 6))])], r=hole), one(0, 0)); put('2, 4 east of the hole', ask([(1, [k((6, 4), (6, 6))])], r=hole), one(200_000, 31_169))
four = [(1, [k((0, 1), (10, 1))]), (11, [k((0, 2), (10, 2))]), (12, [k((0, 3), (10, 3))]), (0, [k((0, 4), (5, 4))])]
put('2, 5', ask(four), says({1: 10 ** 6, 11: 10 ** 6}, 1_500_000, 2_000_000, {1: 155_844, 11: 25_974}, 181_818))
put('2, 6', ask(four, a=0), [0, 10 ** 6, *[0] * 9, 10 ** 6, 1_500_000, *[-1] * 13])
square = area(rect(0, 0, D, D)); tiny = lambda x: ask([(1, [[(0, 0), (x, 0)]])], a=1, r=square, kx=1, ky=1)
# One thousandth of a mm: 10^7 / 1 is the plain one, and 10^7 * 60 / 385 = 1,558,441.55.
one_thousandth = says({}, 0, 10 ** 7, {1: 1_558_442}, 1_558_442)
put('2, 7', tiny(5 * 10 ** 11), one_thousandth); put('2, 7 one less', tiny(5 * 10 ** 11 - 1), says()); put('2, 7 one more', tiny(5 * 10 ** 11 + 1), one_thousandth)
put('2, 7 a half and one', tiny(15 * 10 ** 11), says({}, 0, 2 * 10 ** 7, {1: 3_116_883}, 3_116_883)); put('2, 7 one below it', tiny(15 * 10 ** 11 - 1), one_thousandth)
put('2, 8 no line', ask([]), says()); put('2, 8 one corner', ask([(1, [k((5, 5))])]), says()); put('2, 8 no corner', ask([(1, [[]])]), says()); put('2, 8 no part', ask([(1, [])]), says()); put('2, 8 equal corners', ask([(1, [k((5, 5), (5, 5))])]), says())
put('2, no outline', ask(through, r=[]), says()); put('2, an empty part', ask(through, r=[[]]), says()); put('2, an empty ring', ask(through, r=[[[]]]), says())
inside = [(1, [k((1, 1), (2, 1))])]
put('2, 9 Scale', ask(inside, kx=0, a=-1), '22'); put('2, 9 Area', ask(inside, 7, a=-1), '23'); high = area(rect(0, 0, K, 60_001 * K)); put('2, 9 Corner', ask(inside, 7, r=high), '24')
put('2, 9 order 1,000,000', ask([(10 ** 6, inside[0][1])]), says({}, 100_000)); put('2, 9 Order', ask([(10 ** 6 + 1, inside[0][1])]), '26'); put('2, 9 Times', ask([(10 ** 6 + 1, inside[0][1])], 7), '25')
put('2, order -1,000,000', ask([(-10 ** 6, inside[0][1])]), says({}, 100_000)); put('2, order -1,000,001', ask([(-10 ** 6 - 1, inside[0][1])]), '26')
put('2, 10', ask([(1, [[(-6 * 10 ** 11, 0), (6 * 10 ** 11, 0)]])], a=1, r=square, kx=1, ky=1), says({}, 0, 5_000_000, {1: 779_221}, 779_221))
for name, more, low, high_ in (('kx', 'kx', 1, 120 * 10 ** 6), ('ky', 'ky', 1, 120 * 10 ** 6)):
    for v, w in ((low, 0), (low - 1, 22), (-1, 22), (high_ + 1, 22)): put(f'2, {name} {v}', ask([], **{more: v}), says() if not w else str(w))
    put(f'2, {name} {high_}', ask([], **{more: high_}), says())
for v, w in ((0, [0, *[0] * 12, *[-1] * 13]), (-1, '23'), (1, says()), (10 ** 17, says()), (10 ** 17 + 1, '23')): put(f'2, area {v}', ask([], a=v), w)
for v, w in ((1, says()), (100, says()), (0, '25'), (2, '25'), (99, '25'), (101, '25'), (-1, '25')): put(f'2, times {v}', ask([], v), w)
X, Y = 180 * D, 60 * D
for c, w in (((X, Y), 0), ((-X, -Y), 0), ((X + 1, 0), 24), ((-X - 1, 0), 24), ((0, Y + 1), 24), ((0, -Y - 1), 24)):
    put(f'2, corner {c} of a line', ask([(1, [[c]])]), str(w) if w else says()); put(f'2, corner {c} of the outline', ask([], r=[[[c]]]), str(w) if w else says())
put('2, Long', ask([], total=L + 1, kx=0), '21'); put('2, Long and nothing behind', [2, 0, 0, 0, 0, L + 1], '21'); put('2, a wrong total', ask([], total=L), '2')
# Each order, at 1 km: its weight is 65 - 5k over 385, worked out here with nine digits.
weight = {1: 155_844, 2: 142_857, 3: 129_870, 4: 116_883, 5: 103_896, 6: 90_909, 7: 77_922, 8: 64_935, 9: 51_948, 10: 38_961, 11: 25_974}
for n, w in weight.items(): put(f'2, order {n}', ask([(n, [k((0, 5), (10, 5))])]), says({n: 10 ** 6}, 0, 10 ** 6, {n: w}, w))
for n in (-1, 0, 12, 13): put(f'2, order {n} is another', ask([(n, [k((0, 5), (10, 5))])]), says({}, 10 ** 6))
put('2, all orders', ask([(n, [k((0, 5), (10, 5))]) for n in range(1, 12)]), says(dict.fromkeys(weight, 10 ** 6), 0, 11 * 10 ** 6, weight, 1_000_000))
put('2, the same line twice', ask(through * 2), one(2_000_000, 311_688)); put('2, two parts', ask([(1, [k((0, 5), (10, 5)), k((0, 6), (5, 6))])]), one(1_500_000, 233_766)); put('2, three corners', ask([(1, [k((0, 5), (5, 5), (5, 8))])]), one(800_000, 124_675))
put('2, a ring of a line is not closed', ask([(1, [k((1, 1), (2, 1), (2, 2))])]), one(200_000, 31_169))
# Two parts that share an area count once, and an edge that leaves and comes back counts only what is in.
two = [[rect(0, 0, 6 * K, 10 * K)], [rect(4 * K, 0, 10 * K, 10 * K)]]; put('2, parts that overlap', ask([(1, [k((0, 5), (10, 5))])], r=two), one(1_000_000, 155_844))
apart = [[rect(0, 0, 2 * K, 10 * K)], [rect(8 * K, 0, 10 * K, 10 * K)]]; put('2, parts that are apart', ask([(1, [k((-5, 5), (15, 5))])], r=apart), one(400_000, 62_338))
# A triangle with a slanted side: at y = 5 it is in from 0 to 5.
put('2, a slanted side', ask([(1, [k((0, 5), (10, 5))])], r=area(k((0, 0), (10, 0), (0, 10)))), one(500_000, 77_922)); put('2, along a slanted east side', ask([(1, [k((10, 0), (0, 10))])], r=area(k((0, 0), (10, 0), (0, 10)))), one(0, 0))
put('2, along a slanted west side', ask([(1, [k((0, 0), (10, 10))])], r=area(k((0, 0), (10, 0), (10, 10)))), one(1_414_214, 220_397))
put('2, one end at a corner of the outline', ask([(1, [k((-10, -10), (10, 10))])]), one(1_414_214, 220_397))
# A half in each figure. In mm: 500 thousandths are 1 mm, 499 none. kx = 1: a degree is 1,000 thousandths of a mm.
part_ = lambda x, order=1, **more: ask([(order, [[(0, 0), (x, 0)]])], r=square, kx=1, ky=1, **more)
put('2, half a mm', part_(D // 2, a=0), [0, 1, *[0] * 11, *[-1] * 13]); put('2, half a mm of another order', part_(D // 2, 0, a=0), [0, *[0] * 11, 1, *[-1] * 13]); put('2, below half a mm', part_(499 * K, a=0), [0, *[0] * 12, *[-1] * 13]); put('2, below half a mm of another order', part_(499 * K, 0, a=0), [0, *[0] * 12, *[-1] * 13])
# One thousandth of a mm on 2 10^7 cm2: plain 1/2. On one cm2 more it is below.
put('2, plain a half', part_(K, a=2 * 10 ** 7), says({}, 0, 1)); put('2, plain below a half', part_(K, a=2 * 10 ** 7 + 1), says())
# 10^7 * 77 * 50 / (385 * 2 10^8) = 1/2 for order 3, plain 3.85. Order 3 and 11 give 10 more parts of 77: weighted.
put('2, a density of an order at a half', part_(77 * K, 3, a=2 * 10 ** 8), says({}, 0, 4, {3: 1}, 1)); put('2, a density of an order below a half', part_(77 * K, 3, a=2 * 10 ** 8 + 1), says({}, 0, 4))

# {1 Section 3}
def grid(l, edge=0, take=0, side=10, total=None): return m.raster(side, edge, take, l, total)
A = lambda v, *b: (v, area(rect(*b)))
put('3, 1 cut', grid([A(5, 0, 0, 36, 26)]), [0, 2, 3, *[5] * 6]); put('3, 1 whole', grid([A(5, 0, 0, 36, 26)], 1), [0, 3, 4, *[5] * 12])
put('3, 2 centre', grid([A(5, 0, 0, 34, 24)], 1), [0, 3, 4, 5, 5, 5, M, 5, 5, 5, M, M, M, M, M]); put('3, 2 touched', grid([A(5, 0, 0, 34, 24)], 1, 1), [0, 3, 4, *[5] * 12])
a, b = A(1, 0, 0, 15, 20), A(2, 15, 0, 40, 20)
for take, l, row in ((0, [a, b], [1, 2, 2, 2]), (0, [b, a], [1, 2, 2, 2]), (1, [a, b], [1, 2, 2, 2]), (1, [b, a], [1, 1, 2, 2])): put(f'3, 3 take {take}, {l[0][0]} first', grid(l, 0, take), [0, 2, 4, *row * 2])
put('3, 4', grid([A(1, 0, 0, 20, 10), A(None, 10, 0, 20, 10)]), [0, 1, 2, 1, M]); put('3, 5', grid([A(1, 0, 0, 20, 10), A(2, 20, 0, 30, 10)], 0, 1), [0, 1, 3, 1, 1, 2])
put('3, 6 Small', grid([A(1, 0, 0, 9, 30)]), '36'); put('3, 6 one pixel', grid([A(1, 0, 0, 9, 10)], 1), [0, 1, 1, 1]); put('3, 6 a centre on the east side', grid([A(1, 0, 0, 5, 10)], 1), [0, 1, 1, M])
for n, l in (('no outline', []), ('no part', [(1, [])]), ('no ring', [(1, [[]])]), ('no corner', [(1, [[[]]])])): put(f'3, 7 {n}', grid(l), '35')
put('3, 7 Side', grid([], side=0), '32')
put('3, 8 touched', grid([A(1, 0, 0, 20, 10), (2, area([(13, 4)]))], 0, 1), [0, 1, 2, 1, 2]); put('3, 8 centre', grid([A(1, 0, 0, 20, 10), (2, area([(13, 4)]))]), [0, 1, 2, 1, 1])
put('3, 9', grid([A(1, 0, 0, 10, 10), A(None, 20, 0, 30, 10)]), [0, 1, 3, 1, M, M]); put('3, 9 a hole beside', grid([(1, area(rect(0, 0, 10, 10), rect(20, 0, 30, 10)))]), [0, 1, 3, 1, M, 1])
ring10 = lambda lo, hi: [(1, area(rect(0, 0, 30, 30), rect(lo, lo, hi, hi)))]; middle = [0, 3, 3, 1, 1, 1, 1, M, 1, 1, 1, 1]
put('3, 10 centre', grid(ring10(12, 18)), middle); put('3, 10 touched', grid(ring10(12, 18), 0, 1), [0, 3, 3, *[1] * 9]); put('3, 10 on the lines', grid(ring10(10, 20)), middle); put('3, 10 on the lines, touched', grid(ring10(10, 20), 0, 1), middle)
for edge in (0, 1): put(f'3, 11 {edge}', grid([(1, area([(0, 0), (0, 10)]))], edge, 1), '36'); put(f'3, 11 level {edge}', grid([(1, area([(0, 0), (10, 0)]))], edge, 1), '36')
put('3, Long', grid([], total=L + 1, side=0), '31'); put('3, Long and nothing behind', [3, 0, 0, 0, L + 1], '31'); put('3, a wrong total', grid([], total=L), '2'); put('3, a wrong mark comes first', [3, 0, 2, 0, L + 1], '2'); put('3, a wrong second mark', [3, 0, 0, -1, L + 1], '2')
for v, w in ((1, '35'), (0, '32'), (-1, '32'), (10 ** 15, '35'), (10 ** 15 + 1, '32')): put(f'3, side {v}', grid([], side=v), w)
for c, w in (((X, Y), '36'), ((-X, -Y), '36'), ((X + 1, 0), '33'), ((-X - 1, 0), '33'), ((0, Y + 1), '33'), ((0, -Y - 1), '33')): put(f'3, corner {c}', grid([(1, [[[c]]])]), w)
for v in (10 ** 15, -10 ** 15, 0, -1): put(f'3, value {v}', grid([A(v, 0, 0, 10, 10)]), [0, 1, 1, v])
for v in (10 ** 15 + 1, -10 ** 15 - 1, M + 1, M - 1): put(f'3, value {v}', grid([A(v, 0, 0, 10, 10)]), '34')
put('3, Corner before Value', grid([(10 ** 15 + 1, [[[(X + 1, 0)]]])]), '33'); put('3, Value before Empty', grid([(10 ** 15 + 1, [])]), '34')
# 10^9 pixels would be a line of 9 GB; one more column or row is Large. A count of 10^9 + 1 is 31,250 * 32,000 and more.
put('3, Large', grid([A(1, 0, 0, 10 ** 9 + 1, 1)], side=1), '37'); put('3, Large in both directions', grid([A(1, 0, 0, 32_000, 31_251)], side=1), '37')
# The sides of the map: at a whole number of pixels, one unit below it and one above it.
for edge, l in ((0, {19: 1, 20: 2, 21: 2, 29: 2, 30: 3}), (1, {19: 2, 20: 2, 21: 3, 29: 3, 30: 3})):
    for size, n in l.items(): put(f'3, {size} wide, edge {edge}', grid([A(7, 0, 0, size, 10)], edge, 1), [0, 1, n, *[7] * n]); put(f'3, {size} high, edge {edge}', grid([A(7, 0, 0, 10, size)], edge, 1), [0, n, 1, *[7] * n])
# Edges and squares. The map is set by a frame without a value of 30 by 30, whose edges lie on lines of the grid.
frame = A(None, 0, 0, 30, 30)
def touch(name, line, taken): put(f'3, touched: {name}', grid([frame, (1, area(line))], 0, 1), [0, 3, 3, *(1 if (r, c) in taken else M for r in range(3) for c in range(3))])
touch('a corner in the middle', [(15, 15)], {(1, 1)}); touch('a corner on a line of the grid', [(10, 15)], ()); touch('a corner where lines of the grid meet', [(10, 10)], ()); touch('a level edge', [(5, 15), (25, 15)], {(1, 0), (1, 1), (1, 2)}); touch('a level edge on a line', [(5, 10), (25, 10)], ())
touch('an upright edge', [(15, 5), (15, 25)], {(0, 1), (1, 1), (2, 1)}); touch('an upright edge on a line', [(10, 5), (10, 25)], ()); touch('through corners of squares', [(0, 0), (30, 30)], {(0, 2), (1, 1), (2, 0)}); touch('the other way', [(0, 30), (30, 0)], {(0, 0), (1, 1), (2, 2)})
touch('up to the side of a square', [(5, 15), (10, 15)], {(1, 0)}); touch('one unit into the next', [(5, 15), (11, 15)], {(1, 0), (1, 1)}); touch('around a corner of a square', [(9, 1), (13, 13)], {(2, 0), (2, 1), (1, 1)})
touch('level on a line of the grid, one unit up at one end', [(1, 10), (29, 11)], {(1, 0), (1, 1), (1, 2)})
# Each kind of value in pixels that are only touched, alone and over another outline. The centres of the north row and of the last column are outside.
for v, w in ((0, 0), (-1, -1), (None, M), (-10 ** 15, -10 ** 15)):
    put(f'3, touched, value {v}', grid([A(v, 0, 0, 34, 24)], 1, 1), [0, 3, 4, *[w] * 12]); put(f'3, touched, value {v} over 7', grid([A(7, 0, 0, 40, 30), A(v, 0, 0, 34, 24)], 1, 1), [0, 3, 4, *[w] * 12])
    put(f'3, centre, value {v} over 7', grid([A(7, 0, 0, 40, 30), A(v, 0, 0, 34, 24)], 1), [0, 3, 4, 7, 7, 7, 7, w, w, w, 7, w, w, w, 7])  # the north row has its centres at 25
# Many outlines: the last that takes a pixel has it, wherever it is in the list.
many = [A(v, 0, 0, 10, 10) for v in range(1, 12)]; put('3, eleven outlines', grid(many), [0, 1, 1, 11]); put('3, eleven outlines and one beside', grid([*many, A(3, 10, 0, 20, 10)]), [0, 1, 2, 11, 3]); put('3, the last without a value', grid([*many, A(None, 0, 0, 10, 10)]), [0, 1, 1, M])

# {1 Section 4}
SS, LL, HH = ('Sandstone', 'Sandstone', 'Eocene', 1200), ('Limestone', 'Limestone', 'Eocene', 600), ('Shale', 'Shale', 'Eocene', 400); NONE = [0, 0, 0, -1, 0]
def rock(name, l, new, code=None, group='QQ', age='ZZ', may=None, n=''):
    may = list(range(1, len(l) + 1)) if may is None else may
    put(f'4, {n or name} recommended', m.rock(0, 1, 1, group, name, age, l, may), new)
    if code: put(f'4, {n or name} code', m.rock(1, 0, 0, group, name, age, l, may), code)
rock('SHALE AND LIMESTONE', [SS, LL, HH], [0, 2, 2, 3, 0], [0, 1, 2, 2, 1], n='1'); rock('Sand', [SS, ('Alluvium', 'Sand', None, 2200)], [0, 2, 1, 1, 0], [0, 1, 2, 2, 0], n='2'); rock('LIMESTONE (LIMESTONE)/SANDSTONE', [SS, LL], [0, 1, 2, 2, 1], [0, 2, 4, 3, 0], n='3')
rock('QX', [SS], NONE, NONE, age='EOCENE', n='4 only the age'); rock('SHALE LIMESTONE', [LL, ('Shale', 'Shale', 'Jurassic', 1200)], [0, 2, 3, 2, 0], [0, 2, 3, 2, 0], age='Jurassic', n='4 the age decides')
for f, c in ((0, 3), (999, 3), (1000, 2), (1001, 2), (1499, 2), (1500, 2), (1501, 1), (10_000, 1), (None, -1)): rock('SHALE', [('Shale', 'Shale', 'Eocene', f)], [0, 1, 2, c, 0], [0, 1, 2, c, 0], n=f'5 factor {f}')
rock('QX', [(None, 'Rock', None, 2000)], NONE, NONE, group=None, age=None, n='6'); rock('SHALE', [HH, LL], NONE, NONE, may=[2], n='7')
bad = ('Shale', 'Shale', 'Eocene', 10_001); rock('SHALE', [bad], '43', '43', n='8 Factor'); rock('SHALE', [bad], '42', '42', may=[10 ** 6 + 1], n='8 May'); rock('SHALE', [HH, ('Shale', 'Shale', 'Eocene', -2)], '43', '43', may=[1], n='a factor below, of one that is not allowed')
KK = ('Shale', 'Shale', 'Eocene', 1200)
for may, o in (([1], 0), ([1, 2], 1), ([1, 1, 7], 0), ([2, 1], 1)): rock('SHALE', [HH, KK], [0, 1, 2, 3, o], [0, 1, 2, 3, o], may=may, n=f'9 may {may}')
gone = ('Shale', 'Shale', None, None); rock('SHALE', [gone, HH], [0, 1, 2, -1, 1], [0, 1, 2, -1, 1], n='10 one factor'); rock('SHALE', [HH, gone], [0, 1, 2, 3, 1], [0, 1, 2, 3, 1], n='10 the other one'); rock('SHALE', [gone, gone], [0, 1, 2, -1, 0], [0, 1, 2, -1, 0], n='10 none')
rock('SHALE\tLIMESTONE', [LL, HH], NONE, NONE, n='11'); rock('SHALE', [HH], [0, 1, 3, 3, 0], [0, 1, 4, 3, 0], age='EOCENE OF EOCENE', n='12'); rock('SANDSTONE', [('Sand/stone', 'Sand/stone', None, 5)], NONE, NONE, n='13')
for v in (10 ** 6, -10 ** 6): rock('SHALE', [HH], NONE, may=[v], n=f'may {v}')
rock('SHALE', [HH], '42', may=[-10 ** 6 - 1], n='may below'); rock('SHALE', [HH], NONE, may=[], n='may of nothing'); rock('SHALE', [], NONE, NONE, n='no aquifer'); rock(None, [HH], NONE, NONE, group=None, n='no text')
# No aquifer fits: there is no class, however well the age does.
rock('GRANITE', [SS, LL, HH], NONE, NONE, age='EOCENE EOCENE', n='no aquifer fits')
# Each of the four ways to fit, and the age behind it.
for n, g, name, p, mj in (('group in principal', 'Q', None, 'Q', None), ('group in major', 'Q', None, None, 'Q'), ('name in principal', None, 'Q', 'Q', None), ('name in major', None, 'Q', None, 'Q')): rock(name, [(p, mj, 'A', 5)], [0, 1, 2, 3, 0], [0, 1, 2, 3, 0], group=g, age='a', n=n)
# Where a text is cut, one character at a time, and where it is not: + . ' : ; _ and a line feed.
for c in ' ,/\\()&*-': rock(f'QX{c}SHALE', [HH], [0, 1, 2, 3, 0], n=f'cut at {c!r}'); rock('SHALE', [(f'QX{c}Shale{c}', None, None, 5)], [0, 1, 1, 3, 0], n=f'the aquifer cut at {c!r}')
for c in "+.':;_\n\xa0[]\u2013": rock(f'QX{c}SHALE', [HH], NONE, n=f'not cut at {c!r}')
for w in ('and', 'in', 'of', 'or', 'to', 'with', 'AND', 'With'): rock(w, [(w, None, None, 5)], NONE, [0, 1, 1, 3, 0], n=f'the word {w}')
for w in ('an', 'the', 'by', 'ands', 'wit', 'x'): rock(w, [(w, None, None, 5)], [0, 1, 1, 3, 0], [0, 1, 1, 3, 0], n=f'the word {w}')
# Letters next to A and Z, and one that is large outside A to Z: 64 @, 91 [, 96 `, 123 {, and E with an accent.
for a_, b_, w in (('A', 'a', 1), ('Z', 'z', 1), ('@', '`', 0), ('[', '{', 0), ('\xc9', '\xe9', 0), ('a', 'A', 1)): rock(a_, [(b_, None, None, 5)], [0, 1, 1, 3, 0] if w else NONE, [0, 1, 1, 3, 0] if w else NONE, n=f'{a_!r} and {b_!r}')
rock('b,c', [('a b,c', None, None, 5)], [0, 1, 2, 3, 0], [0, 1, 2, 3, 0], n='parts of a text with commas'); rock('AND', [('Sandstone', None, None, 5)], NONE, [0, 1, 1, 3, 0], n='inside a longer word')
for once, w in ((0, 3), (1, 2)): put(f'4, once {once}', m.rock(0, 0, once, None, 'a b a', None, [('a b', None, None, 5)], [1]), [0, 1, w, 3, 0])
for skip, w in ((0, 2), (1, 1)): put(f'4, skip {skip}', m.rock(0, skip, 0, None, 'a of', None, [('of a', None, None, 5)], [1]), [0, 1, w, 3, 0])
# Twelve aquifers with the same score: the first is chosen. With one more point for number 8 that is.
rock('SHALE', [HH] * 12, [0, 1, 2, 3, 0], n='twelve alike'); rock('SHALE', [HH] * 11 + [KK], [0, 1, 2, 3, 1], n='the last with another class'); rock('SHALE X', [HH] * 7 + [('Shale x', 'Shale', None, 1501)] + [HH] * 4, [0, 8, 3, 1, 0], n='number 8')
rock('SHALE', [KK] + [HH] * 3 + [('Shale Shale', None, None, 5)], [0, 1, 2, 2, 1], n='open to the second')
t = 'a' * 10_000
for n, l in (('group', dict(group=t)), ('age', dict(age=t))): rock('SHALE', [HH], [0, 1, 2, 3, 0], n=f'{n} of 10,000', **l); rock('SHALE', [bad], '41', may=[10 ** 7], n=f'{n} of 10,001', **{a: v + 'a' for a, v in l.items()})
rock(t, [HH], NONE, n='name of 10,000'); rock(t + 'a', [HH], '41', n='name of 10,001')
for i in range(3): rock('SHALE', [(*[None] * i, t, *[None] * (2 - i), 5)], NONE, n=f'text {i} of an aquifer, 10,000'); rock('SHALE', [(*[None] * i, t + 'a', *[None] * (2 - i), 5)], '41', may=[], n=f'text {i} of an aquifer, 10,001')

# {1 Section 7}
y = lambda name, take, texts, w: put(f'7, {name}', m.yields(take, texts), w)
y('1', 0, ['Upto 2%', ' 2-3% ', '8 - 18%', '-', None, 'Not Explored', '0.08', 'Upto 5-2%'], [0, 200, 300, 1800, -1, -1, -1, 800, 500]); y('2', 1, ['Upto 2%', '2-3%', '8 - 18%', '1-1.5%', '1-2.5'], [0, 200, 250, 1300, 125, 175])
y('3', 0, ['-', '2 - 3%', 'x'], [72, 2]); y('3 a small letter', 0, ['upto 2%'], [72, 1]); y('3 a tab', 0, ['Upto 2%\t'], [72, 1]); y('4', 0, [' ' * 10_001], '71'); y('4 one less', 0, [' ' * 10_000], [0, -1]); y('a long text that is unknown', 0, ['x' * 10_000], [72, 1]); y('Long comes first', 1, ['x', ' ' * 10_001], '71'); y('no text', 0, [], [0])
# All 37, with the figures of the table typed once more, for top and middle.
TOP = dict(zip(['', '-', 'Not Explored', 'Upto 1%', 'Upto 1.2%', 'Upto 1.5%', 'Up to 1.5%', 'Upto 2%', 'Upto 2.5%', 'Upto 3%', 'Upto 3 %', 'Upto 3.5%', 'Upto -3.5%', 'Upto 4%', 'Upto 5%', 'Upto 5-2%', 'Upto 6%', 'Upto 8%', '0.08', 'Upto 9%', 'Upto 15%', '1-1.5%', '1-2%', '1-2.5', '1.5-2%', '2-3%', '6 - 8%', '6 - 10%', '6 - 12%', '6 - 15%', '6 - 16%', '8 - 10%', '8 - 12%', '8 - 15%', '8 - 16%', '8 - 18%', '8 - 20%'],
    zip([-1, -1, -1, 100, 120, 150, 150, 200, 250, 300, 300, 350, 350, 400, 500, 500, 600, 800, 800, 900, 1500, 150, 200, 250, 200, 300, 800, 1000, 1200, 1500, 1600, 1000, 1200, 1500, 1600, 1800, 2000], [-1, -1, -1, 100, 120, 150, 150, 200, 250, 300, 300, 350, 350, 400, 500, 500, 600, 800, 800, 900, 1500, 125, 150, 175, 175, 250, 700, 800, 900, 1050, 1100, 900, 1000, 1150, 1200, 1300, 1400])))
for w, v in TOP.items():
    for take in (0, 1): y(f'{w!r}, take {take}', take, [w], [0, v[take]]); y(f'{w!r} between blanks', take, [f'  {w}   '], [0, v[take]])
    if w: y(f'{w!r} without its last character', 0, ['-', w[:-1]], [72, 2] if w[:-1] not in TOP else [0, -1, TOP[w[:-1]][0]]); y(f'{w!r} and one more', 0, [w + 'x'], [72, 1])
y('all in one list', 0, list(TOP), [0, *(v[0] for v in TOP.values())]); y('the last of all is unknown', 1, [*TOP, 'x', 'z'], [72, 38]); y('a no-break space', 0, ['\xa0-'], [72, 1]); y('no yield is given before the reason', 0, ['Upto 2%'] * 12 + ['?'], [72, 13])

# {1 Names that are not in the table, and signs that look like others}
for w in ('Shale', 'Alluvium', '2%', 'Upto 7%', 'Upto 10%', '3-2%', '8 - 14%', 'NOT EXPLORED', 'nan', 'None', '0.80', '.08', '0,08', '--', 'Upto2%', 'Upto  2%', '2\u20133%', '2\u22123%', '2\u20103%', '2-3\uff05', '2-3\u066a', '\u0412', '\u2014', '\u2212', '\uff0d', '\xad', '\u3000-', '\u200b-', '-\u2009', '\ufeff-', '\xa02-3%', '\uff12-3%', '\u06622-3%', 'U\u0440to 2%', 'Upt\u043e 2%', 'Upto\xa02%'): y(f'no text of the table: {w!r}', 0, [w], [72, 1])
for a_, b_ in (('\u0410', '\u0430'), ('\u0391', '\u03b1'), ('\uff21', '\uff41'), ('\u212a', 'k'), ('\u0130', 'i'), ('\u017f', 's')): rock(a_, [(b_, None, None, 5)], NONE, NONE, n=f'{a_!r} is not made small')
for c in '\u2212\u2010\u2013\uff0c\u060c\u3001\uff0f\u2044\u2215\uff08\uff09\uff06\u2217\xad\u3000\u2009\u200b': rock(f'QX{c}SHALE', [HH], NONE, n=f'not cut at {c!r}')

# {1 Lines}
for l, w in (('', '2'), (' ', '2'), ('7 0 0', '0'), ('\t7\r 0  0 ', '0'), ('7 0 0 0', '2'), ('7 0', '2'), ('7 2 0', '2'), ('7 -1 0', '2'), ('7 0 -1', '2'), ('7 0 1', '2'), ('7 0 1 -2', '2'), ('7 0 1 1', '2'), ('7 0 1 0', '0 -1'), ('5 0 0', '2'), ('6', '2'), ('0', '2'), ('1', '2'), ('8', '2'), ('-7 0 0', '2'), ('07 00 -0', '0'), ('7 0 0x', '1'), ('+7 0 0', '1'), ('7 - 0', '1'), ('7 0- 0', '1'),
    ('7 0.0 0', '1'), ('x', '1'), ('7 --0 0', '1'), ('4 0 0 0 -1 -1 -1 0 0', '0 0 0 -1 0'), ('4 0 0 0 -1 -1 -1 0', '2'), ('4 0 0 0 -1 -1 -1 0 1', '2'), ('4 0 0 0 -1 -1 -1 0 0 0', '2'), ('4 2 0 0 -1 -1 -1 0 0', '2'), ('4 0 2 0 -1 -1 -1 0 0', '2'), ('4 0 0 2 -1 -1 -1 0 0', '2'), ('4 0 0 0 -1 -1 -1 -1 0', '2'), ('4 0 0 0 -2 -1 -1 0 0', '2'),
    ('2 1 1 1 1 0 0 0', ' '.join(['0'] * 26)), ('2 1 1 1 1 0 -1 0', '2'), ('2 1 1 1 1 0 0 -1', '2'), ('2 1 1 1 1 0 0', '2'), ('2 1 1 1 1', '2'), ('2 1 1 1 1 0 0 0 0', '2'), ('2 1 1 1 1 1 1 -1 0', '2'), ('3 1 0 0 0 0', '35'), ('3 1 0 0 0', '2'), ('3 1 0 0 0 -1', '2'), ('3 1 0 0 0 0 0', '2'), ('3 1 0 0 1 1 5 -1', '2')): put(f'line {l!r}', l, w)

# {1 Files of sections 5 and 6}  The mode, the bytes, and the reason or what is given out.
def file(name, mode, args, want):
    build, answer = {'potential': (m.potential_file, m.potential), 'clart': (m.clart_file, m.clart), 'heights': (m.heights_file, m.heights)}[mode]
    FILES.append((f'{mode}, {name}', mode, build(*args), want, answer(*args)))
def raw(name, mode, bytes_, want): FILES.append((f'{mode}, {name}', mode, bytes_, want, want))
P = lambda name, pixels, want, own=True, lo=0, hi=0: file(name, 'potential', (own, lo, hi, pixels), want)
px = lambda l, rock_, line=0: [(d, 1, line, rock_) for d in l]
six = [0, 334, 335, 667, 668, 1000]
for r_, w in ((1, [1, 1, 1, 1, 2, 2]), (2, [1, 1, 2, 2, 3, 3]), (3, [2, 2, 3, 3, 3, 3])): P(f'1 rock {r_}', px(six, r_), w); P(f'1 rock {r_}, limits given', px(six, r_), w, False, 0, 1000); P(f'1 rock {r_}, a million times as much, one beside each limit', [(v, 1, 0, r_) for v in (0, 334_000_000, 334_000_001, 667_000_000, 667_000_001, 10 ** 9)], w)
P('2', px([0, 1000], 3, 1), [1, 1]); P('3', px([7] * 12, 3), [2] * 12); P('4', [(0, 0, 0, 2), (500, 1, 0, 2), (1000, 1, 0, 2)], [0, 1, 3]); P('4 given', [(0, 0, 0, 2), (500, 1, 0, 2), (1000, 1, 0, 2)], [0, 2, 3], False, 0, 1000); P('5', px([-5, 9, 5], 2), [1, 3, 1], False, 5, 5)
P('6', [(None, 1, 0, 1), (None, 1, 1, 1), (5, 1, None, 1), (5, 1, 0, None), (5, 1, 1, None)], [0] * 5); P('7 Limits', px([0], 1), 53, False, 2, 1); P('7 Bounds', px([0], 1), 52, False, 10 ** 15 + 1, 1); far = [(10 ** 15 + 1, 0, 0, 1)]; P('7 Density', far, 54); P('7 Limits before Density', far, 53, False, 2, 1)
P('8', [(0, 1, 0, None), (500, 1, 0, 2), (1000, 1, 0, 2)], [0, 2, 3]); P('8 no lineament', [(0, 1, None, 2), (500, 1, 0, 2), (1000, 1, 0, 2)], [0, 2, 3]); P('8 without the first', px([500, 1000], 2), [1, 3])
P('no pixel', [], []); P('none in the region', [(5, 0, 0, 1)] * 3, [0] * 3); P('a density that is missing sets no limit', [(None, 1, 0, 1), *px([500, 1000], 2)], [0, 1, 3])
B15 = 10 ** 15; P('the ends of the range', px([-B15, -332 * 10 ** 12, -332 * 10 ** 12 + 1, 334 * 10 ** 12, 334 * 10 ** 12 + 1, B15], 2), [1, 1, 2, 2, 3, 3])
for lo, hi, w in ((-B15, B15, [2]), (-B15 - 1, 0, 52), (0, B15 + 1, 52), (B15, B15, [1]), (1, 0, 53), (0, 0, [1])): P(f'lo {lo}, hi {hi}', px([0], 2), w, False, lo, hi)
P('a density of -10^15 - 1', [(-B15 - 1, 1, 0, 1)], 54)
P('the smallest is the last of many', px([1000 - i for i in range(1001)], 1), [2 if 1000 - i > 667 else 1 for i in range(1001)])
head = lambda *l: struct.pack('<4q', *l); pix = lambda d, *l: struct.pack('<q', d) + bytes(l)
raw('no file', 'potential', b'', 1); raw('31 bytes', 'potential', head(0, 0, 0, 0)[:31], 1); raw('a mark of 2', 'potential', head(2, 0, 0, 0), 1); raw('a mark of -1', 'potential', head(-1, 0, 0, 0), 1); raw('-1 pixels', 'potential', head(0, 0, 0, -1), 1); raw('10^9 pixels that are not there', 'potential', head(0, 0, 0, 10 ** 9), 2); raw('Long', 'potential', head(1, B15 + 1, 0, 10 ** 9 + 1), 51)
raw('one byte less', 'potential', head(0, 0, 0, 1) + pix(5, 1, 0, 1)[:-1], 2); raw('one byte more', 'potential', head(0, 0, 0, 1) + pix(5, 1, 0, 1) + b'\0', 2)
for n, l in (('region 2', (2, 0, 1)), ('lineament 3', (1, 3, 1)), ('rock 4', (1, 0, 4)), ('region 255', (255, 0, 1))): raw(n, 'potential', head(1, 9, 1, 2) + pix(5, 1, 0, 1) + pix(5, *l), 2)

C = lambda name, pixels, want, fill=0, top=None: file(name, 'clart', (fill, top, pixels), want)
slope = lambda *l, pot=1, i=1: [(i, pot, None if v is None else (F(v) ** 2).as_integer_ratio()) for v in l]
seven = ('1', '0.2', '0.2001', '0.2499', '0.25', '0.3', '0.3001')
for pot, w in ((1, [5, 1, 0, 0, 4, 4, 5]), (2, [5, 2, 2, 2, 4, 4, 5]), (3, [5, 3, 0, 0, 4, 4, 5])): C(f'1 potential {pot}', slope(*seven, pot=pot), w); C(f'1 potential {pot}, top given', slope(*seven, pot=pot), w, top=10_000); C(f'2 potential {pot}', slope(*seven, pot=pot), [5, pot, pot, pot, 4, 4, 5], 1)
C('3', slope(0, 0, pot=3), [3, 3]); C('4 beside 3', slope('0.1', 3), [1, 5]); C('4 beside 0.4', slope('0.1', '0.4'), [4, 5]); C('4 beside 3, top 40%', slope('0.1', 3), [4, 5], top=4000); C('4 beside 0.4, top 40%', slope('0.1', '0.4'), [4, 5], top=4000)
C('5', slope(1, i=0) + slope('0.1'), [255, 5]); C('7', slope(1, pot=None) + slope('0.1'), [255, 1]); C('7 by itself', slope('0.1'), [5])
T = lambda n, d=1: [(1, 1, (n, d))]
C('8 the largest', T(242_000_000), [5]); C('8 Slope', T(242_000_001), 63); C('8 Top', T(242_000_001), 62, top=10 ** 6 + 1); C('8 just above', T(242_000_000 * 10 ** 6 + 1, 10 ** 6), 63); C('Slope outside the region', [(0, 1, (242_000_001, 1))], 63)
fine = 16 * 10 ** 24; C('the finest denominator', T(1, fine), [5]); C('one finer', T(1, fine + 1), 63); C('one finer in lowest terms only', T(3, 3 * fine), [5]); C('two that go into it', T(2, 2 * fine + 2), 63); C('0 over a large one', T(0, 10 ** 38), [1])
C('top 0', slope(0, '0.01'), [1, 5], top=0); C('top 0, all flat', slope(0, pot=2), [2], top=0); C('top 1,000,000', slope(100, 20, 21, 25, 30, 31), [5, 1, 0, 4, 4, 5], top=10 ** 6); C('top -1', slope(0), 62, top=-1); C('top 1', slope('0.0001', '0.00002', '0.000021', '0.000025', '0.00003', '0.000031'), [5, 1, 0, 4, 4, 5], top=1)
C('missing', [(1, None, (0, 1)), (1, 1, None), (0, 1, (0, 1))], [255] * 3); C('no pixel', [], []); C('the steepest is the last of many', slope(*['0.1'] * 1000, 1), [1] * 1000 + [5]); C('the steepest is the first of many', slope(1, *['0.25'] * 1000), [5] + [4] * 1000)
one_ = bytes([1, 1]) + (0).to_bytes(16, 'little') + (1).to_bytes(16, 'little')
raw('no file', 'clart', b'', 1); raw('31 bytes', 'clart', head(0, 0, 0, 0)[:31], 1); raw('gap 2', 'clart', head(2, 0, 0, 0), 1); raw('gap -1', 'clart', head(-1, 0, 0, 0), 1); raw('top 2', 'clart', head(0, 2, 0, 0), 1); raw('-1 pixels', 'clart', head(0, 0, 0, -1), 1); raw('10^9 pixels that are not there', 'clart', head(0, 0, 0, 10 ** 9), 2); raw('Long', 'clart', head(0, 1, -1, 10 ** 9 + 1), 61); raw('one byte less', 'clart', head(0, 0, 0, 1) + one_[:-1], 2); raw('one byte more', 'clart', head(0, 0, 0, 1) + one_ + b'\0', 2)
raw('region 2', 'clart', head(0, 1, -1, 1) + b'\2' + one_[1:], 2); raw('potential 4', 'clart', head(0, 1, -1, 1) + b'\1\4' + one_[2:], 2); raw('a large T without a denominator is missing', 'clart', head(0, 0, 0, 1) + b'\1\1' + b'\xff' * 16 + b'\0' * 16, [255]); raw('the largest numbers of 16 bytes', 'clart', head(0, 0, 0, 1) + b'\1\1' + b'\xff' * 32, [5])

def H(name, h, w, l, want, east=None, south=None, rows=None, cols=None): file(name, 'heights', (h, w, east or [30_000] * h, south or [30_000] * h, h if rows is None else rows, w if cols is None else cols, l), want)
q = F(1, 100); H('6', 2, 3, [0, 300, 1200] * 2, [q, 4 * q, 9 * q] * 2)
H('8', 2, 2, [10 ** 6, *[-100_000] * 3], [242_000_000, 121_000_000, 121_000_000, 0], [1000] * 2, [1000] * 2); H('8 Height', 1, 1, [10 ** 6 + 1], 85); H('a height below', 1, 1, [-100_001], 85); H('the lowest and highest heights', 1, 2, [-100_000, 10 ** 6], [None] * 2)
H('one pixel', 1, 1, [5], [None]); H('one row', 1, 3, [1, 2, 3], [None] * 3); H('one column', 3, 1, [1, 2, 3], [None] * 3)
H('a missing height is no neighbour', 2, 3, [0, None, 0, 0, 0, 0], [None, None, None, 0, None, 0]); H('two neighbours that are missing', 3, 3, [None, 0, None, 0, 0, 0, None, 0, None], [None, None, None, None, 0, None, None, None, None])
# Sizes of its own row. In the middle east is 2,000 and south 4,000: 10 * 200 / 4,000 = 1/2 to the east, 10 * 800 / 8,000 = 1 to the south. Below it
# both are 1,000: 10 * 800 / 1,000 = 8 from one neighbour, 10 * 700 / 1,000 = 7 from the one above.
H('the sizes of its own row', 3, 3, [0, 0, 0, 0, 100, 200, 0, 800, 0], [0, 1, 4, F(1, 4), F(5, 4), F(1, 4), 64, 49, 68], [1000, 2000, 1000], [1000, 4000, 1000])
for v, w in ((1000, [0]), (999, 83), (10 ** 6, [0]), (10 ** 6 + 1, 83), (0, 83), (-1000, 83)): H(f'east {v}', 2, 2, [0] * 4, w * 4 if isinstance(w, list) else w, [1000, v]); H(f'south {v}', 2, 2, [0] * 4, w * 4 if isinstance(w, list) else w, None, [v, 1000])
H('Size, no row', 0, 1, [], 81, [], []); H('Size, no column', 1, 0, [], 81); H('Size, 40,001 columns', 1, 40_001, [0] * 40_001, 81); H('40,000 columns', 1, 40_000, [0] * 40_000, [None] * 40_000); H('Size, 40,001 rows', 40_001, 1, [0] * 40_001, 81, [1000]); H('Lists, east', 2, 1, [0] * 2, 82, [999]); H('Lists, south', 2, 1, [0] * 2, 82, None, [999] * 3)
H('Ground before Map', 1, 1, [0], 83, [999], None, 1, 1); H('Map, rows', 2, 2, [10 ** 7] * 6, 84, None, None, 3, 2); H('Map, columns', 2, 2, [10 ** 7] * 6, 84, None, None, 2, 3); H('Map, turned', 1, 2, [0] * 2, 84, None, None, 2, 1)
raw('no file', 'heights', b'', 1); raw('47 bytes', 'heights', b'\0' * 47, 1); raw('a list of -1', 'heights', struct.pack('<6q', 1, 1, -1, 1, 1, 1) + b'\0' * 4, 1); raw('one byte less', 'heights', m.heights_file(1, 1, [1000], [1000], 1, 1, [0])[:-1], 1); raw('one byte more', 'heights', m.heights_file(1, 1, [1000], [1000], 1, 1, [0]) + b'\0', 1); raw('nothing but zeros', 'heights', b'\0' * 48, 81)

# {1 Every place that has a limit}  The wrong number is late: in the last of several lines, parts, rings, corners, outlines, aquifers, texts or
# pixels. In front of it everything is right, and the last right number at the same place is taken.
fine_ = k((1, 1), (2, 1)); lines3 = lambda c, order=2: [(1, [fine_]), (12, [fine_, fine_]), (order, [fine_, [], [*fine_, c]])]
for c, w in (((X + 1, 0), 24), ((0, -Y - 1), 24), ((X, 0), 0)):
    q_ = ' '.join(map(str, ask(lines3(c), a=0))); put(f'2, the last corner of the last line {c}', q_, m.model(q_) if not w else str(w))
    r_ = [*area(rect(0, 0, K, K)), [rect(0, 0, 2 * K, K), [*rect(0, 0, K, K), c]]]; put(f'2, the last corner of a hole of the second part {c}', ask([], r=r_), str(w) if w else says())
    put(f'3, the last corner of the last outline {c}', grid([A(1, 0, 0, 10, 10), (2, r_)], side=10 ** 15), '33' if w else '36')
put('2, the order of the last line', ask(lines3((0, 0), 10 ** 6 + 1)), '26'); put('2, an empty outline and a wrong total', ask(through, r=[], total=5), '2'); put('2, no line and a wrong total', ask([], total=7), '2'); put('3, no outline and a wrong total', grid([], total=1), '2')
for v, w in ((10 ** 15, [0, 1, 1, 10 ** 15]), (10 ** 15 + 1, '34')): put(f'3, the value of the last outline {v}', grid([*many, A(None, 0, 0, 10, 10), A(v, 0, 0, 10, 10)]), w)
rock('SHALE', [*[HH] * 11, ('Shale', 'Shale', 'Eocene', 10_001)], '43', may=[1], n='the factor of the last aquifer'); rock('SHALE', [HH] * 3, '42', may=[1, 2, 3, 4, 5, 6, 7, 8, 9, 10 ** 6 + 1], n='the last number of may'); rock('SHALE', [*[HH] * 11, ('Shale', 'Shale', t + 'a', 5)], '41', may=[1], n='a text of the last aquifer')
y('the last text is too long', 0, ['-'] * 11 + [' ' * 10_001], '71')
for i in (1, 8, 11):
    pixels_ = lambda one: [one if j_ == i else (5, 1, 0, 1) for j_ in range(12)]; P(f'density {i} of 12 is wrong', pixels_((B15 + 1, 1, 0, 1)), 54); P(f'density {i} of 12 is at the limit', pixels_((B15, 1, 0, 1)), [2 if j_ == i else 1 for j_ in range(12)])
    raw(f'rock {i} of 12 is 4', 'potential', head(0, 0, 0, 12) + b''.join(pix(5, 1, 0, 4 if j_ == i else 1) for j_ in range(12)), 2)
    pixels_ = lambda one: [one if j_ == i else (1, 1, (0, 1)) for j_ in range(12)]; C(f'T {i} of 12 is wrong', pixels_((1, 1, (242_000_001, 1))), 63); C(f'T {i} of 12 is too fine', pixels_((1, 1, (1, fine + 1))), 63); C(f'T {i} of 12 is at the limit', pixels_((1, 1, (242_000_000, 1))), [5 if j_ == i else 1 for j_ in range(12)])
    raw(f'potential {i} of 12 is 4', 'clart', head(0, 0, 0, 12) + b''.join(bytes([1, 4 if j_ == i else 1]) + one_[2:] for j_ in range(12)), 2)
    H(f'height {i} of 12 is wrong', 3, 4, [10 ** 6 + 1 if j_ == i else 0 for j_ in range(12)], 85); H(f'height {i} of 12 is too low', 3, 4, [-100_001 if j_ == i else 0 for j_ in range(12)], 85)
for i in range(3): H(f'east {i} of 3 is wrong', 3, 2, [0] * 6, 83, [999 if j_ == i else 1000 for j_ in range(3)]); H(f'south {i} of 3 is wrong', 3, 2, [0] * 6, 83, None, [10 ** 6 + 1 if j_ == i else 1000 for j_ in range(3)])
H('Lists, east too long', 1, 1, [0], 82, [1000, 1000], None); raw('no numbers in east and south', 'heights', m.heights_file(1, 1, [], [], 1, 1, [0]), 82)

# {1 Below 0}  -1 and -9999 are marks of a missing value elsewhere. Here they are numbers like others where a number below 0 is allowed.
for v in (-1, -9999):
    put(f'3, value {v}, touched', grid([A(v, 0, 0, 10, 10)], 0, 1), [0, 1, 1, v]); put(f'3, value {v} over 5', grid([A(5, 0, 0, 20, 10), A(v, 0, 0, 10, 10)]), [0, 1, 2, v, 5])
    P(f'density {v}, the least', px([v, 1000 + v], 2), [1, 3]); P(f'density {v}, given', px([v], 2), [1], False, v, 0); P(f'limits up to {v}', px([v - 1000, v], 2), [1, 3], False, v - 1000, v); H(f'a height of {v}', 2, 2, [v] * 4, [0] * 4)

# {1 Two reasons in one input}  Each pair of neighbours in the order of the rule that can hold together. Without a corner there is no map that is too small or too large.
off = [(1, [[(0, 0), (X + 1, 0)]])]; far_ = lambda v: (v, area([(0, 0), (X + 1, 0), (0, 5)]))
for q_, w in ((ask(through, kx=0, total=100_000_001), 21), (ask(through, kx=0, a=-1), 22), (ask(off, a=-1), 23), (ask(off, times=5), 24), (ask([(10 ** 6 + 1, [])], times=5), 25),
    (grid([far_(1)], side=0, total=100_000_001), 31), (grid([far_(1)], side=0), 32), (grid([far_(10 ** 15 + 1)]), 33), (grid([(10 ** 15 + 1, [])]), 34),
    (m.rock(0, 0, 0, t + 'a', None, None, [], [10 ** 6 + 1]), 41), (m.rock(0, 0, 0, None, None, None, [('a', None, None, -2)], [10 ** 6 + 1]), 42), (m.yields(0, [' ' * 10_001, 'x']), 71)): put(f'two reasons, {w} before the next', q_, str(w))
bad_ = pix(B15 + 1, 1, 0, 1)
for n_, b_, w in (('a mark and Long', head(2, 0, 0, 10 ** 9 + 1), 1), ('Long and the length', head(0, 0, 0, 10 ** 9 + 1), 51), ('the length and Bounds', head(1, B15 + 1, 0, 1), 2), ('Bounds and Limits', head(1, B15 + 1, 0, 0), 52), ('Limits and Density', head(1, 1, 0, 1) + bad_, 53)): raw(f'two reasons, {n_}', 'potential', b_, w)
steep_ = b'\1\1' + (242_000_001).to_bytes(16, 'little') + (1).to_bytes(16, 'little')
for n_, b_, w in (('a mark and Long', head(0, 2, 0, 10 ** 9 + 1), 1), ('Long and the length', head(0, 0, 0, 10 ** 9 + 1), 61), ('the length and Top', head(0, 1, -1, 1), 2), ('Top and Slope', head(0, 1, -1, 1) + steep_, 62)): raw(f'two reasons, {n_}', 'clart', b_, w)
for n_, l_, w in (('the length and Size', (0, 1, [], [], 1, 1, []), 1), ('Size and Lists', (0, 1, [5], [], 1, 1, [0]), 81), ('Lists and Ground', (1, 1, [5, 5], [5], 1, 1, [0]), 82), ('Ground and Map', (1, 1, [5], [5], 1, 2, [0, 0]), 83), ('Map and Height', (1, 1, [1000], [1000], 1, 2, [0, 2 * 10 ** 6]), 84)): raw(f'two reasons, {n_}', 'heights', m.heights_file(*l_), w)

def given(mode, data):
    """What the file of an answer says. Fractions are compared in lowest terms, and heights_laws.ml proves how they are written."""
    if mode != 'heights': return list(data)
    two = [int.from_bytes(data[i:i + 16], 'little') for i in range(0, len(data), 16)]; return [F(n, d) if d else None if n == 0 else 'n / 0' for n, d in zip(two[::2], two[1::2])]
def check(run):
    bad = 0
    def differ(kind, name, got, want):
        nonlocal bad
        if got != want: bad += 1; print(kind, name, str(got)[:300], 'and not', str(want)[:300])
    with tempfile.TemporaryDirectory(prefix='recharge-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(''.join(l + '\n' for _, l, _ in E), newline=''); subprocess.run([run, i, o], check=True, capture_output=True); got = o.read_text().split('\n')
        differ('LINES', 'how many', len(got), len(E) + 1)
        for (n, l, w), g in zip(E, got): differ('WRONG', n, g, w); differ('MODEL', n, m.model(l), w)
        for n, mode, q, w, by_model in FILES:
            i.write_bytes(q); o.unlink(missing_ok=True); r = subprocess.run([run, mode, i, o], capture_output=True, text=True)
            differ('WRONG', n, int(r.stdout) if r.returncode == 2 and not o.exists() else (r.returncode, given(mode, o.read_bytes()) if o.exists() else r.stderr), w if isinstance(w, int) else (0, w)); differ('MODEL', n, by_model, w)
    print(f'examples: {len(E)} lines and {len(FILES)} files, {bad} wrong'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
