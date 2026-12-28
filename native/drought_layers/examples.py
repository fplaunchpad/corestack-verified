"""The examples of the rule and others for ties, the exact limits and every reason: examples.py PROGRAM [short]. They are run and not proved.
Each is a line and the line that is expected, worked out by hand from the words of the rule. With `short` the lines of a million numbers are left out. model.py has to agree with each."""
import pathlib, re, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import answer, flat
E = []
def put(name, q, want): E.append((name, q if isinstance(q, str) else ' '.join(map(str, q)), want))
say = lambda *l: ' '.join(map(str, l))
def box(a, b, c, d): return [(a, b), (c, b), (c, d), (a, d)]
def one(*ring): return [[list(ring)]]

# {1 Section 2}  The grid of the examples: 4 rows, 5 columns, lengths in tenths of a pixel of side 10 from the south-west corner.
def grid(claim, *os, s=10, x0=0, y0=40, down=4, across=5): return [2, claim, s, x0, y0, down, across, len(os)] + [v for o in os for v in flat(o)]
def in_(*places): return [0, len(places), *places]
def touch(*places): return [1, len(places), *places]
put('2, 1', grid(0, one(*box(0, 0, 20, 20))), say(0, *in_(10, 11, 15, 16))); put('2, 2', grid(0, one(*box(5, 5, 25, 25))), say(0, *in_(10, 11, 15, 16)))
put('2, 3', grid(0, one(*box(6, 6, 14, 14))), say(0, *touch(10, 11, 15, 16))); put('2, 4', grid(0, one(*box(10, 1, 14, 4))), say(0, *touch(16)))
put('2, 5', grid(0, one((1, 1), (9, 1))), say(0, *touch(15))); put('2, 5 no corner', grid(0, []), '0 0 0'); put('2, 5 rings without corners', grid(1, [[[], []], []]), '0 0 0'); put('2, 5 to the west', grid(0, one(*box(-30, 0, -10, 20))), '0 0 0')
two = one(*box(0, 0, 20, 10)), one(*box(10, 0, 30, 10)); put('2, 6 each', grid(0, *two), say(0, *in_(15, 16), *in_(16, 17))); put('2, 6 last', grid(1, *two), say(0, *in_(15), *in_(16, 17)))
put('2, 6 alike', grid(1, two[0], two[0]), say(0, *touch(15, 16), *in_(15, 16))); large = one(*box(0, 0, 30, 30)), one(*box(0, 0, 50, 40)); put('2, 6 the middle', grid(1, *large), say(0, *touch(5, 6, 7, 10, 11, 12, 15, 16, 17), *in_(*range(20))))
hole = [[box(0, 0, 30, 30), box(10, 10, 20, 20)]]; put('2, 7', grid(0, hole), say(0, *in_(5, 6, 7, 10, 12, 15, 16, 17)))
put('a part on a part', grid(0, [[box(0, 0, 30, 30)], [box(10, 10, 20, 20)]]), say(0, *in_(5, 6, 7, 10, 11, 12, 15, 16, 17))); put('two rings with one side', grid(0, [[box(0, 0, 10, 10), box(10, 0, 20, 10)]]), say(0, *in_(15, 16)))
put('two parts with one side', grid(0, [[box(0, 0, 5, 10)], [box(5, 0, 10, 10)]]), say(0, *in_(15))); put('a corner', grid(0, one((3, 3))), say(0, *touch(15))); put('a corner on a side', grid(0, one((10, 3))), '0 0 0'); put('a corner at the centre', grid(0, one((5, 5))), say(0, *touch(15)))
put('in one pixel', grid(0, one(*box(1, 1, 3, 3))), say(0, *touch(15))); put('a line on a side', grid(0, one((10, 0), (10, 40))), '0 0 0'); put('a line through corners', grid(0, one((0, 0), (40, 40))), say(0, *touch(3, 7, 11, 15)))
put('partly beyond', grid(0, one(*box(-20, -20, 4, 4))), say(0, *touch(15))); put('its centres are beyond', grid(0, one(*box(-30, 1, 3, 9))), say(0, *touch(15))); put('a centre on the north side', grid(0, one(*box(0, 0, 10, 5))), say(0, *touch(15))); put('a centre on the south side', grid(0, one(*box(0, 5, 10, 9))), say(0, *in_(15)))
put('the other way round', grid(0, one(*box(0, 0, 20, 20)[::-1])), say(0, *in_(10, 11, 15, 16)))
for name, more in (('s odd', dict(s=3)), ('s 0', dict(s=0)), ('s below 0', dict(s=-2)), ('s too large', dict(s=10**20 + 2)), ('no row', dict(down=0)), ('no column', dict(across=0)), ('rows', dict(down=100_001)), ('columns', dict(across=100_001)), ('x0', dict(x0=10**23 + 1)), ('y0', dict(y0=-10**23 - 1))): put(name, grid(0, one((1, 1)), **more), '20')
put('the largest grid', grid(0, one((1, 1)), s=10**20, x0=-10**23, y0=10**23, down=1, across=1), '0 0 0'); put('100,000 rows', grid(0, one((1, -1)), y0=0, down=100_000, across=1), say(0, *touch(0)))
put('a corner too far', grid(0, one((10**23 + 1, 0))), '21'); put('a corner as far as can be', grid(0, one((10**23, -10**23))), '0 0 0'); put('grid before corner', grid(0, one((10**24, 0)), s=1), '20'); put('no watershed', grid(0), '22'); put('claim 2', grid(2, one((1, 1))), '2')
# Areas. 10^14 units are a tenth of a metre, so a square with a side of k of these has k^2 hundredths of a square metre.
u = 10**14; put('2, 7 area', [1, 1, *flat([[[(x * 463_312_716_527_777_750 // 10, y * 463_312_716_527_777_750 // 10) for x, y in r] for r in hole[0]]])], '0 171726939')
put('areas', [1, 5, *flat(one(*box(0, 0, 3 * u, 5 * u))), *flat([]), *flat([[box(0, 0, 2 * u, 2 * u)], [box(u, u, 3 * u, 3 * u)]]), *flat([[box(0, 0, 2 * u, 2 * u), box(u, u, 3 * u, 3 * u)]]), *flat(one((0, 0), (u, u)))], '0 15 0 7 6 0')
put('a bow', [1, 1, *flat(one((0, 0), (4 * u, 4 * u), (4 * u, 0), (0, 4 * u)))], '0 8'); put('half a hundredth', [1, 2, *flat(one((0, 0), (u, 0), (0, u))), *flat(one((0, 0), (u, 0), (0, u - 1)))], '0 1 0'); put('no outline', [1, 0], '11'); put('area, a corner too far', [1, 1, *flat(one((0, 10**24)))], '10')

# {1 Section 3}
def group(figure, turn, times, groups, *m): return [3, figure, turn, times, groups, len(m), *(v for x in m for v in x)]
v = [[1, 10], [0, 0], [1, 15], [1, 7], [1, 8], [0, 0]]; w = [[1, 20], [1, 5], [1, 0], [0, 0], [1, 0], [1, 4]]; m = [[g, k, *a] for g, k, a in zip((1, 1, 1, 2, 2, 3), (1, 9, 3, 2, 2, 5), v)]; r = [a + b for a, b in zip(m, w)]
put('3, 1', group(1, 0, 1, 4, *m), '0 1 14 1 8 0 0 0 0'); put('3, 1 down', group(1, 1, 1, 4, *m), '0 1 13 1 7 0 0 0 0'); put('3, 1 up, times 100', group(1, 2, 100, 4, *m), '0 1 1375 1 750 0 0 0 0')
put('3, 2', group(2, 0, 4, 4, *r), '0 1 5 0 0 0 0 0 0'); put('3, 3', group(3, 0, 1, 4, *m), '0 1 15 1 7 0 0 0 0'); put('3, 4', group(3, 0, 1, 1, [1, 1, 1, 1], [1, 1, 1, 2], [1, 2, 1, 3]), '0 1 2')
for turn, want in ((0, (-2, 3, -3)), (1, (-3, 2, -3)), (2, (-2, 3, -2))):
    for a, x in zip((-5, 5, -51), want): put(f'half of {a}, turn {turn}', group(2, turn, 1, 1, [1, 1, 1, a, 1, 2 if abs(a) == 5 else 20]), f'0 1 {x}')
put('the middle two', group(3, 0, 1, 1, *[[1, 1, 1, x] for x in (4, 1, 3, 2)]), '0 1 2'); put('the middle one', group(3, 0, 1, 1, *[[1, 1, 1, x] for x in (5, 1, 3)]), '0 1 3'); put('the middle by weight', group(3, 0, 1, 1, [1, 5, 1, 9], [1, 1, 1, 1], [1, 3, 1, 2]), '0 1 9'); put('equal values', group(3, 0, 1, 1, [1, 1, 1, 7], [1, 1, 1, 7], [1, 1, 1, 0]), '0 1 7')
put('all missing', group(3, 0, 1, 2, [1, 1, 0, 0], [2, 9, 0, 0]), '0 0 0 0 0'); put('no member', group(1, 0, 1, 1), '0 0 0'); put('the second sum is below 0', group(2, 0, 1, 1, [1, 1, 1, 5, 1, -1]), '0 0 0'); put('ratio without weights', group(2, 0, 1, 1, [1, 9, 1, 5, 1, 1], [1, 1, 1, 1, 1, 1]), '0 1 3')
for name, q, want in (('G 0', group(1, 0, 1, 0), '30'), ('G too large', group(1, 0, 1, 1_000_001), '30'), ('group 0', group(1, 0, 1, 1, [0, 1, 1, 1]), '31'), ('group 2 of 1', group(1, 0, 1, 1, [2, 0, 1, 1]), '31'), ('weight 0', group(3, 0, 1, 1, [1, 0, 1, 1]), '32'), ('weight', group(2, 0, 1, 1, [1, 1_000_001, 1, 1, 1, 1]), '32'), ('weight of a missing value', group(1, 0, 1, 1, [1, 0, 0, 0]), '32'),
                      ('value', group(1, 0, 1, 1, [1, 1, 1, 10**12 + 1]), '33'), ('second value', group(2, 0, 1, 1, [1, 1, 0, 0, 1, -10**12 - 1]), '33'), ('the largest', group(1, 0, 10**6, 1, [1, 10**6, 1, 10**12]), f'0 1 {10**18}'), ('times 0', group(3, 0, 0, 1), '34'), ('times', group(1, 0, 1_000_001, 1), '34'), ('figure 4', group(4, 0, 1, 1), '2'), ('turn 3', group(1, 3, 1, 1), '2'),
                      ('a mark of 2', group(1, 0, 1, 1, [1, 1, 2, 1]), '2'), ('missing 5', group(1, 0, 1, 1, [1, 1, 0, 5]), '2'), ('a number too many', group(1, 0, 1, 1) + [1], '2')): put(name, q, want)

# {1 Section 4}
def store(half, kind, scale, limit, *v): return [4, half, kind, scale, *limit, len(v), *(x for a in v for x in (a or (0, 0, 1)))]
def kept(k, moved=0): return [k, 3, moved, 1, k]
NO = (0, 0, 1); val = lambda p, q: (1, p, q); gone = lambda k: [k, 0, 0, 0, 0]; low = lambda k: [k, 1, 0, 1, k]; high = lambda k: [k, 2, 0, 1, k]
put('4, 1 even', store(0, 0, 1, NO, val(396, 10), val(5, 2), val(-5, 2), val(-7, 2)), say(0, *kept(40), *kept(2), *kept(-2), *kept(-4))); put('4, 1 up', store(1, 0, 1, NO, val(5, 2), val(-5, 2), val(-7, 2), val(-1, 2)), say(0, *kept(3), *kept(-2), *kept(-3), *kept(0)))
put('4, 2', store(0, 0, 1, NO, val(327674, 10), val(65535, 2), val(-40000, 1), None), say(0, *kept(32767), *high(32767), *low(-32767), *gone(-32768)))
put('4, 3', store(0, 1, 1, NO, val(-1, 2), val(-1, 1), val(65535, 1), None), say(0, *kept(0), *low(0), *high(65534), *gone(65535)))
put('4, 4', store(0, 0, 1, (1, 40, 1), val(396, 10), val(394, 10)), say(0, *kept(40, 1), *kept(39))); put('4, 4 upto', store(0, 0, 1, (2, 50, 1), val(504, 10), val(50, 1)), say(0, *kept(50, 1), *kept(50))); put('4, 4 scale 100', store(0, 0, 100, (1, -3, 2), val(-15024, 10000)), say(0, *kept(-150, 1)))
put('the lowest of int16', store(0, 0, 1, NO, val(-65535, 2), val(-327674, 10), val(-32768, 1)), say(0, *low(-32767), *kept(-32767), *low(-32767))); put('the lowest, half up', store(1, 0, 1, NO, val(-65535, 2), val(-65536, 2)), say(0, *kept(-32767), *low(-32767)))
put('the highest of uint16', store(0, 1, 1, NO, val(131069, 2), val(131068, 2), val(131070, 2)), say(0, *kept(65534), *kept(65534), *high(65534))); put('the highest, half up', store(1, 1, 1, NO, val(131069, 2), val(-1, 2), val(-51, 100)), say(0, *high(65534), *kept(0), *low(0)))
put('low moves', store(0, 0, 1, (1, -35000, 1), val(-40000, 1), None), say(0, -32767, 1, 1, 1, -32767, *gone(-32768)))
for name, q, want in (('scale 0', store(0, 0, 0, NO), '40'), ('scale', store(0, 0, 1_000_001, NO), '40'), ('nothing to store', store(0, 0, 1_000_000, NO), '0'), ('q 0', store(0, 0, 1, NO, (1, 1, 0)), '2'), ('limit over 0', store(0, 0, 1, (1, 5, 0)), '2'), ('no limit, 5', store(0, 0, 1, (0, 5, 1)), '2'), ('kind 2', store(0, 2, 1, NO), '2'), ('half 2', store(2, 0, 1, NO), '2')): put(name, q, want)

# {1 Section 5}
def mask(reach, o, s=10, x0=0, y0=100): return [5, s, x0, y0, reach, *flat(o)]
put('5, 1', mask(5, one(*box(32, 32, 34, 34))), '0 6 2 2 2 1 1 1 1'); put('5, 2', mask(0, one(*box(30, 30, 40, 40))), '0 6 3 1 1 1'); put('5, 3', mask(6, one((35, 35), (35, 35), (35, 35))), '0 5 2 3 3 0 1 0 1 1 1 0 1 0')
put('a line on a line of the grid', mask(0, one((30, 5), (30, 25))), '0 7 3 3 0'); put('a corner of the grid', mask(0, one((30, 30))), '0 7 3 0 0'); put('a large reach', mask(50, one((35, 35)), s=60, y0=60), say(0, -1, -1, 3, 3, *[1] * 9))
put('a circle of 5 at a corner of 3 and 4', mask(5, one((13, 86))), '0 0 0 2 2 1 1 1 1'); put('one more', mask(5, one((14, 86))), '0 0 0 2 2 0 1 1 1'); put('a hole that is not near', mask(0, [[box(0, 0, 50, 50), box(5, 5, 45, 45)]]), say(0, 5, 0, 5, 5, *[1] * 5, *[1, 0, 0, 0, 1] * 3, *[1] * 5))
put('below 0', mask(0, one(*box(-25, 125, -15, 135))), '0 -4 -3 2 2 1 1 1 1')
for name, q, want in (('mask, s', mask(0, one((1, 1)), s=5), '50'), ('mask, corner', mask(0, one((0, 10**24))), '51'), ('reach', mask(-1, one((1, 1))), '52'), ('reach too large', mask(10**20 + 1, []), '52'), ('no corner', mask(10**20, [[[]]]), '53'), ('no part', mask(0, []), '53'), ('columns of the mask', mask(0, one((0, 0), (10**6 + 1, 0))), '54'), ('rows of the mask', mask(500_001, one((0, 0))), '54')): put(name, q, want)

# {1 Section 6}
def tiles(size, down, across, row0, col0, bits, *t, gap=-9): return [6, size, down, across, row0, col0, gap, len(bits), *bits, len(t), *(v for h, w, made, values in t for v in (h, w, made, size, size, *values))]
def tile(k): return [10 * k + j for j in (1, 2, 3, 4)]
four = (0, 0, 5, tile(1)), (1, 0, 5, tile(2)), (1, 0, 7, tile(3)), (0, 1, 5, tile(4)); part = 2, 2, 3, 1, 1, [1, 1, 1, 1, 1, 0]
put('6, 1', tiles(*part, *four), '0 14 33 34 42 -9 -9 1 1 1'); put('6, 2', tiles(2, 1, 2, 0, -1, [1, 1], (-1, 0, 1, tile(1))), '0 12 -9 1 0 0'); put('6, 3', [6, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 5], '62')
put('equal made', tiles(2, 1, 1, 0, 0, [1], (0, 0, 5, tile(1)), (0, 0, 5, tile(2))), '0 11 0'); put('the newest first', tiles(2, 1, 1, 0, 0, [1], (0, 0, 6, tile(1)), (0, 0, 5, tile(2))), '0 11 0'); put('no mask', tiles(2, 1, 2, 0, 0, [0, 0]), '0 -9 -9 0')
put('the last row and column', tiles(2, 1, 1, 1, 1, [1], (0, 0, 5, tile(1))), '0 14 0'); put('the row after it', tiles(2, 1, 1, 2, 1, [1], (0, 0, 5, tile(1))), '0 -9 1 0 1'); put('missing by h and then v', tiles(1, 2, 2, 0, 0, [1] * 4), '0 -9 -9 -9 -9 4 0 0 0 1 1 0 1 1'); put('a value like the gap', tiles(2, 1, 1, 0, 0, [1], (0, 0, 5, [-9] * 4)), '0 -9 0')
for name, q, want in (('size 0', tiles(0, 1, 1, 0, 0, [1]), '60'), ('size', tiles(10_001, 1, 1, 0, 0, [1]), '60'), ('down', tiles(1, 0, 1, 0, 0, []), '60'), ('row0', tiles(1, 1, 1, 10**9 + 1, 0, [1]), '60'), ('col0', tiles(1, 1, 1, 0, -10**9 - 1, [1]), '60'), ('short mask', tiles(1, 1, 2, 0, 0, [1]), '61'), ('a mask of 2', tiles(1, 1, 1, 0, 0, [2]), '61'), ('gap', tiles(1, 1, 1, 0, 0, [1], gap=2**31), '62'),
                      ('the lowest gap', tiles(1, 1, 1, 0, 0, [1], gap=-2**31), f'0 {-2**31} 1 0 0'), ('a value', tiles(1, 1, 1, 0, 0, [1], (5, 5, 1, [-2**31 - 1])), '62'), ('h', tiles(1, 1, 1, 0, 0, [1], (10**18 + 1, 5, 1, [1])), '62'), ('made', tiles(1, 1, 1, 0, 0, [1], (5, 5, -10**18 - 1, [1])), '62'), ('far tiles', tiles(1, 1, 1, 10**9, -10**9, [1], (-10**9, 10**9, 10**18, [7])), '0 7 0')): put(name, q, want)

# {1 No question}
put('no number', '', '2'); put('a word', '3 x', '1'); put('a plus', '+1', '1'); put('question 0', '0', '2'); put('question 7', '7 1', '2'); put('blanks', ' \t 3 1 0 1 1 0 ', '0 0 0'); put('zeros', '003 1 -0 1 1 0', '0 0 0'); put('a huge count', f'1 {10**30}', '2'); put('a count below 0', '1 1 -1', '2')

# {1 Both sides of every limit}  A limit of the rule, a number on it, which is right, and the next one, which is not. The answers are from the words of
# the rule: a grid that lies far from the outline has no pixels, a map without tiles has the gap, and so on.
T23, T20, T18 = 10**23, 10**20, 10**18; dot = one((1, 1)); at = lambda x, y: one((x, y))
for name, q, want in (('s 2', grid(0, at(1, 39), s=2, down=1, across=1), '0 1 1 0'), ('s 1', grid(0, dot, s=1), '20'), ('s 10^20 is even', grid(0, at(1, 39), s=T20, down=1, across=1), '0 1 1 0'),
                      ('x0 10^23', grid(0, dot, x0=T23), '0 0 0'), ('x0 -10^23', grid(0, dot, x0=-T23), '0 0 0'), ('x0 below', grid(0, dot, x0=-T23 - 1), '20'), ('y0 10^23', grid(0, dot, y0=T23), '0 0 0'), ('y0 -10^23', grid(0, dot, y0=-T23), '0 0 0'), ('y0 above', grid(0, dot, y0=T23 + 1), '20'),
                      ('100,000 columns', grid(0, at(999_995, 5), y0=10, down=1, across=100_000), '0 1 1 99999'), ('the other far corner', grid(0, at(-T23, T23)), '0 0 0'), ('x too low', grid(0, at(-T23 - 1, 0)), '21'), ('y too high', grid(0, at(0, T23 + 1)), '21'), ('y too low', grid(0, at(0, -T23 - 1)), '21'),
                      ('area, the far corners', [1, 2, *flat(at(T23, -T23)), *flat(at(-T23, T23))], '0 0 0'), *((f'area, {x} {y}', [1, 1, *flat(at(x, y))], '10') for x, y in ((T23 + 1, 0), (-T23 - 1, 0), (0, T23 + 1), (0, -T23 - 1))),
                      ('G 1,000,001 and a wrong group', group(1, 0, 1, 1_000_001, [0, 1, 1, 1]), '30'), ('group G', group(1, 0, 1, 2, [2, 1, 1, 5]), '0 0 0 1 5'), ('group 3 of 2', group(1, 0, 1, 2, [3, 1, 1, 5]), '31'), ('the largest weight', group(3, 0, 1, 1, [1, 1_000_000, 1, 5]), '0 1 5'), ('a weight above it', group(3, 0, 1, 1, [1, 1_000_001, 1, 5]), '32'),
                      ('the lowest value', group(3, 0, 1, 1, [1, 1, 1, -10**12]), f'0 1 {-10**12}'), ('a value below it', group(3, 0, 1, 1, [1, 1, 1, -10**12 - 1]), '33'), ('the largest second', group(2, 0, 1, 1, [1, 1, 1, 10**12, 1, 10**12]), '0 1 1'), ('a second above it', group(2, 0, 1, 1, [1, 1, 1, 1, 1, 10**12 + 1]), '33'), ('the lowest second', group(2, 0, 1, 1, [1, 1, 1, 1, 1, -10**12]), '0 0 0'),
                      ('times 1,000,000', group(1, 0, 1_000_000, 1, [1, 1, 1, 3]), '0 1 3000000'), ('scale 1,000,000', store(0, 0, 1_000_000, NO, val(1, 1000)), say(0, *kept(1000))), ('scale 1', store(0, 0, 1, NO, val(3, 1)), say(0, *kept(3))),
                      ('mask, s 2', mask(0, one(*box(0, 0, 2, 2)), s=2, y0=2), '0 0 0 1 1 1'), ('mask, s 0', mask(0, dot, s=0), '50'), ('mask, s 10^20', mask(0, at(1, 1), s=T20, y0=T20), '0 0 0 1 1 1'), ('mask, s too large', mask(0, dot, s=T20 + 2), '50'),
                      ('mask, the grid as far as can be', mask(0, one((T23 - 1, -T23)), s=2, x0=T23, y0=-T23), '0 0 -1 0 1'), ('mask, x0', mask(0, dot, x0=T23 + 1), '50'), ('mask, x0 below', mask(0, dot, x0=-T23 - 1), '50'), ('mask, y0', mask(0, dot, y0=T23 + 1), '50'), ('mask, y0 below', mask(0, dot, y0=-T23 - 1), '50'),
                      ('mask, a corner as far as can be', mask(0, one((T23, T23)), x0=T23 - 10, y0=T23), '0 0 1 0 0'), *((f'mask, {x} {y}', mask(0, one((x, y))), '51') for x, y in ((T23 + 1, 0), (-T23 - 1, 0), (0, T23 + 1), (0, -T23 - 1))),
                      ('the largest reach', mask(T20, one((T20 // 2, T20 // 2)), s=T20, y0=T20), say(0, -1, -1, 3, 3, *[1] * 9)), ('a reach above it', mask(T20 + 1, one((T20 // 2, T20 // 2)), s=T20, y0=T20), '52'), ('100,001 columns', mask(0, one((0, 5), (1_000_001, 5))), '54'), ('100,001 rows', mask(0, one((5, 0), (5, 1_000_001)), y0=1_000_010), '54'),
                      ('a tile of 10,000 that is not there', tiles(10_000, 1, 1, 9_999, 10_000, [1]), '0 -9 1 1 0'), ('no column in the map', tiles(1, 1, 0, 0, 0, []), '60'), ('100,001 rows in the map', tiles(1, 100_001, 1, 0, 0, []), '60'), ('100,001 columns in the map', tiles(1, 1, 100_001, 0, 0, []), '60'),
                      ('row0 -10^9 and col0 10^9', tiles(1, 1, 1, -10**9, 10**9, [1]), f'0 -9 1 {10**9} {-10**9}'), ('row0 below', tiles(1, 1, 1, -10**9 - 1, 0, [1]), '60'), ('col0 above', tiles(1, 1, 1, 0, 10**9 + 1, [1]), '60'), ('a long mask', tiles(1, 1, 2, 0, 0, [1, 1, 1]), '61'), ('a mask of -1', tiles(1, 1, 1, 0, 0, [-1]), '61'),
                      ('the largest gap', tiles(1, 1, 1, 0, 0, [0], gap=2**31 - 1), f'0 {2**31 - 1} 0'), ('a gap below', tiles(1, 1, 1, 0, 0, [1], gap=-2**31 - 1), '62'), ('the ends of values', tiles(1, 1, 2, 0, 0, [1, 1], (0, 0, 1, [-2**31]), (1, 0, 1, [2**31 - 1])), f'0 {-2**31} {2**31 - 1} 0'), ('a value above', tiles(1, 1, 1, 0, 0, [1], (5, 5, 1, [2**31])), '62'),
                      ('the ends of h, v and made', tiles(1, 1, 1, 0, 0, [1], (T18, -T18, T18, [1]), (-T18, T18, -T18, [1]), (0, 0, -T18, [4])), '0 4 0'), *((f'tile {h} {v} {k}', tiles(1, 1, 1, 0, 0, [1], (h, v, k, [1])), '62') for h, v, k in ((-T18 - 1, 0, 0), (0, T18 + 1, 0), (0, -T18 - 1, 0), (0, 0, T18 + 1))),
                      ('four values in one row', [6, 2, 1, 1, 0, 0, -9, 1, 1, 1, 0, 0, 1, 1, 4, 1, 2, 3, 4], '62'), ('a wrong tile that is not used', [6, 1, 1, 1, 0, 0, -9, 1, 1, 1, 7, 7, 1, 1, 2, 5, 5], '62')): put(name, q, want)
# {1 Both sides of what the two statements share}
# A point of a side strictly within: x + y = 19, 20 and 21 beside the corner (10, 10) of four pixels, and a corner one unit to each side of a side.
for k, want in ((19, (10, 15, 16)), (20, (10, 16)), (21, (10, 11, 16))): put(f'a line at {k}', grid(0, one((1, k - 1), (k - 1, 1))), say(0, *touch(*want)))
for x, y, want in ((9, 3, touch(15)), (11, 3, touch(16)), (3, 9, touch(15)), (3, 10, in_()), (3, 11, touch(10))): put(f'a corner at {x} {y}', grid(0, at(x, y)), say(0, *want))
# A centre on each side of a square, and one unit beside it.
for a, b, c, d, want in ((5, 1, 9, 9, in_(15)), (6, 1, 9, 9, touch(15)), (1, 1, 5, 9, touch(15)), (1, 1, 6, 9, in_(15)), (1, 5, 9, 9, in_(15)), (1, 6, 9, 9, touch(15)), (1, 1, 9, 5, touch(15)), (1, 1, 9, 6, in_(15))): put(f'a centre and {a} {b} {c} {d}', grid(0, one(*box(a, b, c, d))), say(0, *want))
# A slanted side through the centre (5, 5). With the outline to the east of it the centre is on a west side and in, else on an east side and out.
put('a centre on a slanted west side', grid(0, one((1, 1), (9, 1), (9, 9))), say(0, *in_(15))); put('a centre on a slanted east side', grid(0, one((1, 1), (9, 9), (1, 9))), say(0, *touch(15)))
# Near: squares side by side at 5 from (35, 35), and the corner of a square at (3, 4) from a point of the outline, on each axis.
put('exactly the reach', mask(5, one((35, 35))), '0 6 3 1 1 1'); put('a reach of 4 beside the side at 5', mask(4, one((35, 35))), '0 6 3 1 1 1')
put('the middle of a side is near', mask(5, one((-1000, 85), (1000, 85))), say(0, 1, -101, 1, 202, *[1] * 202)); put('beyond the end of a side', mask(5, one((14, 86), (24, 86))), '0 0 0 2 3 0 1 1 1 1 1'); put('3 and 4 from the end of a side', mask(5, one((13, 86), (23, 86))), '0 0 0 2 3 1 1 1 1 1 1')
# The middle: 3 of 6, 2 of 5 and 3 of 5 of the weight.
for a, b, want in ((3, 3, 1), (2, 3, 2), (3, 2, 1)): put(f'weights {a} and {b}', group(3, 0, 1, 1, [1, a, 1, 1], [1, b, 1, 2]), f'0 1 {want}')
# Rounding: 7/3 and 8/3, 12/5 and 13/5, on both sides of 0.
for a, b, wants in ((7, 3, (2, 2, 3)), (8, 3, (3, 2, 3)), (-7, 3, (-2, -3, -2)), (-8, 3, (-3, -3, -2)), (12, 5, (2, 2, 3)), (13, 5, (3, 2, 3)), (6, 3, (2, 2, 2)), (-6, 3, (-2, -2, -2))):
    for turn, x in enumerate(wants): put(f'{a} / {b}, turn {turn}', group(2, turn, 1, 1, [1, 1, 1, a, 1, b]), f'0 1 {x}')
put('beside a half', store(0, 0, 1, NO, val(249, 100), val(251, 100), val(-249, 100), val(-251, 100), val(7, 2), val(-3, 2)), say(0, *kept(2), *kept(3), *kept(-2), *kept(-3), *kept(4), *kept(-2)))
put('on a limit, below', store(0, 0, 1, (1, 40, 1), val(40, 1), val(404, 10), val(39, 1)), say(0, *kept(40), *kept(40), *kept(39))); put('on a limit, upto', store(0, 0, 1, (2, 50, 1), val(506, 10), val(496, 10), val(51, 1)), say(0, *kept(51), *kept(50), *kept(51)))
# Areas: a square metre has 100 hundredths, and 1/2 of one hundredth goes up.
put('a square metre', [1, 1, *flat(one(*box(0, 0, 10 * u, 10 * u)))], '0 100'); put('one and a half', [1, 2, *flat(one((0, 0), (3 * u, 0), (0, u))), *flat(one((0, 0), (3 * u - 1, 0), (0, u)))], '0 2 1')

# What was open to a mistake that both statements make alike.
put('a first value without a second', group(2, 0, 1, 1, [1, 1, 1, 5, 0, 0], [1, 1, 1, 3, 1, 1]), '0 1 3'); put('times has no part in a median', group(3, 0, 10, 1, [1, 1, 1, 7]), '0 1 7')
put('far from all sides and in', mask(0, one(*box(0, 0, 50, 50))), say(0, 5, 0, 5, 5, *[1] * 25)); put('a tile where the mask is 0', tiles(2, 1, 2, 0, 0, [0, 1], (0, 0, 5, tile(1))), '0 -9 12 0')
put('corner before reach', mask(-1, one((T23 + 1, 0))), '51'); put('a number behind the outlines', [1, 1, 0, 5], '2'); put('a number behind the outline of a mask', mask(0, one((5, 5))) + [5], '2'); put('a word among numbers', '1 1 x 0', '1')
put('the second ring touches', grid(0, [[[(1, 1)], [(21, 1)]]]), say(0, *touch(15, 17)))
# The corner (10, 90) of the first pixel is 5 from the point (13, 86), in the middle of a slanted side; for the second line it is 29/5 away.
put('5 from a slanted side', mask(5, one((9, 83), (17, 89))), '0 0 0 3 3 1 1 1 1 1 1 1 1 0'); put('more than 5 from a slanted side', mask(5, one((9, 82), (17, 88))), '0 0 0 3 3 0 1 1 1 1 1 1 1 0')

# {1 Two reasons at once}  The first in the order of the rule is given: each pair of neighbours that can be there together, and others.
big, odd = 10**12 + 1, T23 + 1
for name, q, want in (('grid and corner', grid(0, at(odd, 0), s=3), '20'), ('grid and no watershed', grid(0, s=3), '20'), ('groups and group', group(1, 0, 1, 0, [1, 1, 1, 1]), '30'), ('group and weight', group(1, 0, 1, 1, [2, 0, 1, 1]), '31'), ('group and weight of two members', group(1, 0, 1, 1, [1, 0, 1, 1], [2, 1, 1, 1]), '31'),
                      ('weight and value', group(1, 0, 1, 1, [1, 0, 1, big]), '32'), ('weight and value of two members', group(1, 0, 1, 1, [1, 1, 1, big], [1, 0, 1, 1]), '32'), ('value and times', group(1, 0, 0, 1, [1, 1, 1, big]), '33'), ('second value and times', group(2, 0, 0, 1, [1, 1, 1, 1, 1, big]), '33'), ('weight and times', group(1, 0, 0, 1, [1, 0, 1, 1]), '32'),
                      ('grid and corner of a mask', mask(0, at(odd, 0), s=5), '50'), ('grid and reach', mask(-1, dot, s=5), '50'), ('grid and no corner', mask(0, [], s=5), '50'), ('corner and size of a mask', mask(0, one((odd, 0), (0, 0))), '51'), ('reach and no corner', mask(-1, []), '52'), ('reach and size of a mask', mask(-1, one((0, 0), (10**7, 0))), '52'),
                      ('size and mask', tiles(0, 1, 1, 0, 0, [2]), '60'), ('size and length of the mask', tiles(1, 100_001, 1, 0, 0, [1]), '60'), ('size and gap', tiles(0, 1, 1, 0, 0, [1], gap=2**31), '60'), ('mask and gap', tiles(1, 1, 1, 0, 0, [2], gap=2**31), '61'), ('mask and tile', tiles(1, 1, 1, 0, 0, [2], (5, 5, 1, [2**31])), '61'), ('length of the mask and tile', tiles(1, 1, 2, 0, 0, [1], (5, 5, 1, [2**31])), '61'),
                      ('no question and a reason', group(4, 0, 0, 1), '2'), ('a word and no question', '9 1x', '1'), ('a word and a reason', '3 1 0 0 1 0 x', '1')): put(name, q, want)
# {1 Below 0}
for name, q, want in (('made before 0', tiles(1, 1, 1, 0, 0, [1], (0, 0, -5, [7]), (0, 0, -4, [8])), '0 8 0'), ('made before 0, the newest first', tiles(1, 1, 1, 0, 0, [1], (0, 0, -4, [8]), (0, 0, -5, [7])), '0 8 0'), ('made at 0 and before', tiles(1, 1, 1, 0, 0, [1], (0, 0, -9, [7]), (0, 0, 0, [8])), '0 8 0'), ('made before 0 and after', tiles(1, 1, 1, 0, 0, [1], (0, 0, 3, [8]), (0, 0, -9, [7])), '0 8 0'), ('equal made before 0', tiles(1, 1, 1, 0, 0, [1], (0, 0, -5, [7]), (0, 0, -5, [8])), '0 7 0'),
                      ('missing from -1 on, h', tiles(1, 1, 3, 0, -1, [1, 1, 1]), '0 -9 -9 -9 3 -1 0 0 0 1 0'), ('missing from -1 on, v', tiles(1, 3, 1, -1, 0, [1, 1, 1]), '0 -9 -9 -9 3 0 -1 0 0 0 1'), ('the last pixel of tile -1 -1', tiles(2, 1, 1, -1, -1, [1], (-1, -1, 1, tile(1)), (0, 0, 1, tile(2)), (1, 1, 1, tile(3))), '0 14 0'), ('the first pixel of tile -1 -1', tiles(2, 1, 1, -2, -2, [1], (-1, -1, 1, tile(1))), '0 11 0'), ('row -3 of size 2', tiles(2, 1, 1, -3, 0, [1], (0, -2, 1, tile(1))), '0 13 0'),
                      ('the middle below 0', group(3, 0, 1, 1, *[[1, 1, 1, x] for x in (-3, -1, -2)]), '0 1 -2'), ('the middle of -5 and 4', group(3, 0, 1, 1, [1, 1, 1, 4], [1, 1, 1, -5]), '0 1 -5'), ('the middle of -4 and 5', group(3, 0, 1, 1, [1, 1, 1, 5], [1, 1, 1, -4]), '0 1 -4'), ('a mean of values below 0', group(1, 0, 1, 1, [1, 1, 1, -4], [1, 3, 1, 8]), '0 1 5'),
                      ('both sums below 0', group(2, 0, 1, 1, [1, 1, 1, -6, 1, -2]), '0 0 0'), ('a second below 0 in a sum above 0', group(2, 0, 1, 1, [1, 1, 1, 6, 1, -1], [1, 1, 1, 6, 1, 4]), '0 1 4'), ('a first sum below 0', group(2, 0, 1, 1, [1, 1, 1, -6, 1, 2]), '0 1 -3'),
                      ('a limit below 0, below', store(0, 0, 1, (1, -40, 1), val(-396, 10), val(-404, 10), val(-41, 1), val(40, 1)), say(0, *kept(-40), *kept(-40, 1), *kept(-41), *kept(40))), ('a limit below 0, upto', store(0, 0, 1, (2, -40, 1), val(-396, 10), val(-404, 10), val(-39, 1)), say(0, *kept(-40, 1), *kept(-40), *kept(-39))),
                      ('a grid below 0', grid(0, one(*box(-20, -30, 0, -10)), x0=-20, y0=-10), say(0, *in_(0, 1, 5, 6))), ('a corner below 0', grid(0, at(-17, -13), x0=-20, y0=-10), say(0, *touch(0))), ('an area below 0', [1, 1, *flat(one(*box(-3 * u, -5 * u, 0, 0)))], '0 15'), ('an area across 0', [1, 1, *flat(one(*box(-u, -2 * u, 2 * u, 3 * u)))], '0 15'),
                      ('3 and 4 below 0', mask(5, at(-87, -114), y0=0), '0 10 -10 2 2 1 1 1 1'), ('more than 3 and 4 below 0', mask(5, at(-86, -114), y0=0), '0 10 -10 2 2 0 1 1 1'),
                      ('s -2', grid(0, dot, s=-2), '20'), ('-1 rows', grid(0, dot, down=-1), '20'), ('-1 rows and -1 columns', grid(0, dot, down=-1, across=-1), '20'), ('G -1', group(1, 0, 1, -1), '30'), ('group -1', group(1, 0, 1, 1, [-1, 1, 1, 1]), '31'), ('weight -1', group(1, 0, 1, 1, [1, -1, 1, 1]), '32'), ('times -1', group(1, 0, -1, 1), '34'), ('scale -1', store(0, 0, -1, NO), '40'),
                      ('size -1', tiles(-1, 1, 1, 0, 0, [1]), '60'), ('a map of -1 by -1', tiles(1, -1, -1, 0, 0, [1]), '60')): put(name, q, want)
# {1 The form of a line}
for word, want in (('--1', 1), ('-', 1), ('1-', 1), ('-1-', 1), ('-+1', 1), ('+1', 1), ('1_0', 1), ('0x1', 1), ('1.0', 1), ('1e3', 1), ('1,0', 1), ('- 1', 1), ('\u22121', 1), ('\uff11', 1), ('\u0661', 1), ('1\u00a0', 1), ('01', '0 0 0'), ('0001', '0 0 0'), ('-01', 34), ('-0', 34), ('00', 34)): put(f'times {word}', f'3 1 0 {word} 1 0', str(want))
for name, q in (('question -1', '-1 0'), ('-1 outlines', '1 -1'), ('-1 rings', '1 1 1 -1'), ('-1 corners', '1 1 1 1 -1'), ('-1 watersheds', '2 0 10 0 40 4 5 -1'), ('-1 parts of a mask', '5 10 0 0 0 -1'), ('-1 members', '3 1 0 1 1 -1'), ('-1 values', '4 0 0 1 0 0 1 -1'), ('a mask of -1 values', '6 1 1 1 0 0 0 -1 0'), ('a mask of -1 values for -1 rows', '6 1 -1 1 0 0 0 -1 0'), ('-1 tiles', '6 1 1 1 0 0 0 1 1 -1'),
                ('a tile of -1 by -1', '6 1 1 1 0 0 -9 1 1 1 0 0 1 -1 -1 5'), ('a tile of -1 by 1', '6 1 1 1 0 0 -9 1 1 1 0 0 1 -1 1'), ('a tile of 1 by -1', '6 1 1 1 0 0 -9 1 1 1 0 0 1 1 -1'), ('a member too few', '3 1 0 1 1 2 1 1 1 5'), ('a member too many', '3 1 0 1 1 1 1 1 1 5 1 1 1 5'), ('half a corner', '1 1 1 1 1 5'), ('a corner too many', '1 1 1 1 1 5 5 6 6'), ('a value of a tile too few', '6 2 1 1 0 0 0 1 1 1 0 0 1 2 2 1 2 3'), ('a value of a tile too many', '6 1 1 1 0 0 0 1 1 1 0 0 1 1 1 1 2'), ('no number of tiles', '6 1 1 1 0 0 0 1 1'),
                ('claim -1', '2 -1 10 0 40 4 5 1 0'), ('figure 0', '3 0 0 1 1 0'), ('figure -1', '3 -1 0 1 1 0'), ('turn -1', '3 1 -1 1 1 0'), ('turn 3 of a median', '3 3 3 1 1 0'), ('half -1', '4 -1 0 1 0 0 1 0'), ('kind -1', '4 0 -1 1 0 0 1 0'), ('limit -1', '4 0 0 1 -1 0 1 0'), ('limit 3', '4 0 0 1 3 0 1 0'), ('no limit over 2', '4 0 0 1 0 0 2 0'), ('a limit over -1', '4 0 0 1 1 5 -1 0'), ('given -1', '3 1 0 1 1 1 1 1 -1 5'), ('second given 2', '3 2 0 1 1 1 1 1 1 5 2 5'), ('second missing 5', '3 2 0 1 1 1 1 1 1 5 0 5'),
                ('p over -1', '4 0 0 1 0 0 1 1 1 1 -1'), ('-1 over -1', '4 0 0 1 0 0 1 1 1 -1 -1'), ('missing over 2', '4 0 0 1 0 0 1 1 0 0 2'), ('missing 1 over 1', '4 0 0 1 0 0 1 1 0 1 1'), ('given 2 of a value', '4 0 0 1 0 0 1 1 2 1 1')): put(name, q, '2')
put('a tile without rows', '6 1 1 1 0 0 -9 1 1 1 0 0 1 0 5', '62'); put('a tile without rows and columns', '6 1 1 1 0 0 -9 1 1 1 0 0 1 0 0', '62')

# Long lines, for the limits of lists: checked by the program and the model, and named by what they are.
LONG = [('a corner in too many outlines', f'1 1000001 1 1 1 {T23 + 1} 0' + ' 0' * 10**6, '10'), ('a corner in too many watersheds', f'2 0 2 0 0 1 1 1000001 1 1 1 {T23 + 1} 0' + ' 0' * 10**6, '21'), ('1,000,000 outlines', '1 1000000' + ' 0' * 10**6, '0' + ' 0' * 10**6), ('1,000,001 outlines', '1 1000001' + ' 0' * (10**6 + 1), '11'), ('1,000,000 watersheds', '2 0 2 0 0 1 1 1000000' + ' 0' * 10**6, '0' + ' 0 0' * 10**6), ('1,000,001 watersheds', '2 0 2 0 0 1 1 1000001' + ' 0' * (10**6 + 1), '22'),
        ('1,000,000 groups', '3 1 0 1 1000000 1 1000000 1 1 6', '0' + ' 0 0' * 999_999 + ' 1 6'), ('100,000 columns of a mask', say(*mask(0, one((0, 5), (10**6, 5)))), '0 9 0 1 100000' + ' 1' * 10**5), ('100,000 rows of a mask', say(*mask(0, one((5, 0), (5, 10**6)), y0=10**6)), '0 0 0 100000 1' + ' 1' * 10**5),
        ('100,000 rows of a map', say(*tiles(10_000, 100_000, 1, 0, 0, [1] * 10**5)), '0' + ' -9' * 10**5 + ' 10 ' + ' '.join(f'0 {v}' for v in range(10))), ('100,000 columns of a map', say(*tiles(10_000, 1, 100_000, 0, 0, [1] * 10**5)), '0' + ' -9' * 10**5 + ' 10 ' + ' '.join(f'{h} 0' for h in range(10)))]

def check(run, short=False):
    E = globals()['E'] + ([] if short else LONG)
    with tempfile.TemporaryDirectory(prefix='drought-layers-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, q, _ in E), encoding='utf-8'); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')
    bad = int(len(got) != len(E) + 1)
    if bad: print('lines', len(got), len(E))
    for (name, q, want), g in zip(E, got):
        words = [w for w in re.split('[ \t\r]', q) if w]; by_model = ' '.join(map(str, answer(list(map(int, words))))) if all(re.fullmatch('-?[0-9]+', w) for w in words) else '1'
        if g != want or by_model != want: bad += 1; print(f'{name}: {q[:200]}\n   program {g[:200]}\n   model   {by_model[:200]}\n   wanted  {want[:200]}')
    print(f'examples: {len(E)} lines, {bad} wrong'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1], sys.argv[2:] == ['short']) > 0)
