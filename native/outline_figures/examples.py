"""The examples of the rule and others at the ends of each range, with answers worked out by hand from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all with the program outline_figures in FOLDER. Each stands as [case(name, question, answer)]; M is missing. No answer of [by_hand] is taken
from model.py: outlines there are made of rectangles with sides along the degrees, whose centre is that of their weights, and whose edges and areas are products."""
import decimal, math, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; D = 10 ** 15; asked = []; group = ''
NOTHING, ARGUMENT, SIZE, RANGE, CENTRE = 2, 11, 12, 13, 14
STORED, DRAWN = 0, 1; MIDDLE, SINGLE = 0, 1
def case(name, question, *answer): asked.append((group, name, list(question), list(answer)))
def deg(v): v = F(v) * D; assert v.denominator == 1; return int(v)
def flat(l): return [v for x in l for v in x]
def ring(*c): return [(deg(x), deg(y)) for x, y in c]
def box(w, s, e, n): return ring((w, s), (e, s), (e, n), (w, n))
def rect(*b): return [[box(*b)]]
def put(o): return [len(o), *(x for p in o for x in (len(p), *(y for r in p for y in (len(r), *flat(r)))))]
def at(x, y): return deg(x), deg(y)
def near(v): return math.floor(F(v) + F(1, 2))

# {1 Section 2}
def sides(region, places, axis=SINGLE): return [2, axis, len(region), *flat(map(put, region)), len(places), *(v for p in places for v in ([M] if p is M else p))]
def ans(l, east, north):
    """[l] are the sides; 'M' stands for a blank, and '?' for no answer."""
    return [0, *(v for x in l for v in ((M, 4) if x == 'M' else (M, 5) if x == '?' else (x, 0))), east, north]
def weights(*l):
    """The exact centre of rectangles (sign, west, south, east, north), in units."""
    a = [(s * (F(e) - F(w)) * (F(n) - F(b)), (F(w) + F(e)) / 2, (F(b) + F(n)) / 2) for s, w, b, e, n in l]; t = sum(x for x, *_ in a); return tuple(sum(x[0] * x[i] for x in a) / t * D for i in (1, 2))
def around(c):
    """Places next to the exact centre [c], and the side of each: a unit more or less shows where the centre is. The three on a side are one before, at or behind it when it is a whole number."""
    x, y = c; xs = [(math.ceil(x) - 1, -1), (math.floor(x) + 1, 1)] + [(int(x), 0)] * (x.denominator == 1); ys = [(math.ceil(y) - 1, -1), (math.floor(y) + 1, 1)] + [(int(y), 0)] * (y.denominator == 1)
    name = {(0, 1): 1, (1, 1): 2, (1, 0): 3, (1, -1): 4, (0, -1): 5, (-1, -1): 6, (-1, 0): 7, (-1, 1): 8, (0, 0): 0}; return [(a, b) for a, _ in xs for b, _ in ys], [name[i, j] for _, i in xs for _, j in ys]
def told(name, region, *l):
    """The region is made of the rectangles [l], and the places are those next to its centre, with both settings of `axis`."""
    c = weights(*l); p, s = around(c); end = [near(v / 10 ** 6) for v in c]
    case(name, sides(region, p), *ans(s, *end)); case(f'{name}, centre', sides(region, p, MIDDLE), *ans([v if v % 2 == 0 else 0 for v in s], *end))
TWO = [rect(0, 0, 10, 10), rect(10, 0, 20, 10)]; TEN, FIVE = 10 ** 10, 5 * 10 ** 9

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'; eight = [at(12, 7), at(12, 3), at(8, 3), at(8, 7), at(10, 9), at(12, 5), at(10, 5), M]
    case('2.1', sides(TWO, eight), *ans([2, 4, 6, 8, 1, 3, 0, 'M'], TEN, FIVE)); case('2.1, centre', sides(TWO, eight, MIDDLE), *ans([2, 4, 6, 8, 0, 0, 0, 'M'], TEN, FIVE)); third = 333_333_333
    case('2.2', sides([[[ring((0, 0), (1, 0), (0, 1))]]], [at('0.3333333332', '0.5')]), *ans([8], third, third)); case('2.3', sides([[[ring((0, 0), (1, 1))]]], [at(5, 5), M]), *ans('??', M, M))
    case('2.4', sides([rect(0, 0, 10, 10), rect(5, 0, 11, 10)], [at(6, 7)]), *ans([8], 6_125_000_000, FIVE)); case('2.5', sides([rect(0, 0, 10, 10), rect(20, 0, 30, 20)], [at(15, 15)]), *ans([8], 18_333_333_333, 8_333_333_333))
    case('2.6', sides(TWO, [M] * 9999 + [at(12, 7)]), *ans(['M'] * 9999 + [2], TEN, FIVE)); case('2.7', sides(TWO[:1], [at(8, 7)]), *ans([2], FIVE, FIVE)); case('2.7, the whole', sides(TWO, [at(8, 7)]), *ans([8], TEN, FIVE))
    sq, end = [[SQUARE]], (78_005 * 10 ** 6, 135 * 10 ** 8, KX, KY); A = 11_977_709_245
    case('3.1', compact(sq), 0, 113, 0, 4_377_966, A, *end)
    for v, k in ((12_051_186_634, (113, 0)), (12_051_186_635, (112, 0)), (0, (M, 5)), (M, (M, 4)), (10 ** 14, (1, 0))): case(f'3.2, {v}', compact(sq, v, STORED), 0, *k, 4_377_966, v, *end)
    case('3.3', compact([[box(78, '13.495', '78.005', '13.505')], [box('78.005', '13.495', '78.01', '13.505')]]), 0, 170, 0, 6_590_662, A, *end)
    case('3.4', compact([[SQUARE, box('78.004', '13.498', '78.006', '13.502')]]), 0, 153, 0, 5_696_098, 11_019_492_505, *end)
    case('3.5', compact([[ring((78, '13.495'), ('78.01', '13.495'), ('78.01', '13.505'))]]), 0, 136, 0, 3_736_931, 5_988_915_769, 78_006_666_667, 13_498_333_333, 108_264_226, 110_634_799)
    s = [(F(78) + F(i, 1000), F('13.495') + F(j, 1000)) for i in range(10) for j in (i, i + 1)]; s = s + [(F('78.01'), F('13.505')), (F('78.01'), F('13.495'))]
    case('3.5, ten steps', compact([[ring(*s)]]), 0, 152, 0, 4_377_979, 6_587_801_231, 78_006_500_000, 13_498_500_000, 108_264_151, 110_634_800); case('3.6', compact([[ring((78, 13), (79, 14))]]), CENTRE)
    bad = [[ring((0, 0), (1, 0), (0, '60.001'))]]; good = rect(0, 0, 1, 1)
    case('7.1', sides([bad], [M], 2), ARGUMENT); case('7.2', sides([bad], [M]), RANGE); case('7.3', sides([good], [at(0, '60.001')]), RANGE); case('7.4', compact([[ring((78, 13), (79, 14))]], 10 ** 14 + 1), RANGE)

def regions():
    """Regions of many watersheds, parts and holes. Next to the exact centre stand places that see it move by a unit."""
    global group; group = 'regions'; B = lambda *b: box(*map(F, b))
    told('one square', [rect(0, 0, 10, 10)], (1, 0, 0, 10, 10)); told('a square with a hole', [[[B(0, 0, 10, 10), B(1, 1, 4, 3)]]], (1, 0, 0, 10, 10), (-1, 1, 1, 4, 3))
    told('a hole in the second part', [[[B(0, 0, 10, 10)], [B(20, 0, 30, 10), B(21, 1, 28, 6)]]], (1, 0, 0, 10, 10), (1, 20, 0, 30, 10), (-1, 21, 1, 28, 6))
    told('a hole in the second watershed', [[[B(0, 0, 10, 10)]], [[B(20, 0, 30, 10), B(21, 1, 28, 6)]]], (1, 0, 0, 10, 10), (1, 20, 0, 30, 10), (-1, 21, 1, 28, 6))
    told('three holes in one part', [[[B(0, 0, 10, 10), B(1, 1, 4, 3), B(5, 5, 6, 9), B(7, 1, 9, 2)]]], (1, 0, 0, 10, 10), (-1, 1, 1, 4, 3), (-1, 5, 5, 6, 9), (-1, 7, 1, 9, 2))
    # A part at place k of a list of n, watersheds, parts or holes, that is far larger than the others or far off: when it is left out the centre is another one.
    for n in (3, 17, 41):
        small = lambda i: (F(i), F(i % 7), F(i) + F(1, 2), F(i % 7) + F(1, 4))
        for k in {0, n // 2, n - 1}:
            l = [small(i) for i in range(n)]; l[k] = (F(-50 - k), F(-9), F(-49 - k), F(33)); s = [(1, *b) for b in l]
            told(f'{n} watersheds, number {k + 1} is far off', [[[B(*b)]] for b in l], *s); told(f'{n} parts, number {k + 1} is far off', [[[B(*b)] for b in l]], *s)
            told(f'{n} holes, number {k + 1} is large', [[[B(-60, -10, 50, 40), *(B(*b) for b in l)]]], (1, -60, -10, 50, 40), *((-1, *b) for b in l))
            told(f'{n} parts with a hole each, number {k + 1} is far off', [[[B(*b), B(b[0], b[1], b[0] + F(1, 4), b[1] + F(1, 8))] for b in l]], *s, *((-1, b[0], b[1], b[0] + F(1, 4), b[1] + F(1, 8)) for b in l))
    # As a layer has them: watersheds of several parts, holes in later parts, and empty ones between.
    layer = [[[B(0, 0, 3, 5)], [B(4, 0, 9, 7), B(5, 1, 6, 6), B(7, 2, 8, 3)]], [], [[B(0, 8, 2, 11), B('0.5', '8.5', 1, 10)], [B(3, 8, 4, 13)], [B(6, 9, 13, 12), B(7, 10, 9, 11), B(10, '9.5', 12, 11)]], [[]], [[B(20, -7, 31, -2)], [], [B(-3, -9, 5, -4), B(-2, -8, 1, -5)]]]
    signed = [(-1 if i else 1, *(F(v, D) for v in (*r[0], *r[2]))) for o in layer for p in o for i, r in enumerate(p)]; told('a layer', layer, *signed)
    told('the same layer the other way round', [[p for p in o[::-1]] for o in layer[::-1]], *signed); told('the same layer as one watershed', [[p for o in layer for p in o]], *signed); told('the same layer, a watershed for each part', [[p] for o in layer for p in o], *signed)
    told('rings the other way round', [[[r[::-1] for r in p] for p in o] for o in layer], *signed); told('rings that end with their first corner', [[[r + r[:1] for r in p] for p in o] for o in layer], *signed); told('rings that begin at the third corner', [[[r[2:] + r[:2] for r in p] for p in o] for o in layer], *signed)
    lines = [[ring((50, 50))], [ring((50, 50), (60, 60))], [ring()], [ring((50, 50), (51, 51), (50, 50))]]; told('parts without an area count nothing', [*layer, lines], *signed); told('holes without an area count nothing', [[p + [q[0] for q in lines] for p in o] if o else o for o in layer], *signed)
    told('two that overlap', [rect(0, 0, 10, 10), rect(5, 0, 11, 10)], (1, 0, 0, 10, 10), (1, 5, 0, 11, 10)); told('the same one twice', [rect(0, 0, 10, 10), rect(0, 0, 10, 10), rect(12, 0, 13, 1)], (2, 0, 0, 10, 10), (1, 12, 0, 13, 1))
    told('a hole that is outside', [[[B(0, 0, 10, 10), B(12, 0, 15, 3)]]], (1, 0, 0, 10, 10), (-1, 12, 0, 15, 3))
    square = B(0, 0, 10, 10)
    for i in range(4):
        r = list(square); a, b = r[i], r[(i + 1) % 4]; r[i + 1:i + 1] = [(a[0] + (b[0] - a[0]) * k // 50, a[1] + (b[1] - a[1]) * k // 50) for k in range(1, 50)]; told(f'49 corners more on side {i + 1}', [[[r]]], (1, 0, 0, 10, 10))
        r = list(square); r[i:i] = [r[i]] * 40; told(f'corner {i + 1} 41 times', [[[r]]], (1, 0, 0, 10, 10))
    # Wide and far: from one end of the range to the other. Nothing is refused, however far the centre is.
    told('the whole range', [rect(-180, -60, 180, 60)], (1, -180, -60, 180, 60)); told('the north east end', [rect(179, 59, 180, 60)], (1, 179, 59, 180, 60)); told('the south west end', [rect(-180, -60, -179, -59)], (1, -180, -60, -179, -59))
    a, b = B(0, 0, 10, 10), [(0, 0), (10 * D, 0), (10 * D, 10 * D - 1), (0, 10 * D - 1)]  # a ring and a hole that is a line of units smaller: 10^16 units of area at the north side remain
    far_ = [[[a, b], [B(50, 0, 51, 1)]]]; told('a hole that is nearly the whole', far_, (1, 0, 0, 10, 10), (-1, 0, 0, 10, F(10 * D - 1, D)), (1, 50, 0, 51, 1))
    c = [[[B(0, 0, 1, 1), B(100, 50, 101, F(51) - F(1, 10 ** 6))]]]
    x, y = weights((1, 0, 0, 1, 1), (-1, 100, 50, 101, F(51) - F(1, 10 ** 6))); assert x < -180 * D and y < -60 * D
    case('a centre where no position is', sides(c, [at(-180, -60), at(180, 60), at(0, 0), M]), *ans([2, 2, 2, 'M'], near(x / 10 ** 6), near(y / 10 ** 6)))
    # No centre: as much is taken away as there is, or more, or nothing is there.
    for name, r in (('one empty watershed', [[]]), ('41 empty watersheds', [[]] * 41), ('a part without a ring', [[[]]]), ('an empty ring', [[[[]]]]), ('one corner', [[[ring((3, 3))]]]), ('a hole as large as the part', [[[B(0, 0, 2, 2), B(5, 5, 7, 7)]]]),
                    ('a hole that is larger', [[[B(0, 0, 2, 2), B(5, 5, 8, 8)]]]), ('two halves that turn against each other', [[[ring((0, 0), (1, 1), (1, 0), (0, 1))]]]), ('a hole of another watershed', [rect(0, 0, 1, 1), [[[], B(0, 0, 1, 1)]]])):
        case(f'no centre: {name}', sides(r, [at(5, 5), M, at(-1, -1)]), *ans('???', M, M)); case(f'no centre and no place: {name}', sides(r, []), 0, M, M)
    told('a hole that leaves a unit', [[[B(0, 0, 1, 1), [(0, 0), (D, 0), (D, D - 1), (0, D - 1)]]]], (1, 0, 0, 1, 1), (-1, 0, 0, 1, F(D - 1, D))); told('a square of one unit', [[[[(7, 9), (8, 9), (8, 10), (7, 10)]]]], (1, F(7, D), F(9, D), F(8, D), F(10, D)))
    told('a square of two units', [[[[(-7, -9), (-5, -9), (-5, -7), (-7, -7)]]]], (1, F(-7, D), F(-9, D), F(-5, D), F(-7, D)))
    # A triangle of half a square unit, the smallest area that there is: either way round, and as a hole of two units.
    tiny = [(0, 0), (1, 0), (0, 1)]; c = lambda x: sides([x], [(0, 0), (1, 1), (0, 1), (1, 0)])
    for name, r in (('either way', tiny), ('the other way', tiny[::-1])): case(f'half a unit, {name}', c([[r]]), *ans([6, 2, 8, 4], 0, 0)); case(f'half a unit as a hole, {name}', c([[[(-1, 0), (1, 0), (0, 1)], r]]), *ans([4, 2, 2, 4], 0, 0))
    # The centre is given to the nearest 10^-9 degree, a half up, and the sides are those of the exact one.
    for x in (499_999, 500_000, 500_001, -499_999, -500_000, -500_001): told(f'the centre at {x} units', [[[[(x - 4, x - 4), (x + 4, x - 4), (x + 4, x + 4), (x - 4, x + 4)]]]], (1, F(x - 4, D), F(x - 4, D), F(x + 4, D), F(x + 4, D)))

def places():
    """Lists of many places. Each has its own side, whatever stands in front of it or behind."""
    global group; group = 'places'; of = {2: at(12, 7), 4: at(12, 3), 6: at(8, 3), 8: at(8, 7), 1: at(10, 9), 3: at(12, 5), 0: at(10, 5), 5: at(10, 1), 7: at(9, 5), 'M': M}; keys = list(of)
    for name, l in (('all ten', keys), ('the other way round', keys[::-1]), ('none', []), ('one', [3]), ('sixty', [keys[i * i * 7 % 10] for i in range(60)]), ('a hundred of one side', [2] * 100), ('sixty and another one', [6] * 60 + [1]), ('one and sixty others', [5] + [8] * 60),
                    ('M between', ['M', 1, 'M', 'M', 7, 'M']), ('5,000', [keys[i * 3 % 10] for i in range(5000)])):
        case(name, sides(TWO, [of[k] for k in l]), *ans(l, TEN, FIVE)); case(f'{name}, centre', sides(TWO, [of[k] for k in l], MIDDLE), *ans([k if k == 'M' or k % 2 == 0 else 0 for k in l], TEN, FIVE))
    for p, s in (((180, 60), 2), ((180, -60), 4), ((-180, -60), 6), ((-180, 60), 8), ((180, 5), 3), ((-180, 5), 7), ((10, 60), 1), ((10, -60), 5)): case(f'at the end, {p}', sides(TWO, [at(*p)]), *ans([s], TEN, FIVE)); case(f'at the end, {p}, centre', sides(TWO, [at(*p)], MIDDLE), *ans([s * (s % 2 == 0)], TEN, FIVE))
    for dx, dy, s in ((1, 0, 3), (-1, 0, 7), (0, 1, 1), (0, -1, 5), (1, 1, 2), (1, -1, 4), (-1, -1, 6), (-1, 1, 8)):
        for k in (1, 10 ** 3, 10 ** 6, 10 ** 10): case(f'{k} units off, {s}', sides(TWO, [(10 * D + dx * k, 5 * D + dy * k)]), *ans([s], TEN, FIVE))

# {1 Section 3}
KX, KY = 108_263_475, 110_634_813; EX, EY = 111_319_491, 110_574_276  # the scales at 13.5 degrees, and at the equator
def compact(o, stored=M, area=DRAWN): return [3, area, *put(o), stored]
EXACT = {}  # the length in thousandths of a mm behind an answer of [level]
SQUARE = box(78, '13.495', '78.01', '13.505')
def long_(dx, dy, kx=KX, ky=KY):
    """The length in thousandths of a mm of an edge that goes [dx] and [dy] degrees: with one of the two 0 the nearest whole number to a product, and else the root by trial of squares."""
    x, y = abs(F(dx) * kx * 1000), abs(F(dy) * ky * 1000)
    if not x or not y: return near(x + y)
    q = 4 * (x * x + y * y); d = math.isqrt(math.floor(q)); return next(k for k in range(max(0, d // 2 - 1), d // 2 + 3) if (k == 0 or (2 * k - 1) ** 2 <= q) and q < (2 * k + 1) ** 2)
def round_(p, a):
    """The length over that of the circle with the same area, in hundredths, a half up: 10 P / (2 root (pi A)) for P in mm and A in cm2, with 80 digits."""
    with decimal.localcontext() as c: c.prec = 80; r = (decimal.Decimal('3.1415926535897932384626433832795028841971693993751058209749445923078164062862090') * a).sqrt(); return int((decimal.Decimal(p) / 100 / (2 * r) + decimal.Decimal('0.5')).to_integral_value(decimal.ROUND_FLOOR))
SOUTH, NORTH = 1_197_795_383, 1_197_746_466  # the cells of the strips from 13.49 and from 13.5 on, a thousandth of a degree wide
def ground(south, north): """The area of so many square degrees in each of the two strips."""; return 10 ** 5 * (F(south) * SOUTH + F(north) * NORTH)
def full(p, a, east='78.005', north='13.5', k=None, kx=KX, ky=KY): return [0, *((k,) if type(k) is int else (round_(p, a),)), 0, near(F(p, 1000)), a, near(F(east) * 10 ** 9), near(F(north) * 10 ** 9), kx, ky]
def level(*l):
    """The answer for rectangles (sign, west, south, east, north) that do not meet, within 13.49 and 13.51, whose middle is at the latitude 13.5."""
    p = sum(2 * long_(F(e) - F(w), 0) + 2 * long_(0, F(n) - F(s)) for _, w, s, e, n in l); half = F('13.5'); s_, n_ = (sum(z * (F(e) - F(w)) * max(0, h) for z, w, s, e, n in l for h in [f(F(s), F(n))]) for f in (lambda s, n: min(n, half) - s, lambda s, n: n - max(s, half)))
    c = weights(*l); assert c[1] == half * D; say = full(p, near(ground(s_, n_)), c[0] / D); EXACT[tuple(say)] = p; return say

def lengths():
    """Outlines with many parts, holes and corners. The length in mm and the area show each part that is left out."""
    global group; group = 'lengths'; T = lambda a, b=F('0.0002'), y=F('0.0001'): (1, F(78) + F(a), F('13.5') - y, F(78) + F(a) + b, F('13.5') + y); B = lambda t: box(*t[1:])
    for n in (2, 3, 17, 41):
        for k in {0, n // 2, n - 1}:
            l = [T(F(i, 1000)) for i in range(n)]; l[k] = T(F(k, 1000), F('0.0007'), F('0.0033')); case(f'{n} parts, number {k + 1} is large', compact([[B(t)] for t in l]), *level(*l)); big = (1, F(78) - F('0.001'), F('13.496'), F('78.05'), F('13.504'))
            case(f'{n} holes, number {k + 1} is large', compact([[B(big), *map(B, l)]]), *level(big, *((-1, *t[1:]) for t in l)))
            h = [(-1, t[1] + F('0.00005'), t[2] + F('0.00005'), t[3] - F('0.00005'), t[4] - F('0.00005')) for t in l]; case(f'{n} parts with a hole each, number {k + 1} is large', compact([[B(t), B(u)] for t, u in zip(l, h)]), *level(*l, *h))
            case(f'{n} parts, a hole in number {k + 1} alone', compact([[B(t), B(h[i])] if i == k else [B(t)] for i, t in enumerate(l)]), *level(*l, h[k]))
    real = [[T(0, F('0.004'), F('0.004')), (-1, F('78.001'), F('13.499'), F('78.002'), F('13.501'))], [T('0.005')], [T('0.006', F('0.003'), F('0.0045')), (-1, F('78.0065'), F('13.4985'), F('78.007'), F('13.5015')), (-1, F('78.008'), F('13.4995'), F('78.0085'), F('13.5005'))], [T('0.01', F('0.001'), F('0.002'))]]
    say = level(*(t for p in real for t in p)); o = [[B(t) for t in p] for p in real]; case('four parts, holes in the first and the third', compact(o), *say); case('the same, in another order', compact([p[:1] + p[:0:-1] for p in o[::-1]]), *say)
    case('the same, rings the other way round', compact([[r[::-1] for r in p] for p in o]), *say); case('the same, rings that end with their first corner', compact([[r + r[:1] for r in p] for p in o]), *say); case('the same, rings that begin at the third corner', compact([[r[2:] + r[:2] for r in p] for p in o]), *say)
    case('the same and a part and a ring without a corner', compact([*o, [], [[]]]), *say); case('the same and an edge there and back', compact([*o, [ring((78, '13.5'), ('78.003', '13.5'))]]), *more(say, 2 * long_('0.003', 0))); case('the same and one corner', compact([*o, [ring((78, '13.5'))]]), *say)
    case('the same and an edge as a hole of the third part', compact([p + [ring((78, '13.5'), ('78.003', '13.5'))] if i == 2 else p for i, p in enumerate(o)]), *more(say, 2 * long_('0.003', 0)))
    case('the same and an edge that goes on 40 times', compact([*o, [ring((78, '13.5'), ('78.003', '13.5')) * 40]]), *more(say, 80 * long_('0.003', 0)))
    # A slanting line between two corners is longer than one side of it, and shorter than both. There and back along it.
    for dx, dy in (('0.003', '0.004'), ('0.001', '-0.0005'), ('-0.0000001', '0.002'), ('0.000000001', '0.000000001')): case(f'an edge of {dx} and {dy}', compact([*o, [[at('78.005', '13.5'), at(F('78.005') + F(dx), F('13.5') + F(dy))]]]), *more(say, 2 * long_(dx, dy)))
    # The length of each edge is rounded, a half up, before they are added up: k units to the east are k * 108,263,475 / 10^12 thousandths of a mm.
    for units, one in ((4618, 0), (4619, 1), (13855, 1), (13856, 2), (1, 0)): case(f'1,000 edges of {units} units', compact([[SQUARE], [[(deg('78.005') + units * (i % 2), deg('13.5')) for i in range(1000)]]]), *more(level((1, 78, '13.495', '78.01', '13.505')), 1000 * one))
    # Over 100 corners on the sides: each side of 0.01 degree in 50 pieces.
    r = [(a[0] + (b[0] - a[0]) * i // 50, a[1] + (b[1] - a[1]) * i // 50) for a, b in zip(SQUARE, SQUARE[1:] + SQUARE[:1]) for i in range(50)]; case('200 corners', compact([[r]]), *full(100 * long_('0.0002', 0) + 100 * long_(0, '0.0002'), 11_977_709_245))
    # P in mm is the nearest, a half up: 1,000 more thousandths are 1 mm.
    say = level((1, 78, '13.495', '78.01', '13.505')); p = 2 * long_('0.01', 0) + 2 * long_(0, '0.01'); assert p == 4_377_965_760
    for add in (2, 370, 738, 740, 742): case(f'{p + add} thousandths', compact([[SQUARE], [[(deg('78.005'), deg('13.5')), (deg('78.005') + near(F(add // 2 * 10 ** 12, KX)), deg('13.5'))]]]), *more(say, add))
def more(say, p):
    """The answer [say] for a square or the outline of [lengths], whose exact length is found again from the edges of the case, with [p] thousandths of a mm more."""
    p += EXACT[tuple(say)]; return [0, round_(p, say[4]), 0, near(F(p, 1000)), *say[4:]]
def compactness():
    """The largest whole number that fits, from none to very large ones, stored areas of each size, and areas without a number."""
    global group; group = 'compactness'; end = (78_005 * 10 ** 6, 135 * 10 ** 8, KX, KY); p = 4_377_965_760; pi = F(314159265358979323846264338327950288419716939937510582097494, 10 ** 59); say = lambda k, v, r=0: (0, k, r, 4_377_966, v, *end)
    for k in (1, 2, 3, 10, 99, 100, 101, 1000, 12_350, 1_235_000):
        a = math.floor(F(100 * p * p) / ((2 * k - 1) ** 2 * pi * 10 ** 6))
        for v in (a, a + 1):
            if v <= 10 ** 14: case(f'stored {v}', compact([[SQUARE]], v, STORED), *say(round_(p, v), v))
    case('stored 1', compact([[SQUARE]], 1, STORED), *say(12_350_013, 1))
    small = [[box(78, '13.49995', '78.0001', '13.50005')]]; p1 = 2 * long_('0.0001', 0) + 2 * long_(0, '0.0001'); case('no number fits', compact(small, 10 ** 14, STORED), 0, 0, 0, near(F(p1, 1000)), 10 ** 14, 78_000_050_000, 135 * 10 ** 8, KX, KY)
    b = math.floor(F(100 * p1 * p1) / (pi * 10 ** 6))
    for v, k in ((b, 1), (b + 1, 0)): case(f'the last area that has a number, {v}', compact(small, v, STORED), 0, k, 0, near(F(p1, 1000)), v, 78_000_050_000, 135 * 10 ** 8, KX, KY)
    for v in (0, 1, 17, 10 ** 14, M): case(f'drawn, with {v} stored', compact([[SQUARE]], v), *say(113, 11_977_709_245))
    for n, a in ((100, 1), (64, 0), (65, 1)):  # a square of [n] units of 10^-9 degree each way has n^2 * 10^-18 * 10^5 * 1,197,770,924.5 cm2: from 65 on it is above a half
        w = n * 10 ** 6; r = [[[(78 * D, deg('13.5') - w // 2), (78 * D + w, deg('13.5') - w // 2), (78 * D + w, deg('13.5') + w // 2), (78 * D, deg('13.5') + w // 2)]]]; exact = ground(F(n * n, 2 * 10 ** 18), F(n * n, 2 * 10 ** 18)); assert near(exact) == a
        p2 = 2 * long_(F(w, D), 0) + 2 * long_(0, F(w, D)); case(f'a square of {n} * 10^-9 degree', compact(r), 0, *((round_(p2, a), 0) if a else (M, 5)), near(F(p2, 1000)), a, near((78 * D + F(w, 2)) / 10 ** 6), 135 * 10 ** 8, KX, KY)
    # Two degrees wide and high, at the equator: the area is above 10^14, which only a stored one may not be.
    strip = cells(); half = 2 * sum(strip); a = 2 * half * 1000; assert a > 49 * 10 ** 13; p3 = 4 * long_(1, 0, EX, EY) + 4 * long_(0, 1, EX, EY); wide = [[ring((77, -1), (78, -1), (79, -1), (79, 0), (79, 1), (78, 1), (77, 1), (77, 0))]]; tail = (78 * 10 ** 9, 0, EX, EY)
    case('two degrees each way', compact(wide), *full(p3, a, 78, 0, kx=EX, ky=EY)); case('two degrees each way, 41 times', compact(wide * 41), *(0, round_(41 * p3, a), 0, near(F(41 * p3, 1000)), a, *tail)); case('two degrees each way, the largest stored area', compact(wide, 10 ** 14, STORED), 0, round_(p3, 10 ** 14), 0, near(F(p3, 1000)), 10 ** 14, *tail)
    rest = [[ring((77, -1), (79, -1), (79, 1), (77, 1)), ring((77, -1), (F('78.999'), -1), (F('78.999'), 1), (77, 1))]]; p4 = 2 * long_(2, 0, EX, EY) + 4 * long_(0, 2, EX, EY) + 2 * long_('1.999', 0, EX, EY)
    case('two degrees, and all but a thousandth of it is a hole', compact(rest), *full(p4, 2 * sum(strip), F('78.9995'), 0, kx=EX, ky=EY))
def cells():
    """The areas in whole cm2 of the hundred cells north of the equator, a hundredth of a degree high and a thousandth wide: by the sum of (k + 1) / (2 k + 1) * e^(2 k) * s^(2 k + 1), in whole numbers of 10^-60."""
    one = 10 ** 60; pi = 3141592653589793238462643383279502884197169399375105820974944; e2 = F(2 * 298_257_223_563 * 10 ** 9 - 10 ** 18, 298_257_223_563 ** 2); z = [0]
    for j in range(1, 101):
        x = pi * j // 18000; t = s = x; k = 1
        while t: t = -t * x // one * x // one // ((k + 1) * (k + 2)) if abs(t) > 10 else 0; k += 2; s += t
        z.append(sum(F(k + 1, 2 * k + 1) * e2 ** k * F(s, one) ** (2 * k + 1) for k in range(6)))
    return [near(F(10 ** 4 * pi, 180_000 * one) * 6378137 ** 2 * (1 - e2) * (b - a)) for a, b in zip(z, z[1:])]

def crossings():
    """Edges that cross: the area is that of the points that are in, worked out by hand in thousandths of a degree from 78 and [y0]. A point is in when it is in some part, and in a part when it is in an odd number of its rings."""
    global group; group = 'edges that cross'
    def one(name, o, y0, south, north, x, y, *more_):
        o = [[[(deg(F(78) + F(a, 1000)), deg(F(y0) + F(b, 1000))) for a, b in r] for r in p] for p in o]; p = sum(long_(F(b[0] - a[0], D), F(b[1] - a[1], D)) for q in o for r in q for a, b in zip(r, r[1:] + r[:1]))
        case(name, compact(o), *full(p, near(ground(F(south) / 10 ** 6, F(north) / 10 ** 6)), F(78) + F(x) / 1000, F(y0) + F(y) / 1000))
    up, down, slim = [(0, 0), (8, 0), (4, 8)], [(0, 8), (8, 8), (4, 0)], [(2, 8), (6, 8), (4, 0)]
    one('two triangles that cross', [[up], [down]], '13.496', 24, 24, 4, 4); one('the same, 41 times each', [[up], [down]] * 41, '13.496', 24, 24, 4, 4); one('two triangles beside each other', [[up], [[(a + 8, b) for a, b in down]]], '13.496', 32, 32, 8, 4)
    one('a hole that crosses its part', [[up, slim]], '13.5', 0, F(80, 3), 4, 0); one('a ring that crosses itself', [[[(0, 0), (8, 8), (8, 0), (0, 4)]]], '13.496', F(56, 3), 8, 8, 4)
    one('two edges that begin at different heights', [[[(0, 0), (8, 8), (0, 8)]], [[(0, 2), (8, 2), (0, 6)]], [[(20, 0), (24, 0), (24, 4), (20, 4)]]], '13.496', 30, 24, F(15, 2), 4)
    # The two slanted sides meet at 69/13, which is no height of a corner or of a strip.
    one('two edges that cross between two latitudes of strips', [[[(0, 1), (8, 9), (0, 9)]], [[(0, 3), (8, 3), (0, 8)]], [[(20, F(-11, 4)), (24, F(-11, 4)), (24, F(11, 4)), (20, F(11, 4))]]], '13.496', F('31.2'), F(4, 5) * (16 - F(35, 13) ** 2) + (64 - F(56, 13) ** 2) / 2, (F(52 * 8, 3) + 22 * 22) / 74, 4)
    # Many strips, from -0.025 to 0.025 degrees: half of the third is in on either side.
    k = cells(); w = F('0.001'); a = near(2 * 10 ** 5 * w * (F(k[0] + k[1], 100) + F(k[2], 200))); case('six strips of latitude', compact(rect('77.9995', '-0.025', '78.0005', '0.025')), *full(2 * long_(w, 0, EX, EY) + 2 * long_(0, '0.05', EX, EY), a, 78, 0, kx=EX, ky=EY))

def scales():
    """When an outline has scales: a centre that is a position, and at most 2 degrees each way, over all its corners."""
    global group; group = 'scales'; end = (78 * 10 ** 9, 0, EX, EY); wide = lambda x, y: [[[(77 * D, -D), (77 * D + 2 * D + x, -D), (77 * D + 2 * D + x, D + y), (77 * D, D + y)]]]; thin = [[box('77.9995', '-0.005', '78.0005', '0.005')]]; p = 2 * long_('0.001', 0, EX, EY) + 2 * long_(0, '0.01', EX, EY); A = near(F(10 ** 5) * cells()[0] * F('0.001') * F('0.01'))
    case('a square at the equator', compact(thin), *full(p, A, 78, 0, kx=EX, ky=EY)); case('a unit wider than 2 degrees', compact(wide(1, 0)), CENTRE); case('a unit higher than 2 degrees', compact(wide(0, 1)), CENTRE)
    for name, c, ok in (('1 degree west', (77 * D, 0), 1), ('a unit more than 2 degrees off', (deg('78.0005') - 2 * D - 1, 0), 0), ('2 degrees off', (deg('78.0005') - 2 * D, 0), 1), ('2 degrees north', (78 * D, 2 * D - deg('0.005')), 1), ('a unit farther north', (78 * D, 2 * D - deg('0.005') + 1), 0)):
        for what, o in (('a part', [*thin, [[c]]]), ('a hole', [[thin[0][0], [c]]]), ('the last of 41 parts', [*thin, *[[[(78 * D, 0)]]] * 39, [[c]]]), ('a hole of the last of 41 parts', [*thin, *[[[(78 * D, 0)]]] * 39, [[], [c]]])): case(f'one corner as {what}, {name}', compact(o), *(full(p, A, 78, 0, kx=EX, ky=EY) if ok else [CENTRE]))
    for name, o in (('no part', []), ('no ring', [[]]), ('an empty ring', [[[]]]), ('one corner', [[ring((78, 0))]]), ('a hole as large', [[box(0, 0, 1, 1)] * 2]), ('a hole that is larger', [[box(0, 0, 1, 1), box(0, 0, 1, '1.5')]]), ('two halves', [[ring((0, 0), (1, 1), (1, 0), (0, 1))]])): case(f'no centre: {name}', compact(o), CENTRE); case(f'no centre: {name}, M stored', compact(o, M, STORED), CENTRE)
    # The hole is as large as the part but for a millionth, so the centre is far away: no position.
    case('a centre where no position is', compact([[box(0, 0, 1, 1), box('1', 0, '1.999999', 1)]]), CENTRE); case('a centre north of 60 degrees', compact([[box(0, 59, 1, 60), box(0, 58, 1, '58.9')]]), CENTRE); case('a centre east of 180 degrees', compact([[box(179, 0, 180, 1), box(178, 0, '178.9', 1)]]), CENTRE)
    case('a centre in the south', compact([[box(10, '-13.505', '10.01', '-13.495')]]), *full(p5 := 2 * long_('0.01', 0) + 2 * long_(0, '0.01'), 11_977_709_245, '10.005', '-13.5', k=113)); assert p5 == 4_377_965_760

def refusals():
    """The ends of each range, two faults in one question, and lines that are no question."""
    global group; group = 'refusals'; ok = rect(0, 0, 10, 10); fine = ans([2], FIVE, FIVE); p = at(8, 7); thing = lambda **k: sides(k.get('r', [ok]), k.get('p', [p]), k.get('axis', 1))
    for v in (-1, 2, 3, 10 ** 30): case(f'axis {v}', thing(axis=v), ARGUMENT); case(f'area {v}', compact([[SQUARE]], 5, v), ARGUMENT)
    case('a region of no watershed', sides([], [p]), SIZE); case('a region of no watershed and no place', sides([], []), SIZE)
    for x, y in ((180, 0), (-180, 0), (0, 60), (0, -60)):
        c = deg(x), deg(y); d = c[0] + (x > 0) - (x < 0), c[1] + (y > 0) - (y < 0)
        for name, q in (('a corner', lambda c: thing(r=[ok, [[[c]]]])), ('a corner of a hole', lambda c: thing(r=[[[ok[0][0], [c]]]])), ('the last corner of the last of 41', lambda c: thing(r=[ok] + [[[ring((0, 0))]]] * 39 + [[[[(0, 0)] * 40 + [c]]]]))): case(f'{name} at the end, {x} {y}', q(c), *fine); case(f'{name} beyond, {x} {y}', q(d), RANGE)
        case(f'a place beyond, {x} {y}', thing(p=[d]), RANGE); case(f'the last of 60 places beyond, {x} {y}', thing(p=[p] * 59 + [d]), RANGE); case(f'a place beyond, and no centre, {x} {y}', thing(r=[[]], p=[M, d]), RANGE)
        case(f'section 3, a corner beyond, {x} {y}', compact([[SQUARE], [[d]]]), RANGE); case(f'section 3, a corner of the last of 41 holes beyond, {x} {y}', compact([[SQUARE] + [[]] * 40 + [[d]]], M, STORED), RANGE)
    for v, a in ((-1, RANGE), (10 ** 14 + 1, RANGE), (10 ** 17, RANGE)): case(f'stored {v}', compact([[SQUARE]], v, STORED), a); case(f'stored {v} and drawn', compact([[SQUARE]], v), a)
    # Two at a time: the one that comes first in the rule is given.
    beyond = [[[(0, 61 * D)]]]; A = [dict(axis=2), dict(axis=-1)]; S = [dict(r=[])]; R = [dict(r=[ok, beyond]), dict(p=[p, (181 * D, 0)])]
    for i, l in enumerate((A, S, R)):
        for m in (A, S, R)[i:]:
            for u in l:
                for z in m:
                    if u is z or not set(u) & set(z): case(f'{u} and {z}', thing(**z | u), (ARGUMENT, SIZE, RANGE)[i])
    A = [dict(area=2)]; R = [dict(stored=-1), dict(stored=10 ** 14 + 1), dict(o=beyond), dict(o=[[SQUARE]] + beyond)]; C = [dict(o=[]), dict(o=[[box(0, 0, 3, 1)]])]
    for i, l in enumerate((A, R, C)):
        for m in (A, R, C)[i:]:
            for u in l:
                for z in m:
                    if u is z or not set(u) & set(z): case(f'section 3, {u} and {z}', compact(**dict(o=[[SQUARE]]) | z | u), (ARGUMENT, RANGE, CENTRE)[i])
    case('a corner beyond, and no centre', compact(beyond), RANGE)
    q = sides([ok, [[box(0, 0, 1, 1)], []]], [p, M]); s = compact([[SQUARE, []], []], 5, STORED)
    for name, x in (('nothing', []), ('M', [M]), ('2 alone', [2]), ('3 alone', [3]), ('as section 1', [1, *q[1:]]), ('as section 4', [4, *s[1:]]), ('M in front', [M, *q[1:]]), ('section 2 as 3', [3, *q[1:]]), ('section 3 as 2', [2, *s[1:]]), ('one more', q + [0]), ('one more M', q + [M]), ('one more in section 3', s + [0]), ('one more M in section 3', s + [M])): case(name, x, NOTHING)
    for name, x in (('section 2', q), ('section 3', s)):
        for i in range(1, len(x)): case(f'{name}, {i} words', x[:i], NOTHING)
        for i in range(len(x) - 1): case(f'{name}, M at {i}', x[:i] + [M] + x[i + 1:], NOTHING)
    for name, x, l in (('section 2', q, (2, 3, 4, 5, 14, 15, 16, 25, 26)), ('section 3', s, (2, 3, 4, 13, 14))):
        for i in l:
            for v in (x[i] - 1, x[i] + 1, -1, 2 ** 64 + x[i]): case(f'{name}, {v} as the count at {i}', x[:i] + [v] + x[i + 1:], NOTHING)
    for name, x in (('watersheds', [2, 1, -1, 0]), ('places', [2, 1, 1, 0, -1]), ('parts', [3, 1, -1, 5]), ('rings', [3, 1, 1, -1, 5]), ('corners', [3, 1, 1, 1, -1, 5])): case(f'-1 {name}', x, NOTHING)

def by_chance(count, seed):
    """Corners on a coarse grid that parts, holes and places share, and a few questions with a fault."""
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    for i in range(count):
        s = pick((D // 1000, D // 100, D // 4, 1, 7)); x0, y0 = pick((78, -5, 0, 179)) * D, pick((27 * D // 2, -28 * D, 0, 59 * D)); corner = lambda: (x0 + r.randint(-3, 3) * s, y0 + r.randint(-3, 3) * s)
        def a_ring():
            if r.random() < .5: (a, b), (c, d) = corner(), corner(); return [(a, b), (c, b), (c, d), (a, d)][::pick((1, -1))]
            return [corner() for _ in range(pick((0, 1, 2, 3, 4, 5, 9)))]
        shape = lambda: [[a_ring() for _ in range(pick((0, 1, 1, 1, 2, 3)))] for _ in range(pick((0, 1, 1, 2, 3, 6)))]
        if i % 2:
            region = [shape() for _ in range(pick((1, 1, 2, 3, 7)))]; c = model.middle([p for o in region for p in o]); near_ = [(round(c[0]) + r.randint(-1, 1), round(c[1]) + r.randint(-1, 1)) for _ in range(3)] if c and abs(c[0]) < 170 * D and abs(c[1]) < 58 * D else []
            q = sides(region, [pick((M, corner(), corner(), *near_)) for _ in range(pick((0, 1, 3, 9)))], pick((0, 1)))
        else: q = compact(shape() + shape(), pick((M, 0, 1, r.randint(1, 10 ** 14), r.randint(1, 10 ** 7), 10 ** 14)), pick((0, 1)))
        case(str(i), q, *model.outline_figures(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 3, 10 ** 18)); case(f'{i} with a change', q, *model.outline_figures(q))

def rare():
    """Many of one thing with the drawn area, and places and centres at the ends of the range. A limit, or a condition that joins two of them, shows in one of these. Areas are sums of rectangles, and lengths sums of their sides."""
    global group; group = 'rare'; f = F; T = lambda i, h=0: (1, 78 + f(i, 1000), f('13.499') - h, 78 + f(2 * i + 1, 2000), f('13.501') + h); B = lambda t: box(*t[1:])
    case('61 watersheds and 61 places', sides([rect(0, 0, 10, 10)] * 61, [at(8, 7)] * 61), *ans([2] * 61, FIVE, FIVE)); case('three watersheds and a place at 60 degrees north', sides([rect(0, 0, 10, 10)] * 3, [at(5, 60), at(4, 60)]), *ans([1, 8], FIVE, FIVE))
    for n in (61, 200):
        l = [T(i, f(i % 3, 1000)) for i in range(n)]; h = [(-1, t[1] + f(1, 10000), t[2] + f(1, 1000), t[3] - f(1, 10000), t[4] - f(1, 1000)) for t in l]; big = (1, 78 - f(1, 1000), f('13.495'), 78 + f(n, 1000), f('13.505'))
        case(f'{n} parts apart', compact([[B(t)] for t in l]), *level(*l)); case(f'{n} parts apart with a hole each', compact([[B(t), B(u)] for t, u in zip(l, h)]), *level(*l, *h)); case(f'{n} holes', compact([[B(big), *map(B, l)]]), *level(big, *((-1, *t[1:]) for t in l)))
    # Each side of the square in 1,250 pieces of 0.000008 degree, and in 50 with a hole, as a later part.
    pieces = lambda k: [(a[0] + (b[0] - a[0]) * i // k, a[1] + (b[1] - a[1]) * i // k) for a, b in zip(SQUARE, SQUARE[1:] + SQUARE[:1]) for i in range(k)]; p = 2500 * long_('0.000008', 0) + 2500 * long_(0, '0.000008')
    for v in (M, 5): case(f'5,000 corners, with {v} stored', compact([[pieces(1250)]], v), *full(p, 11_977_709_245))
    a, b, c = (1, '78.02', '13.499', '78.021', '13.501'), (1, 78, '13.495', '78.01', '13.505'), (-1, '78.004', '13.498', '78.006', '13.502'); p = 100 * long_('0.0002', 0) + 100 * long_(0, '0.0002') + 2 * long_('0.001', 0) + 2 * long_(0, '0.002') + 2 * long_('0.002', 0) + 2 * long_(0, '0.004')
    half = f('0.00005') + f('0.000001') - f('0.000004'); case('a hole in a later part of 200 corners', compact([[B(a)], [pieces(50), B(c)]]), *full(p, near(ground(half, half)), weights(a, b, c)[0] / D))
    # The farthest east: the centre of a strip of 10^-9 degree is half of that west of 180 degrees, and a half goes up.
    x = 180 * D - 10 ** 6; strip = [[[(x, deg('13.495')), (180 * D, deg('13.495')), (180 * D, deg('13.505')), (x, deg('13.505'))]]]; case('a centre that is shown at 180 degrees east', compact(strip), *full(2 * long_(f(1, 10 ** 9), 0) + 2 * long_(0, '0.01'), 1198, 180))
    p = 2 * long_('0.01', 0) + 2 * long_(0, '0.01'); case('a side at 180 degrees east', compact([[box('179.99', '13.495', 180, '13.505')]]), *full(p, 11_977_709_245, '179.995')); case('a ring from 179 degrees east on', compact([[box(179, '13.495', '179.01', '13.505')]]), *full(p, 11_977_709_245, '179.005'))
    r = [[[(78 * D, deg('13.5') - 10), (78 * D + 20, deg('13.5') - 10), (78 * D + 20, deg('13.5') + 10), (78 * D, deg('13.5') + 10)]]]; case('a drawn area of 0 beside a stored one', compact(r, 77), 0, M, 5, 0, 0, 78 * 10 ** 9, 135 * 10 ** 8, KX, KY)
    east = (1, 179, 0, 180, 1), (-1, 178, 0, '178.9', 1); u = weights(*east)[0] / 10 ** 6; case('a centre east of 180 degrees', sides([[[box(*east[0][1:]), box(*east[1][1:])]]], [at(180, 1)]), *ans([8], near(u), 5 * 10 ** 8))

def shapes_again():
    """The first corner is given again behind the last one, in rings of nine and more corners; places far from each other, one behind the other. All answers are those of the same shape without it."""
    global group; group = 'again'; f = F; line = lambda a, b, k: [(a[0] + (b[0] - a[0]) * i // k, a[1] + (b[1] - a[1]) * i // k) for i in range(k)]; p = 2 * long_('0.01', 0) + 2 * long_(0, '0.01')
    for k in (2, 5, 50):
        r = [c for a, b in zip(SQUARE, SQUARE[1:] + SQUARE[:1]) for c in line(a, b, k)]; q = 2 * k * long_(f(1, 100 * k), 0) + 2 * k * long_(0, f(1, 100 * k))
        for name, l in (('', r + r[:1]), (', the other way round', (r + r[:1])[::-1])):
            case(f'{4 * k} corners and the first again{name}', compact([[l]]), *full(q, 11_977_709_245)); case(f'the same as a later part{name}', compact([[ring()], [l]]), *full(q, 11_977_709_245))
            case(f'{4 * k} corners and the first again{name}, sides', sides([[[l]]], [(78_006 * D // 1000, 135 * D // 10 + 1), (78_004 * D // 1000, 135 * D // 10)]), *ans([2, 7], 78_005 * 10 ** 6, 135 * 10 ** 8))
    far = [at(-179, 20), at(179, 20), at(179, -20), M, at(-179, -20), at(0, 59), at(f(-1, 2), f(119, 2)), at(0, -59)]
    case('places that are far from each other', sides([[[box(-1, -1, 1, 1)]]], far), *ans([8, 2, 4, 'M', 6, 1, 8, 5], 0, 0))

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def answers(folder, questions, work):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'outline_figures'), file, out], check=True, stdout=subprocess.DEVNULL, timeout=600); return out.read_text().split('\n')[:-1]
def by_hand(): asked.clear(); words(); regions(); places(); lengths(); compactness(); crossings(); scales(); refusals(); rare(); shapes_again(); return asked
def all_cases(count=4000, seed=1): by_hand(); by_chance(count, seed); return asked
def main(folder, count=4000, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}
    with tempfile.TemporaryDirectory() as t: got = answers(folder, [q for _, _, q, _ in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1; ours = model.outline_figures(q)
        if text(want) != a or text(want) != text(ours):
            wrong += 1
            if wrong < 25: print(g, name, '\n  ', text(q)[:300], '\n   wanted', text(want)[:400], '\n   got   ', a[:400], '\n   model ', text(ours)[:400])
    print('; '.join(f'{g} {n}' for g, n in tally.items())); print(f'{len(l)} questions, {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
