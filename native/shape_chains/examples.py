"""The examples of the rule and others at the ends of each range, with answers worked out by hand from the words, and questions made by chance with the answers of
model.py. examples.py model asks model.py alone, and examples.py FOLDER [COUNT SEED] runs them all with the program shape_chains in FOLDER. Each stands as [case(name, question, answer)]; M is missing.
No answer of [words], [large] and [homes] is taken from model.py: each step of the rule has one there in which it shows when the step is left out."""
import pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; D = 10 ** 15; T17 = 10 ** 17; asked = []; group = ''
NOTHING, ARGUMENT, SIZE, RANGE = 2, 11, 12, 13; COLUMN, EACH, DRAWN = 0, 1, 2; LARGEST, FIRST = 0, 1; CHOSEN, ALL = 0, 1
def case(name, question, *answer): asked.append((group, name, list(question), list(answer)))
def deg(v): v = F(v) * D; assert v.denominator == 1; return int(v)
def flat(l): return [v for x in l for v in x]
def ring(*c): return [(deg(x), deg(y)) for x, y in c]
def box(w, s, e, n): return ring((w, s), (e, s), (e, n), (w, n))
def rect(*b): return [[box(*b)]]
def put(o): return [M] if o is M else [len(o), *(x for p in o for x in (len(p), *(y for r in p for y in (len(r), *flat(r)))))]
def at(*l): return [M if p is M else (deg(p[0]), deg(p[1])) for p in l]
def ask(lands, stored=M, source=COLUMN, least=40_000_000_000):
    stored = [M] * len(lands) if stored is M else stored; return [2, source, least, len(lands), *flat(map(put, lands)), len(stored), *stored]
def told(l, homes, wells=(), pick=LARGEST, among=CHOSEN): return [3, pick, among, len(l), *(x for n, o in l for x in (n, *put(o))), len(homes), *flat([M] if p is M else p for p in homes), len(wells), *flat([M] if p is M else p for p in wells)]
def spot(x, y): return [int(F(v) * 10 ** 9) for v in (x, y)]
K0, K1300, K1349, K1350 = 1_230_907_202, 1_200_148_557, 1_197_795_383, 1_197_746_466  # cm2 of a thousandth of a degree in four strips: the table of overlaps/rule.md
def cells(k, south='13.5', north='13.51', west=78): return rect(west, south, F(west) + F(k, 1000), north)
def wide(u): return [[[(78 * D, deg('13.5')), (78 * D + u, deg('13.5')), (78 * D + u, deg('13.51')), (78 * D, deg('13.51'))]]]
L, G, T = (wide(u) for u in (33_396_049_277_093, 33_396_049_277_094, 66_792_098_554_186)); HA = 10 ** 8
EIGHT = [[ring((78, '13.5'), ('78.02', '13.51'), ('78.02', '13.5'), (78, '13.51'))]]
ONE, TWO, THREE = (1, rect(0, 0, 10, 10)), (2, rect(10, 0, 20, 10)), (3, rect(20, 0, 30, 10)); ROW = [ONE, TWO, THREE]

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'; full = 40_000_000_000
    case('2.1', ask([L, G, T], source=DRAWN), 0, 2, 2, 3, 4, full, 0, full, 0, 2 * full); a = 401 * HA; b = 400 * HA
    case('2.2 column', ask([L, T, T], [a, b, M]), 0, 1, 1, 0, a, 4, b, 3, M); case('2.2 each', ask([L, T, T], [a, b, M], EACH), 0, 2, 1, 3, 0, a, 4, b, 0, 2 * full)
    case('2.2 drawn', ask([L, T, T], [a, b, M], DRAWN), 0, 2, 2, 3, 4, full, 0, 2 * full, 0, 2 * full)
    case('2.3', ask([M, [], T], [900 * HA, 900 * HA, M]), 0, 1, 3, 1, M, 2, M, 0, 2 * full); case('2.4', ask([T, T]), 0, 2, 1, 2, 0, 2 * full, 0, 2 * full); case('2.5', ask([]), 0, 0)
    case('2.6', ask([EIGHT]), 0, 0, 4, 11_977_464_660); case('2.7', ask([T + T], least=0), 0, 1, 1, 0, 2 * full)
    l = at((5, 5), (25, 5), M, (50, 50)); w = at((15, 5), (5, 5), (25, 1), M); left = (0, 1, 1, 1, 3, 3, 0, 2, 0, 2, 1, *spot(5, 5), 3, *spot(25, 5), *spot(15, 5))
    case('3.1', told(ROW, l, w), *left, 2, 0, 1, 1, 1, 3, 3, 0); case('3.1 all', told(ROW, l, w, among=ALL), *left, 1, 2, 1, 1, 1, 3, 3, 0)
    l = [*at((10, 5)), (10 * D - 1000, 5 * D), *at((30, 5))]
    case('3.2 largest', told(ROW, l), 0, 1, 2, 1, 1, 2, 0, 2, 1, *spot(5, 5), 2, *spot(15, 5), *spot(10, 5)); case('3.2 first', told(ROW, l, pick=FIRST), 0, 1, 1, 1, 1, 1, 3, 2, 1, *spot(5, 5), 3, *spot(25, 5), *spot(15, 5))
    for pick in (LARGEST, FIRST): case(f'3.3 {pick}', told([ONE, (4, rect(0, 0, 5, 10))], at((2, 5)), pick=pick), 0, 1, 1, 1, 1, *spot(5, 5), *spot(5, 5))
    case('3.4', told([ONE, (4, rect(5, 0, 11, 10))], at((1, 5), ('10.5', 5))), 0, 1, 1, 1, 4, 2, 1, *spot(5, 5), 4, *spot(8, 5), *spot('6.125', 5))
    case('3.5', told(ROW, at(M, (50, 50)), at((5, 5))), 0, 3, 0, 2, 0, 0, M, M, 2, 0)
    case('3.6', told([(7, [[ring((40, 0), (42, 0))]]), ONE], at((41, 0), (5, 5)), at((41, 0)), FIRST), 0, 1, 7, 1, 1, 2, 1, *spot(5, 5), 7, M, M, *spot(5, 5), 1, 7)
    case('3.7', told([ONE, (1, rect(20, 0, 30, 20))], at((5, 5))), 0, 1, 1, 1, 1, 18_333_333_333, 8_333_333_333, 18_333_333_333, 8_333_333_333)
    high = rect(78, '59.5', '78.1', '60.001'); case('7.1', ask([high], least=-1), ARGUMENT); case('7.2', ask([high]), RANGE); case('7.3', ask([T], []), SIZE); case('7.4', told([(0, [])], []), RANGE)

def large():
    """Section 2, each step by itself. The strips have the areas of the table, so that each area is a small multiple."""
    global group; group = 'large enough'
    def drawn(name, o, a, least=0): case(name, ask([o], source=DRAWN, least=least), 0, 1, 1, 0, a)
    def small(name, o, *said, **more): case(name, ask([o], **{'source': DRAWN, 'least': 0} | more), 0, 0, *said)
    # The area: strips, halves, holes, rings and parts.
    drawn('one cell', cells(1), K1350); drawn('two strips', cells(1, '13.49'), K1349 + K1350); drawn('in the middle of two strips', cells(2, '13.495', '13.505'), K1349 + K1350)
    drawn('at the equator', cells(1, 0, '0.01'), K0); drawn('below the equator', cells(1, '-0.01', 0), K0); drawn('over the equator', cells(2, '-0.005', '0.005'), 2 * K0); drawn('west of 0', cells(1, west=-78), K1350)
    drawn('a half goes up', cells(1, 13, '13.005'), 600_074_279); drawn('less than a half goes down', cells(F(1, 4), 13, '13.01'), 300_037_139); drawn('a triangle', [[ring((78, 13), ('78.002', 13), (78, '13.01'))]], K1300)
    a = box(78, '13.5', '78.003', '13.51'); b = box('78.001', '13.5', '78.002', '13.51'); c = box(78, '13.5', '78.002', '13.51')
    drawn('a half and a whole height', cells(1) + cells(1, '13.5', '13.505', 79), 1_796_619_699); drawn('a whole height and an upper half', cells(1) + cells(1, '13.505', '13.51', 79), 1_796_619_699)
    # Widths 4 and 0 at the bottom and the top, twice. The sides cross at 3/8 of the height, so 9/16 is in both.
    drawn('two triangles that cross', [[ring((78, '13.5'), ('78.004', '13.5'), (78, '13.51'))], [ring(('78.001', '13.5'), ('78.005', '13.5'), ('78.005', '13.51'))]], 4_117_253_477)
    drawn('a hole', [[a, b]], 2 * K1350); drawn('the other way round', [[a[::-1]]], 3 * K1350); drawn('hole and ring one way round', [[a, b[::-1]]], 2 * K1350); drawn('the first corner again at the end', [[a + a[:1]]], 3 * K1350)
    drawn('two parts', cells(1) + cells(2, west=79), 3 * K1350); drawn('parts that overlap', [[a], [b]], 3 * K1350); drawn('a part in the hole of another', [[a, b], [b]], 3 * K1350); drawn('a hole over another part', [[a, b], [c]], 3 * K1350)
    drawn('an island in a hole', [[a, c, b]], 2 * K1350); drawn('a hole that sticks out', [[b, a]], 2 * K1350); drawn('a hole twice', [[a, b, b]], 3 * K1350)
    for name, o in (('no part', []), ('a part without a ring', [[]]), ('a ring without a corner', [[[]]]), ('one corner', [[a[:1]]]), ('two corners', [[a[:2]]]), ('a line', [[ring((78, 13), (79, 14), (80, 15))]]), ('a ring as its own hole', [[a, a]]), ('a ring that goes round twice', [[a * 2]])): small(name, o, 2, M)
    small('no outline', M, 1, M)
    # Two sides cross that begin at two heights. In a cell of 8 by 8 the corners are (0, 0), (8, 8), (8, 2), (0, 6), and they cross at (4, 4): two triangles of 12 out of 64.
    drawn('sides cross that begin at two heights', [[[(78 * D + p * D // 8000, deg('13.5') + q * D // 800) for p, q in ((0, 0), (8, 8), (8, 2), (0, 6))]]], 449_154_925)
    # 100 units wide over the whole strip: 1,197.746466 * 100 / 10^6 = 0.12 cm2. That is above 0 and is shown as 0.
    drawn('an area that is shown as 0', wide(100), 0); case('it makes the column known', ask([wide(100), cells(1)], [9, M], least=8), 0, 1, 1, 0, 9, 3, M)
    case('only the 1,001st has a stored one', ask([cells(1)] * 1001, [M] * 1000 + [9], least=8), 0, 1, 1001, *[3, M] * 1000, 0, 9)
    # Many parts, holes and corners: forty cells beside each other, a part of 100 cells with forty holes, and one cell with forty more corners on its south side.
    unit_ = D // 1000; cell_ = lambda i: [(78 * D + x, deg(y)) for x, y in ((i * unit_, '13.5'), ((i + 1) * unit_, '13.5'), ((i + 1) * unit_, '13.51'), (i * unit_, '13.51'))]; whole_ = [(78 * D, deg('13.5')), (78 * D + 100 * unit_, deg('13.5')), (78 * D + 100 * unit_, deg('13.51')), (78 * D, deg('13.51'))]
    drawn('forty parts', [[cell_(i)] for i in range(40)], 40 * K1350); drawn('forty holes', [[whole_, *[cell_(2 * i) for i in range(40)]]], 60 * K1350); a_ = cell_(0); drawn('forty corners more', [[[a_[0], *[(78 * D + i * unit_ // 41, a_[0][1]) for i in range(1, 41)], *a_[1:]]]], K1350)
    case('one of forty has an area', ask([M] * 39 + [cells(1)], [9] * 39 + [M], least=8), 0, 1, 40, *[1, M] * 39, 0, K1350)
    # Which area: the stored one, the drawn one, or none.
    x, y = cells(1), cells(5); k, m = K1350, 5 * K1350
    case('drawn takes no stored one', ask([x, y], [9 * k, 1], DRAWN, 2 * k), 0, 1, 2, 4, k, 0, m); case('each takes a stored one that is smaller', ask([y], [7], EACH, 7), 0, 0, 4, 7); case('each without a stored one', ask([y], source=EACH, least=7), 0, 1, 1, 0, m)
    case('column with one stored', ask([x, y, y], [M, 9, M], least=8), 0, 1, 2, 3, M, 0, 9, 3, M); case('the stored one is the last', ask([y, y], [M, 9], least=8), 0, 1, 2, 3, M, 0, 9); case('the stored one is the first', ask([y, y], [9, M], least=8), 0, 1, 1, 0, 9, 3, M)
    case('a stored one without an outline', ask([M, y], [9, M], least=8), 0, 1, 2, 1, M, 0, m); case('a stored one without an area', ask([[[a[:2]]], y], [9, M], least=8), 0, 1, 2, 2, M, 0, m)
    case('two reasons at one time', ask([M, [], x], [9, 9, 9], least=99), 0, 0, 1, M, 2, M, 4, 9); case('a stored 0 counts as known', ask([y, y], [0, M], least=0), 0, 0, 4, 0, 3, M); case('a stored 0 for each', ask([y, y], [0, M], EACH, 0), 0, 1, 2, 4, 0, 0, m)
    # The limit: above, and not at.
    for s, least, r in ((8, 7, 0), (7, 7, 4), (6, 7, 4)): case(f'stored {s}, least {least}', ask([x], [s], least=least), 0, *((1, 1) if r == 0 else (0,)), r, s)
    half = cells(1, 13, '13.005'); drawn('a half above the limit', half, 600_074_279, 600_074_278); small('a half below the limit, shown as the limit', half, 4, 600_074_279, least=600_074_279)
    drawn('one below the area', x, k, k - 1); small('at the area', x, 4, k, least=k); small('one above the area', x, 4, k, least=k + 1)
    case('the numbers in the order of the list', ask([y, x, y, M, y], source=DRAWN, least=2 * k), 0, 3, 1, 3, 5, 0, m, 4, k, 0, m, 1, M, 0, m)
    # The ends of the ranges.
    for v, *r in ((-1, ARGUMENT), (T17, 0, 0, 4, 3), (T17 + 1, ARGUMENT)): case(f'least {v}', ask([x], [3], least=v), *r)
    case('least 0', ask([x], [1], least=0), 0, 1, 1, 0, 1)
    for v in (-1, 3): case(f'source {v}', ask([x], [3], v), ARGUMENT)
    for v, *r in ((-1, RANGE), (0, 0, 0, 4, 0), (T17, 0, 1, 1, 0, T17), (T17 + 1, RANGE)): case(f'stored {v}', ask([x], [v], least=0), *r)
    case('a stored one out of range where drawn is taken', ask([x], [-1], DRAWN), RANGE); case('a stored one out of range without an outline', ask([M], [-1]), RANGE); case('the last stored one out of range', ask([M, M], [1, T17 + 1]), RANGE)
    for name, p in (('west', (-180, 0)), ('east', (180, 0)), ('south', (0, -60)), ('north', (0, 60))):
        x_, y_ = deg(p[0]), deg(p[1]); s = [(v > 0) - (v < 0) for v in p]
        case(f'a corner at the end, {name}', ask([[[[(x_, y_)]]]]), 0, 0, 2, M); case(f'a corner beyond, {name}', ask([[[[(x_ + s[0], y_ + s[1])]]]]), RANGE)
    case('the last corner of the last ring', ask([M, [[], [[(0, 0)], [(0, 0), (0, 60 * D + 1)]]]]), RANGE)
    case('stored ones too many', ask([x], [1, 1]), SIZE); case('stored ones for no watershed', ask([], [1]), SIZE); case('one stored too few', ask([x, x], [1]), SIZE)

def homes():
    """Section 3, each step by itself."""
    global group; group = 'homes and wells'; s5 = spot(5, 5)
    def both(name, *a, **k):  # [k] has the answers of largest and first
        for pick in (LARGEST, FIRST): case(f'{name}, pick {pick}', told(*a, pick=pick), *k['largest' if pick == LARGEST else 'first'])
    one = lambda n, *c: (0, 1, n, 1, n, *c, *c)
    # Which watershed: sides, corners, overlaps, the lower number and the order of the list.
    both('the west side', [ONE], at((0, 5)), largest=one(1, *s5), first=one(1, *s5)); both('the south side', [ONE], at((5, 0)), largest=one(1, *s5), first=one(1, *s5)); none = (0, 2, 0, 0, M, M)
    both('the east side', [ONE], at((10, 5)), largest=none, first=one(1, *s5)); both('the north side', [ONE], at((5, 10)), largest=none, first=one(1, *s5)); both('the corner to the north-east', [ONE], at((10, 10)), largest=none, first=one(1, *s5))
    both('one unit east of the side', [ONE], [(10 * D + 1, 5 * D)], largest=none, first=none)
    # A slanted side, from (14, 20) to (10, 28): at the height 22 it is at 13.
    tri = [(1, [[ring((10, 20), (14, 20), (10, 28))]])]; c = (11_333_333_333, 22_666_666_667); yes = one(1, *c); no = none
    both('beside a slanted side', tri, at(('12.9', 22)), largest=yes, first=yes); both('on it', tri, at((13, 22)), largest=no, first=yes); both('one unit beside it', tri, [(13 * D - 1, 22 * D)], largest=yes, first=yes)
    both('beyond it', tri, at(('13.1', 22)), largest=no, first=no); both('one unit beyond it', tri, [(13 * D + 1, 22 * D)], largest=no, first=no); both('on the line of it, further north', tri, at((9, 30)), largest=no, first=no); both('on the line of it, further south', tri, at((15, 18)), largest=no, first=no)
    both('on the line of the south side', [ONE], at((12, 0)), largest=no, first=no); both('on the line of the east side', [ONE], at((10, 12)), largest=no, first=no); both('on the line of the west side', [ONE], at((0, -1)), largest=no, first=no); both('west of the south side', [ONE], at((-1, 0)), largest=no, first=no)
    # Beside each end of each side, on its line, and in the middle of each side. The longitudes are below or above the latitudes, and the ring goes both ways.
    for w, s in ((40, 0), (0, 40), (-40, 0), (0, -40), (-40, 20), (20, -40)):
        mid_ = spot(w + 5, s + 5); beside = at(*[(w + i, s + j) for i in (-5, 15) for j in (0, 10)], *[(w + i, s + j) for i in (0, 10) for j in (-5, 15)]); on_ = at((w + 5, s), (w, s + 5), (w + 5, s + 10), (w + 10, s + 5))
        for way in (1, -1): case(f'the lines of the sides, {w} {s} {way}', told([(1, [[box(w, s, w + 10, s + 10)[::way]]])], beside + on_, pick=FIRST), 0, *[2, 0] * 8, *[1, 1] * 4, 1, 1, *mid_, *mid_)
    # A ring that goes round twice has no point, and with three times round it has them all. The centre counts the area each time.
    b = box(0, 0, 10, 10); both('twice round', [(1, [[b * 2]])], at((5, 5)), largest=no, first=no); both('three times round', [(1, [[b * 3]])], at((5, 5)), largest=one(1, *s5), first=one(1, *s5))
    five, three = (5, rect(0, 0, 10, 10)), (3, rect(5, 0, 15, 10)); both('in two', [five, three], at((7, 5)), largest=one(3, *spot(10, 5)), first=one(5, *s5)); both('in two, the list turned', [three, five], at((7, 5)), largest=one(3, *spot(10, 5)), first=one(3, *spot(10, 5)))
    both('no watershed', [], at((5, 5)), largest=none, first=none); both('no settlement', [ONE], [], largest=(0, 0, M, M), first=(0, 0, M, M)); both('nothing', [], [], [], largest=(0, 0, M, M), first=(0, 0, M, M))
    hole = [[box(0, 0, 10, 10), box(0, 0, 5, 10)]]; c = spot('7.5', 5); both('in a hole', [(1, hole)], at((2, 5)), largest=none, first=none); both('beside a hole', [(1, hole)], at((7, 5)), largest=one(1, *c), first=one(1, *c))
    # A region is all lines of one number, and its place is that of its first line, also among the chosen.
    far = rect(50, 0, 60, 10); l = [(9, far), TWO, (9, rect(0, 0, 10, 10))]; c9, c2, cv = spot(30, 5), spot(15, 5), spot(25, 5)
    case('the place of the first line', told(l, at((10, 5)), pick=FIRST), 0, 1, 9, 1, 9, *c9, *c9); case('the same among the chosen', told(l, at((55, 5), (15, 5)), at((10, 5)), FIRST), 0, 1, 9, 1, 2, 2, 2, *c2, 9, *c9, *cv, 1, 9)
    case('the second line of a region', told(l, at((5, 5)), at((55, 5))), 0, 1, 9, 1, 9, *c9, *c9, 1, 9)
    # The chosen: each once, by number, from settlements alone.
    case('three in one', told(ROW, at((1, 1), (2, 2), (3, 3))), 0, 1, 1, 1, 1, 1, 1, 1, 1, *s5, *s5); case('by growing number', told([THREE, ONE], at((25, 5), (5, 5))), 0, 1, 3, 1, 1, 2, 1, *s5, 3, *spot(25, 5), *spot(15, 5))
    case('the 1,001st settlement chooses too', told([ONE, TWO], at(*[(5, 5)] * 1000, (15, 5))), 0, *[1, 1] * 1000, 1, 2, 2, 1, *s5, 2, *spot(15, 5), *spot(10, 5))
    case('the last of forty settlements is the only one in', told(ROW, [M, *at((50, 50))] * 19 + [M] + at((15, 5)), at((15, 5), (5, 5))), 0, *[3, 0, 2, 0] * 19, 3, 0, 1, 2, 1, 2, *spot(15, 5), *spot(15, 5), 1, 2, 2, 0)
    case('the 1,001st well', told(ROW, at((5, 5)), at(*[(5, 5)] * 1000, (15, 5)), among=ALL), 0, 1, 1, 1, 1, *s5, *s5, *[1, 1] * 1000, 1, 2)
    # Forty squares beside each other, from 0 to 40 degrees: forty lines of one number, forty parts of one line, and forty watersheds of which the last one is chosen.
    sq = [rect(i, 0, i + 1, 1) for i in range(40)]; mid_ = spot(20, '0.5')
    case('forty lines of one number', told([(7, o) for o in sq], at(('39.5', '0.5')), at(('20.5', '0.5'))), 0, 1, 7, 1, 7, *mid_, *mid_, 1, 7); case('forty parts', told([(7, [o[0] for o in sq])], at(('39.5', '0.5')), at(('20.5', '0.5'))), 0, 1, 7, 1, 7, *mid_, *mid_, 1, 7)
    case('the last of forty watersheds', told([(i + 1, o) for i, o in enumerate(sq)], at(('39.5', '0.5')), at(('39.5', '0.5'), ('20.5', '0.5'))), 0, 1, 40, 1, 40, *spot('39.5', '0.5'), *spot('39.5', '0.5'), 1, 40, 2, 0)
    case('all of forty watersheds', told([(i + 1, o) for i, o in enumerate(sq)], at(*[(F(2 * i + 1, 2), '0.5') for i in range(40)])), 0, *flat([(1, i) for i in range(1, 41)]), 40, *flat([(i, *spot(F(2 * i - 1, 2), '0.5')) for i in range(1, 41)]), *mid_)
    case('forty holes', told([(1, [[box(0, 0, 80, 1), *[box(2 * i, 0, 2 * i + 1, 1) for i in range(40)]]])], at(('79.5', '0.5'), ('78.5', '0.5'))), 0, 1, 1, 2, 0, 1, 1, *spot('40.5', '0.5'), *spot('40.5', '0.5'))
    case('a well chooses none', told(ROW, at((5, 5)), at((15, 5))), 0, 1, 1, 1, 1, *s5, *s5, 2, 0); case('a well elsewhere, all', told(ROW, at((5, 5)), at((15, 5)), among=ALL), 0, 1, 1, 1, 1, *s5, *s5, 1, 2)
    case('a well in none', told(ROW, at((5, 5)), at((50, 5)), among=ALL), 0, 1, 1, 1, 1, *s5, *s5, 2, 0); case('no settlement and a well, all', told(ROW, [], at((5, 5)), among=ALL), 0, 0, M, M, 1, 1)
    # A well on the side of a watershed that is chosen and of one that is not: the first of all, or of the chosen.
    for pick, among, w in ((LARGEST, CHOSEN, (2, 0)), (LARGEST, ALL, (1, 2)), (FIRST, CHOSEN, (1, 1)), (FIRST, ALL, (1, 1))): case(f'a well on a side {pick} {among}', told(ROW, at((5, 5)), at((10, 5)), pick, among), 0, 1, 1, 1, 1, *s5, *s5, *w)
    for among, w in ((CHOSEN, 2), (ALL, 1)): case(f'the first of all is not chosen {among}', told(ROW, at((15, 5)), at((10, 5)), FIRST, among), 0, 1, 2, 1, 2, *c2, *c2, 1, w)
    for among, w in ((CHOSEN, 5), (ALL, 3)): case(f'the lower of all is not chosen {among}', told([five, three], at((2, 5)), at((7, 5)), among=among), 0, 1, 5, 1, 5, *s5, *s5, 1, w)
    # Centres: holes, the way round, rings that cancel, overlaps, and the rounding.
    def mid(name, o, p, *c): case(name, told([(1, o)], at(p)), 0, 1, 1, 1, 1, *c, *c)
    a, b = box(0, 0, 10, 10), box(0, 0, 5, 10); r = spot('7.5', 5)
    mid('a hole', [[a, b]], (7, 5), *r); mid('ring and hole two ways round', [[a, b[::-1]]], (7, 5), *r); mid('all the other way round', [[a[::-1], b[::-1]]], (7, 5), *r); mid('two holes', [[a, box(0, 0, 6, 10), box(0, 0, 2, 10)]], (8, 5), *spot(15, 5))
    mid('parts that overlap count twice', [[a], [box(4, 0, 10, 10)]], (7, 5), 5_750_000_000, 5 * 10 ** 9); mid('two parts, two ways round', [[a], [box(20, 0, 30, 10)[::-1]]], (7, 5), *spot(15, 5)); mid('a triangle', [[ring((0, 0), (3, 0), (0, 6))]], (1, 1), *spot(1, 2))
    mid('south and west of 0', rect(-10, -20, 0, 0), (-5, -5), *spot(-5, -10)); eight = ring((0, 0), (10, 10), (10, 0), (0, 10)); mid('a figure of eight', [[eight]], (9, 5), M, M); mid('beside a part', [[eight], [box(20, 0, 30, 10)]], (9, 5), *spot(25, 5))
    small, big = box(0, 0, 2, 10), box(0, 0, 10, 10); mid('a hole larger than its ring', [[small, big]], (5, 5), M, M); mid('a hole as large as its ring', [[small, box(20, 0, 22, 10)]], (1, 5), M, M)
    case('it counts for the village', told([(1, [[small, big]]), (2, rect(20, 0, 40, 10))], at((5, 5), (30, 5))), 0, 1, 1, 1, 2, 2, 1, M, M, 2, *spot(30, 5), *spot(46, 5))
    mid('a centre that is no position', [[box(100, 0, 101, 1), box(0, 0, '0.99', 1)]], ('100.5', '0.5'), 10_000_995_000_000, 500_000_000)
    def tiny(name, x, y, *c): case(name, told([(1, [[[(0, 0), (x, 0), (x, y), (0, y)]]])], [(min(x, 0), min(y, 0))]), 0, 1, 1, 1, 1, *c, *c)
    e = 10 ** 6; tiny('halves go up', e, 3 * e, 1, 2); tiny('halves below 0 go up', -e, -3 * e, 0, -1); tiny('less than a half', e - 2, 3 * e - 2, 0, 1); tiny('more than a half below 0', -e - 2, -3 * e - 2, -1, -2)
    for way in (1, -1): case(f'the smallest triangle {way}', told([(1, [[[(0, 0), (1, 0), (0, 1)][::way]]])], [(0, 0)]), 0, 1, 1, 1, 1, 0, 0, 0, 0)
    # The ends of the ranges.
    for v in (-1, 2): case(f'pick {v}', told([ONE], [], pick=v), ARGUMENT); case(f'among {v}', told([ONE], [], among=v), ARGUMENT)
    for n in (1, 10 ** 9): case(f'the number {n}', told([(n, rect(0, 0, 10, 10))], at((5, 5))), 0, 1, n, 1, n, *s5, *s5)
    for n in (0, 10 ** 9 + 1, -1): case(f'the number {n}', told([ONE, (n, [])], at((5, 5))), RANGE)
    for x, y in ((-180, 0), (180, 0), (0, -60), (0, 60)):
        p = (deg(x), deg(y)); q = (p[0] + (x > 0) - (x < 0), p[1] + (y > 0) - (y < 0))
        case(f'a place at the end, {x} {y}', told([], [p], [p]), 0, 2, 0, 0, M, M, 2, 0); case(f'a settlement beyond, {x} {y}', told([], [M, q]), RANGE); case(f'a well beyond, {x} {y}', told([], [], [M, q]), RANGE)
        case(f'a corner of a watershed at the end, {x} {y}', told([(1, [[[p]]])], []), 0, 0, M, M); case(f'a corner of a watershed beyond, {x} {y}', told([ONE, (2, [[[(0, 0)], [(0, 0), q]]])], []), RANGE)

def rare():
    """Two rare things at one time, and many of one thing: a condition that the rule does not have shows in one of these. Each answer is worked out from the words."""
    global group; group = 'rare'; s5 = spot(5, 5); x, y = cells(1), cells(5); sq = lambda i: rect(i, 0, i + 1, 1)
    def drawn(name, o, a): case(name, ask([o], source=DRAWN, least=0), 0, 1, 1, 0, a)
    # Section 2. This one answer is not by hand: the sum of the areas of 3,000 strips comes from a program, written by the second reviewer apart from model.py. A drawn area can be
    # above the range of a stored one.
    drawn('60 by 30 degrees', rect(0, 0, 60, 30), 211_813_783_305_840_000); case('each believes any stored one', ask([x], [T17], EACH), 0, 1, 1, 0, T17)
    case('two small stored ones and one missing', ask([y, y, y], [9, 9, M], least=8), 0, 2, 1, 2, 0, 9, 0, 9, 3, M)
    r = lambda w, e: cells(e - w, west=F(78) + F(w, 1000))[0][0]; drawn('five rings', [[r(0, 100), r(10, 20), r(12, 20), r(14, 20), r(16, 20)]], 96 * K1350); drawn('three equal parts', x * 3, K1350)
    a = r(0, 1); more = lambda n: [[[a[0], *[(78 * D + i * 10 ** 9, a[0][1]) for i in range(1, n + 1)], *a[1:]]]]; drawn('a thousand corners more', more(1000), K1350)
    # A cell of 8 by 8: (0, 0), (8, 8), (0, 8), (8, 0) is an hourglass, half of it, where the sides that cross have one along a latitude between them.
    cell = lambda w, s, l: [[[(deg(w) + p * D // 8000, deg(s) + q * D // 800) for p, q in l]]]; drawn('an hourglass', cell(78, '13.5', ((0, 0), (8, 8), (0, 8), (8, 0))), 598_873_233)
    drawn('sides cross where the longitude is below the latitude', cell(10, '28.6', ((0, 0), (8, 8), (8, 2), (0, 6))), 406_495_618); drawn('longitude and latitude alike', cells(1, west='13.5'), K1350); drawn('strips far below the equator', cells(1, '-13.51', '-13.49'), K1349 + K1350)
    drawn('a corner whose longitude is the latitude of the next', cell('13.5', '13.5', ((0, 0), (8, 0), (8, 8), (0, 8))), K1350)
    for way in (1, -1): drawn(f'a triangle at one longitude and latitude {way}', [[[(0, 0), (D // 100, D // 100), (0, D // 100)][::way]]], 5 * K0)
    # One unit high: half of 60 degrees by one unit, 60,000 K1350 / 10^13 / 2 = 3.59. Two units high, one in each strip: 81,400 (K1349 + K1350) / 10^13 = 19.4997, and 19.5001 if both were in the first.
    drawn('a triangle one unit high', [[ring((0, '13.5'), (60, '13.5'), (0, F(135, 10) + F(1, D)))]], 4)
    drawn('one unit on each side of a strip', rect(0, F(135, 10) - F(1, D), F(814, 10), F(135, 10) + F(1, D)), 19)
    # Section 3.
    def both(name, *a, **k):
        for pick in (LARGEST, FIRST): case(f'{name}, pick {pick}', told(*a, pick=pick), *k['largest' if pick == LARGEST else 'first'])
    none = (0, 2, 0, 0, M, M); one = lambda n, *c: (0, 1, n, 1, n, *c, *c)
    case('an equal part counts twice', told([ONE, ONE, TWO], at((5, 5), (15, 5))), 0, 1, 1, 1, 2, 2, 1, *s5, 2, *spot(15, 5), 8_333_333_333, 5 * 10 ** 9)
    # 1,000 less 100, 80, 60 and 40 is 720, and 50,000 less 1,500, 1,280, 1,020 and 720 is 45,480.
    five = [(1, [[box(0, 0, 100, 10), *[box(w, 0, 20, 10) for w in (10, 12, 14, 16)]]])]; c = (63_166_666_667, 5 * 10 ** 9); both('in five rings', five, at((17, 5)), largest=one(1, *c), first=one(1, *c)); both('in four rings', five, at((15, 5)), largest=none, first=none)
    three = [(5, rect(0, 0, 10, 10)), (4, rect(4, 0, 10, 10)), (3, rect(5, 0, 15, 10))]; both('in three', three, at((7, 5)), largest=one(3, *spot(10, 5)), first=one(5, *s5))
    both('on the west side of a hole', [(1, [[box(0, 0, 10, 10), box(4, 4, 6, 6)]])], at((4, 5)), largest=none, first=one(1, *s5)); both('a ring of one corner', [(7, [[ring((40, 0))]])], at((40, 0)), largest=none, first=one(7, M, M))
    both('no settlement and a well', ROW, [], at((5, 5)), largest=(0, 0, M, M, 2, 0), first=(0, 0, M, M, 2, 0)); both('none chosen, a well without a position', ROW, [M], [M], largest=(0, 3, 0, 0, M, M, 3, 0), first=(0, 3, 0, 0, M, M, 3, 0))
    both('no watershed and no position', [], [M], [M], largest=(0, 3, 0, 0, M, M, 3, 0), first=(0, 3, 0, 0, M, M, 3, 0))
    west, east = [(1, rect(-180, -60, -170, -50))], [(1, rect(170, 50, 180, 60))]; w, e = spot(-175, -55), spot(175, 55)
    both('180 degrees east is not 180 west', west, at((180, -55)), largest=none, first=none); both('180 degrees west is not 180 east', east, at((-180, 55)), largest=none, first=none)
    for p in ((-180, -55), (-175, -60), (-180, -60)): both(f'on the first side of the range {p}', west, at(p), largest=one(1, *w), first=one(1, *w))
    for p in ((180, 55), (175, 60), (180, 60)): both(f'on the last side of the range {p}', east, at(p), largest=none, first=one(1, *e))
    both('the first ring is empty', [(1, [[[], box(0, 0, 10, 10)]])], at((5, 5)), largest=one(1, M, M), first=one(1, M, M))
    both('the corner of four', [ONE, TWO, (3, rect(0, 10, 10, 20)), (4, rect(10, 10, 20, 20))], at((10, 10)), largest=one(4, *spot(15, 15)), first=one(1, *s5))
    b = box(0, 0, 10, 10); both('a thousand corners more', [(1, [[[b[0], *[(i * D // 100, 0) for i in range(1, 1000)], *b[1:]]]])], at((5, 5)), largest=one(1, *s5), first=one(1, *s5))
    n = 1001; case('all of 1,001 lines', told([(i % n + 1, rect(F(i, 10), 0, F(i + 1, 10), 1)) for i in range(n)], at(*[(F(2 * i + 1, 20), '0.5') for i in range(n)]), at(('100.05', '0.5'))), 0, *flat([(1, i) for i in range(1, n + 1)]), n, *flat([(i, *spot(F(2 * i - 1, 20), '0.5')) for i in range(1, n + 1)]), *spot('50.05', '0.5'), 1, n)
    case('three lines of a number, others between', told([(2 if i % 2 else 9, rect(10 * i, 0, 10 * i + 10, 10)) for i in range(5)], at((45, 5)), at((45, 5), (5, 5))), 0, 1, 9, 1, 9, *spot(25, 5), *spot(25, 5), 1, 9, 1, 9)

def refusals():
    """Two faults in one question: each beside each that comes behind it. And lines that are no question."""
    global group; group = 'faults'; x = cells(1); beyond = [[[(0, 60 * D + 1)]]]
    A = [(ARGUMENT, dict(source=3)), (ARGUMENT, dict(source=-1)), (ARGUMENT, dict(least=-1)), (ARGUMENT, dict(least=T17 + 1))]; S = [(SIZE, dict(stored=[])), (SIZE, dict(stored=[1, 1, 1])), (SIZE, dict(stored=[1, -1, 1]))]; R = [(RANGE, dict(lands=[x, beyond])), (RANGE, dict(stored=[1, -1])), (RANGE, dict(stored=[T17 + 1, 1]))]
    for i, l in enumerate((A, S, R)):
        for r in (A, S, R)[i:]:
            for why, u in l:
                for _, z in r: q = dict(lands=[x, x], stored=[1, 1], source=0, least=0) | z | u; case(f'{u} and {z}', ask(q['lands'], q['stored'], q['source'], q['least']), why)
    for u in (dict(pick=2), dict(among=-1), dict(pick=-1)):
        for l, h, w in (([(0, [])], [], []), ([], [(0, 60 * D + 1)], []), ([], [], [(-180 * D - 1, 0)])): case(f'{u} and a number out of range', told(l, h, w, **u), ARGUMENT)
    good, home = ask([x], [1]), told([ONE], at((5, 5)), at((5, 5)))
    for name, q in (('no word', []), ('the mark alone', [M]), ('section 1', [1, *good[1:]]), ('section 4', [4, *good[1:]]), ('section 0', [0]), ('section -2', [-2, *good[1:]]), ('2 alone', [2]), ('3 alone', [3])): case(name, q, NOTHING)
    for name, q in (('large', good), ('homes', home)):
        case(f'{name}, one more', q + [0], NOTHING); case(f'{name}, one more M', q + [M], NOTHING)
        for i in range(1, len(q)): case(f'{name}, {i} words', q[:i], NOTHING)
        for i in range(len(q)):  # M is allowed for an outline of section 2, a stored area and a position. For those the words behind do not fit.
            if not (name == 'large' and i == len(q) - 1): case(f'{name}, M at {i}', q[:i] + [M] + q[i + 1:], NOTHING)
    case('M for a stored one', good[:-1] + [M], 0, 0, 4, K1350)
    for name, q, i in (('watersheds', good, 3), ('parts', good, 4), ('rings', good, 5), ('corners', good, 6), ('stored', good, 15), ('sheds', home, 3), ('settlements', home, 16), ('wells', home, 19)):
        for d in (-1, 1): case(f'the count of {name} {d:+}', q[:i] + [q[i] + d] + q[i + 1:], NOTHING)
        case(f'the count of {name} below 0', q[:i] + [-1] + q[i + 1:], NOTHING); case(f'the count of {name} very large', q[:i] + [2 ** 64 + q[i]] + q[i + 1:], NOTHING)
    case('a count below 0 at the end', [2, 0, 0, 0, -1], NOTHING); case('fault and no question', ask([x], [1], 3) + [0], NOTHING); case('a watershed without an outline', [3, 0, 0, 1, 1, M, 0, 0], NOTHING)

def by_chance(count, seed):
    """Questions with numbers from small ranges, so that sides, ties and equal numbers are frequent, and a few with a fault."""
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    def shape(corner):
        def a_ring():
            if r.random() < .5: (a, b), (c, d) = corner(), corner(); l = [(a, b), (c, b), (c, d), (a, d)]; return l[::pick((1, -1))]
            return [corner() for _ in range(pick((0, 1, 2, 3, 4, 5)))]
        return [[a_ring() for _ in range(pick((0, 1, 1, 1, 2, 3)))] for _ in range(pick((0, 1, 1, 1, 2)))]
    for i in range(count):
        n = r.randint(0, 4); south = pick((-10, 1350, 2860)); fine = pick((1, 1, 3)); corner = lambda: (78 * D + r.randint(0, 9) * D // 1000, south * D // 100 + r.randint(0, 9) * D // 300 // fine)
        lands = [pick((M, *[shape(corner)] * 5)) for _ in range(n)]; stored = [M] * n if r.random() < .3 else [pick((M, 0, r.randint(0, 10 ** 10))) for _ in range(n)]
        q = ask(lands, stored, r.randint(0, 2), pick((0, r.randint(0, 10 ** 10)))); case(str(i), q, *model.shape_chains(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 10 ** 18)); case(f'{i} with a change', q, *model.shape_chains(q))
        corner = lambda: (r.randint(-3, 6) * D, r.randint(-3, 6) * D); place = lambda: pick((M, *[corner()] * 6, (corner()[0] + D // 2, corner()[1] + D // 2)))
        q = told([(r.randint(1, 4), shape(corner)) for _ in range(r.randint(0, 6))], [place() for _ in range(r.randint(0, 4))], [place() for _ in range(r.randint(0, 4))], r.randint(0, 1), r.randint(0, 1)); case(f'homes {i}', q, *model.shape_chains(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 10 ** 18)); case(f'homes {i} with a change', q, *model.shape_chains(q))

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def answers(folder, questions, work):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'shape_chains'), file, out], check=True, stdout=subprocess.DEVNULL); return out.read_text().split('\n')[:-1]
def by_hand(): asked.clear(); words(); large(); homes(); rare(); refusals(); return asked
def all_cases(count=1500, seed=1): by_hand(); by_chance(count, seed); return asked
def main(folder, count=1500, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}
    with tempfile.TemporaryDirectory() as t: got = answers(folder, [q for _, _, q, _ in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1; ours = model.shape_chains(q)
        if text(want) != a or text(want) != text(ours):
            wrong += 1
            if wrong < 25: print(g, name, '\n  ', text(q)[:300], '\n   wanted', text(want)[:200], '\n   got   ', a[:200], '\n   model ', text(ours)[:200])
    print('; '.join(f'{g} {n}' for g, n in tally.items())); print(f'{len(l)} questions, {wrong} wrong'); return wrong
def of_model():
    """Whether model.py gives the answers that were worked out by hand."""
    for g, name, q, want in by_hand():
        if text(want) != text(model.shape_chains(q)): print('WRONG', g, name); return 1
    print('model.py has the answers by hand'); return 0
if __name__ == '__main__': sys.exit(of_model() if sys.argv[1] == 'model' else bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
