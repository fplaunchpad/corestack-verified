"""The examples of the rule and others, with answers worked out by hand from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all with the program repaired_outlines in FOLDER. Each stands as [case(name, question, answer)]; M is missing. In the answers by hand the rings
are written out, and nothing is taken from model.py."""
import pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; D = 10 ** 15; asked = []; group = ''
NOTHING, ARGUMENT, SIZE, RANGE = 2, 11, 12, 13
ODD, ROUND, SIDE = FILLS = 0, 1, 2
def case(name, question, *answer): asked.append((group, name, list(question), list(answer)))
def flat(l): return [v for x in l for v in x]
def put(o): return [M] if o is M else [len(o), *(x for p in o for x in (len(p), *(y for r in p for y in (len(r), *flat(r)))))]
def ask(fill, *outlines): return [6, fill, len(outlines), *flat(map(put, outlines))]
def box(w, s, e, n): return [(w, s), (e, s), (e, n), (w, n)]
def rect(*b): return [[box(*b)]]
def size(r): return sum(a[0] * b[1] - b[0] * a[1] for a, b in zip(r, [*r[1:], r[0]]))
def inside(r, h):
    """The first corner of [h] that is on no side of the ring [r] is inside it. Rings by hand that touch have such a corner."""
    for x, y in h:
        s = list(zip(r, [*r[1:], r[0]])); left = [(b[0] - a[0]) * (y - a[1]) - (b[1] - a[1]) * (x - a[0]) for a, b in s]
        if any(v == 0 and min(a[0], b[0]) <= x <= max(a[0], b[0]) and min(a[1], b[1]) <= y <= max(a[1], b[1]) for v, (a, b) in zip(left, s)): continue
        return sum(1 for v, (a, b) in zip(left, s) if (a[1] <= y) != (b[1] <= y) and (v > 0) == (b[1] > a[1])) % 2 == 1
    raise ValueError('all corners on the ring')
def parts(rings):
    """The rings by hand as parts: those that run against the clock are the outer ones, and each other one is a hole of the smallest around it. Each begins with its lowest corner."""
    low = lambda r: min(range(len(r)), key=lambda i: (r[i][1], r[i][0])); l = sorted((r[low(r):] + r[:low(r)] for r in map(list, rings)), key=lambda r: [v for x, y in r[:2] for v in (y, x)])
    found = [[r] for r in l if size(r) > 0]
    for h in l:
        if size(h) < 0: min((p for p in found if inside(p[0], h)), key=lambda p: size(p[0])).append(h)
    return found
def numbers(l): return [0 if l else 2, len(l), *(v for p in l for v in (len(p), *(w for r in p for w in (len(r), *(n for c in r for x in c for n in (F(x).numerator, F(x).denominator))))))]
def given(*rings):
    """The reason and the parts of an outline whose rings are written out, those of holes with the clock."""
    if rings == (M,): return [1, 0]
    return numbers(parts(rings))
def told(name, o, *rings, fills=FILLS):
    """The outline [o] has the parts with the rings [rings], those of holes with the clock, for each [fill]."""
    for f in fills: case(f'{name}, {("odd", "round", "side")[f]}', ask(f, o), 0, *given(*rings))
def told_parts(name, o, *l, fills=FILLS):
    """The same with the parts [l] as they are given out, each a list of rings."""
    for f in fills: case(f'{name} in parts, {("odd", "round", "side")[f]}', ask(f, o), 0, *numbers(l))
def moved(f, r): return [f(*c) for c in r]
QUARTER = lambda x, y: (-y, x)
SQUARE = box(0, 0, 2, 2); TRACK = [(0, 0), (4, 0), (4, 4), (1, 4), (1, 1), (3, 1), (3, 3), (0, 3)]; OUTER = [(0, 0), (4, 0), (4, 4), (1, 4), (1, 3), (0, 3)]; HOLE = [(1, 1), (1, 3), (3, 3), (3, 1)]
EIGHT = [(0, 0), (1, 2), (1, 0), (0, 1)]; C = (F(1, 3), F(2, 3)); EAST = [(1, 0), (1, 2), C]; WEST = [(0, 0), C, (0, 1)]

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'
    told('6.1', [[SQUARE]], SQUARE); told('6.1, the other direction', [[SQUARE[::-1]]], SQUARE); told('6.1, three corners more', [[[(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (0, 2), (0, 0)]]], SQUARE)
    told('6.2', [[EIGHT]], EAST, WEST, fills=(ODD, ROUND)); told('6.2', [[EIGHT]], EAST, fills=(SIDE,)); told('6.3', [*rect(0, 0, 2, 2), *rect(2, 0, 4, 2)], box(0, 0, 4, 2)); told('6.4', [*rect(0, 0, 1, 1), *rect(1, 1, 2, 2)], box(0, 0, 1, 1), box(1, 1, 2, 2))
    told('6.5', [[TRACK]], OUTER, HOLE, fills=(ODD,)); told('6.5', [[TRACK]], OUTER, fills=(ROUND, SIDE)); line = [[(0, 0), (2, 2)]]; fro = [[(0, 0), (2, 2), (4, 4), (2, 2)]]
    for f in FILLS: case(f'6.6, {f}', ask(f, *[M] * 999, [[SQUARE]], [line], [], [fro]), 0, *given(M) * 999, *given(SQUARE), *given() * 3)
    r = [(i, 0) for i in range(30)] + [(30, i) for i in range(31)] + [(0, 30)]; told('6.7', [[r]], box(0, 0, 30, 30)); told('6.8', [[[(0, 0), (2, 0), (2, 2), (2, 3), (2, 2), (0, 2)]]], SQUARE)
    told('6.9', [[box(0, 0, 4, 4), box(1, 1, 3, 3)]], box(0, 0, 4, 4), HOLE); told('6.9, the hole the other way', [[box(0, 0, 4, 4), HOLE]], box(0, 0, 4, 4), HOLE)
    whole = box(0, 0, 5, 5)
    told_parts('6.2', [[EIGHT]], [WEST], [EAST], fills=(ODD, ROUND)); told_parts('6.2', [[EIGHT]], [EAST], fills=(SIDE,)); told_parts('6.4', [*rect(0, 0, 1, 1), *rect(1, 1, 2, 2)], [box(0, 0, 1, 1)], [box(1, 1, 2, 2)]); told_parts('6.5', [[TRACK]], [OUTER, HOLE], fills=(ODD,))
    told_parts('6.10', [[box(0, 0, 4, 4), [(0, 0), (2, 1), (1, 2)]]], [box(0, 0, 4, 4), [(0, 0), (1, 2), (2, 1)]])
    told_parts('6.11', [[whole, box(2, 1, 3, 2), box(1, 2, 2, 3), box(3, 2, 4, 3), box(2, 3, 3, 4)]], [whole, [(2, 1), (2, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 3), (4, 3), (4, 2), (3, 2), (3, 1)]], [box(2, 2, 3, 3)])
    told_parts('6.12', [[box(0, 0, 4, 4), [(0, 0), (3, 1), (4, 4), (1, 3)]]], [[(0, 0), (4, 0), (4, 4), (3, 1)]], [[(0, 0), (1, 3), (4, 4), (0, 4)]])
    told_parts('6.13', [[whole, box(1, 1, 2, 2), box(2, 2, 3, 3)]], [whole, [(1, 1), (1, 2), (2, 2), (2, 1)], [(2, 2), (2, 3), (3, 3), (3, 2)]])
    told_parts('6.14', [[box(0, 0, 9, 9), box(1, 1, 8, 8)], [box(2, 2, 7, 7)]], [box(0, 0, 9, 9), [(1, 1), (1, 8), (8, 8), (8, 1)]], [box(2, 2, 7, 7)])
    told_parts('6.15', [[box(0, 0, 6, 6), box(2, 2, 3, 3), [(3, 3), (6, 6), (4, 5)]]], [box(0, 0, 6, 6), [(2, 2), (2, 3), (3, 3), (3, 2)], [(3, 3), (4, 5), (6, 6)]])
    with_clock = lambda a, b: [(a, a), (a, b), (b, b), (b, a)]
    told_parts('a square in a frame in a frame', [[box(0, 0, 11, 11), box(1, 1, 10, 10)], [box(2, 2, 9, 9), box(3, 3, 8, 8)], [box(4, 4, 7, 7)]], [box(0, 0, 11, 11), with_clock(1, 10)], [box(2, 2, 9, 9), with_clock(3, 8)], [box(4, 4, 7, 7)])
    far = [[box(78 * D, 59 * D, 79 * D, 60_001 * 10 ** 12)]]; case('7.12', ask(3, far), ARGUMENT); case('7.13', ask(ODD, far), RANGE)

def shapes():
    """Each shape as it is and turned by a quarter, a half and three quarters: a level edge has other steps in the program than the rest."""
    global group; group = 'shapes'; I = lambda x, y: (x, y); turn = I
    for q in range(4):
        def t(name, o, *rings, fills=FILLS, turn=turn, q=q): told(f'{name}, turned {q}', [[moved(turn, r) for r in p] for p in o], *(moved(turn, r) for r in rings), fills=fills)
        t('a square', [[SQUARE]], SQUARE); t('a triangle', [[[(0, 0), (5, 1), (2, 7)]]], [(0, 0), (5, 1), (2, 7)]); t('a triangle the other way', [[[(0, 0), (2, 7), (5, 1)]]], [(0, 0), (5, 1), (2, 7)])
        t('two that cross like a plus', [*[[box(-3, -1, 3, 1)]], [box(-1, -3, 1, 3)]], [(-1, -3), (1, -3), (1, -1), (3, -1), (3, 1), (1, 1), (1, 3), (-1, 3), (-1, 1), (-3, 1), (-3, -1), (-1, -1)])
        four = [[(-1, -3), (1, -3), (1, -1), (-1, -1)], [(1, -1), (3, -1), (3, 1), (1, 1)], [(-1, 1), (1, 1), (1, 3), (-1, 3)], [(-3, -1), (-1, -1), (-1, 1), (-3, 1)]]
        t('a hole that crosses its part', [[box(-3, -1, 3, 1), box(-1, -3, 1, 3)]], *four, fills=(ODD,)); t('a hole that crosses its part', [[box(-3, -1, 3, 1), box(-1, -3, 1, 3)]], four[1], four[3], fills=(ROUND, SIDE))
        t('one that begins at the side of another', [[box(0, 0, 4, 4)], [box(4, 1, 6, 3)]], [(0, 0), (4, 0), (4, 1), (6, 1), (6, 3), (4, 3), (4, 4), (0, 4)]); t('a side that two share in part', [[box(0, 0, 4, 4)], [box(4, 2, 6, 7)]], [(0, 0), (4, 0), (4, 2), (6, 2), (6, 7), (4, 7), (4, 4), (0, 4)])
        t('a corner that touches a side', [[box(0, 0, 4, 4)], [[(4, 2), (6, 1), (6, 3)]]], [(0, 0), (4, 0), (4, 2), (4, 4), (0, 4)], [(4, 2), (6, 1), (6, 3)]); t('a hole whose corner touches the side', [[box(0, 0, 4, 4), [(4, 2), (2, 1), (2, 3)]]], [(0, 0), (4, 0), (4, 2), (4, 4), (0, 4)], [(4, 2), (2, 1), (2, 3)])
        t('a hole along a side', [[box(0, 0, 4, 4), box(0, 1, 2, 3)]], [(0, 0), (4, 0), (4, 4), (0, 4), (0, 3), (2, 3), (2, 1), (0, 1)]); t('a hole that is the whole', [[SQUARE, SQUARE]]); t('a hole that parts it', [[box(0, 0, 6, 2), box(2, 0, 4, 2)]], box(0, 0, 2, 2), box(4, 0, 6, 2))
        t('one within another', [[box(0, 0, 9, 9)], [box(2, 2, 4, 4)]], box(0, 0, 9, 9)); t('an island in a hole', [[box(0, 0, 9, 9), box(1, 1, 8, 8)], [box(3, 3, 5, 5)]], box(0, 0, 9, 9), box(1, 1, 8, 8)[::-1], box(3, 3, 5, 5)); t('the same one twice', [[SQUARE], [SQUARE]], SQUARE)
        t('the same ring round twice', [[SQUARE * 2]], fills=(ODD,)); t('the same ring round twice', [[SQUARE * 2]], SQUARE, fills=(ROUND, SIDE)); t('a line through it that is a part', [[SQUARE], [[(-1, 1), (3, 1)]], [[(1, -5), (1, 5)]], [[(-1, -1), (4, 4)]]], SQUARE)
        t('corners in the middle of slanted sides', [[[(0, 0), (1, 2), (2, 4), (3, 6), (6, 3), (8, 1), (4, 0)]]], [(0, 0), (4, 0), (8, 1), (3, 6)]); t('a spike that is level', [[[(0, 0), (2, 0), (2, 1), (7, 1), (2, 1), (2, 2), (0, 2)]]], SQUARE); t('a spike inwards', [[[(0, 0), (2, 0), (2, 2), (1, 1), (2, 2), (0, 2)]]], SQUARE)
        t('an hourglass', [[[(0, 0), (2, 0), (0, 2), (2, 2)]]], [(0, 0), (2, 0), (1, 1)], [(1, 1), (2, 2), (0, 2)], fills=(ODD, ROUND)); t('an hourglass, whose ring has no direction', [[[(0, 0), (2, 0), (0, 2), (2, 2)]]], [(1, 1), (2, 2), (0, 2)], fills=(SIDE,)); t('two triangles tip to tip', [[[(0, 0), (2, 0), (1, 1)]], [[(1, 1), (2, 2), (0, 2)]]], [(0, 0), (2, 0), (1, 1)], [(1, 1), (2, 2), (0, 2)])
        t('two that share a slanted side', [[[(0, 0), (4, 0), (4, 4)]], [[(0, 0), (4, 4), (0, 4)]]], box(0, 0, 4, 4)); t('two that share a slanted side in part', [[[(0, 0), (6, 0), (6, 6)]], [[(1, 1), (3, 3), (0, 4)]]], [(0, 0), (6, 0), (6, 6), (3, 3), (0, 4), (1, 1)])
        t('a square whose top goes on over the next', [[box(0, 0, 2, 2)], [box(2, -3, 5, 2)]], [(0, 0), (2, 0), (2, -3), (5, -3), (5, 2), (0, 2)]); t('three in a row', [[box(0, 0, 2, 2)], [box(4, 0, 6, 2)], [box(2, 0, 4, 2)]], box(0, 0, 6, 2)); t('four round a point', [[box(0, 0, 1, 1)], [box(1, 0, 2, 1)], [box(0, 1, 1, 2)], [box(1, 1, 2, 2)]], box(0, 0, 2, 2))
        t('a chessboard', [[box(i, j, i + 1, j + 1)] for i in range(4) for j in range(4) if (i + j) % 2 == 0], *(box(i, j, i + 1, j + 1) for i in range(4) for j in range(4) if (i + j) % 2 == 0)); t('a hole that touches itself at a corner of another', [[box(0, 0, 9, 9), box(2, 2, 4, 4), box(4, 4, 6, 6)]], box(0, 0, 9, 9), box(2, 2, 4, 4)[::-1], box(4, 4, 6, 6)[::-1])
        old = turn; turn = lambda x, y, old=old: QUARTER(*old(x, y))
    for f, rings in ((ODD, [EAST, WEST]), (ROUND, [EAST, WEST]), (SIDE, [EAST])): case(f'the figure of eight from {f}', ask(f, [[EIGHT[2:] + EIGHT[:2]]]), 0, *given(*rings))
    for name, f in (('east and west', lambda x, y: (-x, y)), ('south and north', lambda x, y: (x, -y))):      # what goes round a point the one way goes round it the other way in the mirror
        e, w = (moved(f, r)[::-1] for r in (EAST, WEST)); told(f'the figure of eight with {name} changed', [[moved(f, EIGHT)]], e, w, fills=(ODD, ROUND)); told(f'the figure of eight with {name} changed', [[moved(f, EIGHT)]], e, fills=(SIDE,))
    # Two diamonds whose sides cross at places with other denominators, and corners below 0.
    a = [(-7, 0), (0, -3), (7, 0), (0, 3)]; b = [(-4, 0), (0, -4), (4, 0), (0, 4)]
    x = F(7, 4); y = 4 - x; assert 3 * x + 7 * y == 21      # the north east sides are x + y = 4 and 3 x + 7 y = 21
    told('two diamonds', [[a], [b]], [(-7, 0), (-x, -y), (0, -4), (x, -y), (7, 0), (x, y), (0, 4), (-x, y)])
    told('corners at the ends of the range', [[box(-180 * D, -60 * D, 180 * D, 60 * D)]], box(-180 * D, -60 * D, 180 * D, 60 * D)); told('a part without a ring behind a square', [[SQUARE], []], SQUARE); told('an empty ring in front of a square', [[[], SQUARE]], fills=(ROUND,)); told('a unit of area', [[box(7, 9, 8, 10)]], box(7, 9, 8, 10)); told('half a unit', [[[(0, 0), (1, 0), (0, 1)]]], [(0, 0), (1, 0), (0, 1)])
    # Two lines through (0, 0) from one end of the range to the other, a unit apart at the ends.
    big = [(-180 * D, -60 * D), (180 * D, 60 * D), (180 * D, 60 * D - 1), (-180 * D, 1 - 60 * D)]; c = (0, 0); told('two thin ones', [[big]], [(-180 * D, -60 * D), c, (-180 * D, 1 - 60 * D)], [(180 * D, 60 * D), c, (180 * D, 60 * D - 1)], fills=(ODD, ROUND))
    for n, e in (('a part without a ring', [[]]), ('an empty ring', [[[]]]), ('one corner', [[[(1, 1)]]]), ('a corner many times', [[[(1, 1)] * 50]]), ('three in one line', [[[(0, 0), (3, 3), (1, 1)]]]), ('a level line', [[[(0, 0), (5, 0), (2, 0)]]]), ('an upright line', [[[(0, 0), (0, 5), (0, 2)]]]), ('there and back by the same way', [[[(0, 0), (4, 1), (7, 7), (4, 1)]]])): told(n, e)
    long = flat([(i, i), (i + 1, i)] for i in range(60)) + [(60, 60), (0, 60)]; told('a ring of 122 corners', [[long]], long, fills=(ODD,))
    for n in (2, 7, 17):
        told(f'a ring with each corner {n} times', [[flat([c] * n for c in SQUARE)]], SQUARE); told(f'a staircase of {n} steps', [[flat([(i, i), (i + 1, i)] for i in range(n)) + [(n, n), (0, n)]]], flat([(i, i), (i + 1, i)] for i in range(n)) + [(n, n), (0, n)]); told(f'a slope of {n} pieces', [[[(3 * i, i) for i in range(n + 1)] + [(0, n)]]], [(0, 0), (3 * n, n), (0, n)])
        comb = flat([(2 * i, 0), (2 * i + 1, 0), (2 * i + 1, 5), (2 * i + 2, 5)] for i in range(n)) + [(2 * n, 9), (0, 9)]; told(f'a comb of {n} teeth', [[comb]], comb)
        told(f'{n} rungs', [[box(0, 0, 9, 2 * n), *(box(1, 2 * i, 8, 2 * i + 1) for i in range(1, n))]], box(0, 0, 9, 2 * n), *(box(1, 2 * i, 8, 2 * i + 1)[::-1] for i in range(1, n)))

def one_corner():
    """Triangles that meet at one corner, as parts and as holes: each is a ring of its own. A thin hole close to a side of the outer ring, which it touches at its lowest corner.
    And ways from one corner to another, from the west to the east, with a piece between each two: as parts the pieces are the rings. As holes they part the square: what lies between two holes is a part of its own, and the first and the last way go round one hole."""
    global group; group = 'one corner for all'
    fans = {'four triangles': [[(3, 1), (1, 3)], [(-1, 4), (-4, 1)], [(-3, -1), (-1, -3)], [(1, -4), (4, -1)]], 'three triangles': [[(5, -1), (4, 2)], [(-1, 5), (-3, 4)], [(-4, -1), (-5, -3)]], 'triangles along the axes': [[(3, 0), (2, 1)], [(0, 3), (-1, 2)], [(-3, 0), (-2, -1)], [(0, -3), (1, -2)]],
            'five triangles': [[(5, 0), (4, 1)], [(3, 2), (2, 3)], [(-1, 6), (-5, 1)], [(-6, -1), (-1, -7)], [(1, -7), (6, -1)]], 'triangles on one side': [[(5, 1), (4, 2)], [(4, 3), (3, 4)], [(2, 5), (1, 6)]]}
    thin = {'a thin hole to the north-east': ([(0, 0), (20, 17), (22, 22), (17, 20)], [(0, 0), (9, 10), (10, 9)]), 'a thin hole to the west': ([(0, 0), (5, 20), (-20, 20), (-20, 1)], [(0, 0), (-10, 1), (-5, 5)])}
    way = lambda *l: [[(1 + 3 * i, 6 - i)] for i in l]; low, high = [(-4, -5), (-30, 0), (-20, 30), (-2, 19)], [(5, -4), (30, 0), (30, 20), (6, 18)]
    between = {'three pieces between two corners': way(-3, -2, -1, 1, 2, 3), 'two pieces between two corners': way(-9, -1, 1, 8), 'pieces around two corners': [low, *way(-5, -2, -1, 1), high], 'four pieces around two corners': [low, *way(-7, -3, -2, 1, 2, 4), high]}
    for k in range(4):
        def at(r):
            for _ in range(k): r = moved(QUARTER, r)
            return [(x + 3, y + 8) for x, y in r]
        for n, l in fans.items():
            l = [at([(0, 0), *r]) for r in l]; whole = at(box(-9, -9, 9, 9)); told(f'{n}, turned {k}', [[r] for r in l], *l); told(f'{n} as holes, turned {k}', [[whole, *l]], whole, *(r[::-1] for r in l))
        for n, ways in between.items():
            ring = lambda west, east: at([(0, 0), *east, (2, 12), *west[::-1]]); whole = at(box(-40, -40, 40, 40)); l = [ring(*ways[i:i + 2]) for i in range(0, len(ways), 2)]
            told(f'{n}, turned {k}', [[r] for r in l], *l); told(f'{n} as holes, turned {k}', [[whole, *l]], whole, ring(ways[0], ways[-1])[::-1], *(ring(*ways[i:i + 2]) for i in range(1, len(ways) - 1, 2)))
        # A triangle touches two sides of an L in their middle, and shuts a place in between them.
        whole = at(box(-9, -9, 20, 20)); shape = at([(0, 0), (10, 0), (10, 10), (8, 10), (8, 2), (0, 2)]); triangle = at([(4, 2), (8, 6), (3, 7)]); touched = at([(0, 0), (10, 0), (10, 10), (8, 10), (8, 6), (8, 2), (4, 2), (0, 2)])
        told(f'an L and a triangle, turned {k}', [[shape], [triangle]], touched, triangle); told(f'an L and a triangle as holes, turned {k}', [[whole, shape, triangle]], whole, at([(0, 0), (0, 2), (4, 2), (3, 7), (8, 6), (8, 10), (10, 10), (10, 0)]), at([(4, 2), (8, 2), (8, 6)]))
        for n, (o, h) in thin.items(): told(f'{n}, turned {k}', [[at(o), at(h)]], at(o), at(h))

def lists():
    """Lists of many outlines, parts, rings and corners, in which the first, a middle one and the last is another one than the rest."""
    global group; group = 'lists'; other = box(100, 7, 103, 9)
    for n in (1, 3, 41, 1000):
        for k in sorted({0, n // 2, n - 1} if n < 1000 else {n - 1}):
            fills = FILLS if n < 41 else ((k + 1) % 3,)
            l = [box(3 * i, i % 5, 3 * i + 2, i % 5 + 1) for i in range(n)]; l[k] = box(-9, -9, -1, 50); n < 100 and told(f'{n} parts, number {k + 1} is large', [[r] for r in l], *l, fills=fills)
            for name, x, a in (('a square', [[other]], given(other)), ('M', M, given(M)), ('a line', [[other[:2]]], given()), ('nothing', [], given())): case(f'{n} outlines, number {k + 1} is {name}', ask(k % 3, *([[[SQUARE]]] * k), x, *([[[SQUARE]]] * (n - k - 1))), 0, *given(SQUARE) * k, *a, *given(SQUARE) * (n - k - 1))
            if n < 100: h = [box(3 * i, i % 5, 3 * i + 2, i % 5 + 1) for i in range(n)]; h[k] = box(-9, -9, -1, 50); told(f'{n} holes, number {k + 1} is large', [[box(-20, -20, 500, 90), *h]], box(-20, -20, 500, 90), *(r[::-1] for r in h), fills=fills)
    case('no outline', ask(ODD), 0); case('no outline, round', ask(ROUND), 0)

def few_corners():
    """Rings that are too short for an area, equal parts, rings gone round many times, and numbers that no 64-bit fraction has."""
    global group; group = 'few corners, equal parts and long numbers'; far = box(9, 9, 10, 10)
    # The first ring of a part is its outer one, also without an area: with round no point is in the part, and with side its holes only take away. With odd what was a hole is in.
    for n, r in (('a line', [(5, 5), (7, 9)]), ('one corner', [(1, 1)]), ('no corner', [])): told(f'{n} as the outer ring', [[r, SQUARE]], SQUARE, fills=(ODD,)); told(f'{n} as the outer ring', [[r, SQUARE]], fills=(ROUND, SIDE))
    # Two equal parts give 2, and the hole of the third takes 1 away.
    told('two equal parts and a hole over them', [[SQUARE], [SQUARE], [far, SQUARE]], SQUARE, far, fills=(SIDE,)); told('one part and a hole over it', [[SQUARE], [far, SQUARE]], far, fills=(SIDE,))
    for n in (101, 1001): told(f'a square gone round {n} times', [[SQUARE * n]], SQUARE)
    # The sum over a ring round the whole range is 8.64 x 10^34, and twice this when it goes round twice.
    big = box(-180 * D, -60 * D, 180 * D, 60 * D); told('the whole range gone round twice', [[big * 2]], big, fills=(ROUND, SIDE)); small = box(179 * D + 1, 1, 179 * D + 3, 2); told('a square of two units at 179 degrees', [[small]], small)
    # Two figures of eight. The sides from a to b and from c to d cross at x, and the eastern crossing is the more southern one, by less than a unit.
    def eight(west, up):
        (a, b), (c, d) = q = ((west, 1 - 50 * D), (west + 150 * D, 50 * D - 3 + up)), ((west + 150 * D - 7, 2 - 50 * D), (west + 5, 50 * D - 4)); (px, py), (qx, qy) = ((v[0] - u[0], v[1] - u[1]) for u, v in q)
        k = F((c[0] - a[0]) * qy - (c[1] - a[1]) * qx, px * qy - py * qx); return [a, b, c, d], (a[0] + k * px, a[1] + k * py)
    (p, x), (q, y) = eight(-170 * D, 1), eight(10 * D, 0); assert x[1].denominator > 10 ** 30 < y[1].denominator and y[1] < x[1] and x[1] // 1 == y[1] // 1
    told('two crossings whose latitudes differ by less than a unit', [[p], [q]], [x, p[2], p[1]], [x, p[3], p[0]], [y, q[2], q[1]], [y, q[3], q[0]], fills=(ODD, ROUND))

def knots():
    """Outlines with many corners at which four and more edges meet, where the rings can be put together in more than one way: squares of a grid by chance, holes that touch, and rings through one point.
    The answers are those of model.py. A reason 3 would be a fault of the program."""
    global group; group = 'many edges at a corner'; r = random.Random(11); at = lambda x, y: (x * D // 100, y * D // 100)
    def grid(n, share): return [(i, j) for i in range(n) for j in range(n) if r.random() < share]
    def kite(i, j): return [(3 * i, 3 * j + 1), (3 * i + 1, 3 * j), (3 * i + 3, 3 * j + 1), (3 * i + 1, 3 * j + 3)]
    def star(n, x=0, y=0): return [c for k in range(n) for v in [r.choice([(1, k), (k + 1, 1), (-1, k + 1), (-k - 1, 2)])] for c in ((x, y), (x + 3 * v[0], y + 3 * v[1]), (x + 3 * v[0] - v[1], y + 3 * v[1] + v[0]))]
    for i in range(60):
        n = r.choice((3, 4, 5, 7)); cells = grid(n, r.choice((.3, .5, .6))); whole = box(-1, -1, 3 * n + 1, 3 * n + 1); b = lambda c: box(c[0], c[1], c[0] + 1, c[1] + 1)
        for name, o in (('squares', [[b(c)] for c in cells]), ('holes', [[box(-1, -1, n + 1, n + 1), *map(b, cells)]]), ('holes that touch the side', [[box(0, 0, n, n), *map(b, cells)]]), ('kites', [[whole, *(kite(*c) for c in cells)]]), ('squares and kites', [[b(c)] for c in cells] + [[kite(*c)] for c in grid(n, .3)]),
                        ('a star', [[star(n)]]), ('two stars and holes', [[star(n), star(3, 1, 1)], [whole, star(3, 2, 2)]]), ('one ring', [[[c for i, j in cells for c in b((i, j))]]])):
            for f in FILLS: q = ask(f, [[[at(*c) for c in x] for x in p] for p in o]); case(f'{name} {i}, {f}', q, *model.repaired_outlines(q))
def meeting(a):
    """How many corners of an answer to one outline are in it more than once."""
    i = 3; seen = {}
    for _ in range(a[2]):
        k = a[i]; i += 1
        for _ in range(k):
            for j in range(a[i]): c = tuple(a[i + 1 + 4 * j:i + 5 + 4 * j]); seen[c] = seen.get(c, 0) + 1
            i += 1 + 4 * a[i]
    return sum(v > 1 for v in seen.values())

def refusals():
    """The ends of each range, two faults in one question, and lines that are no question."""
    global group; group = 'refusals'; ok = [[SQUARE]]; fine = [0, *given(SQUARE)]
    for v in (-1, 3, 4, 10 ** 30): case(f'fill {v}', ask(v, ok), ARGUMENT); case(f'fill {v} without an outline', ask(v), ARGUMENT); case(f'fill {v} with M', ask(v, M), ARGUMENT)
    for x, y in ((180, 0), (-180, 0), (0, 60), (0, -60)):
        c = x * D, y * D; d = c[0] + (x > 0) - (x < 0), c[1] + (y > 0) - (y < 0)
        for name, q in (('a corner', lambda c: [ok[0], [[c]]]), ('a corner of a hole', lambda c: [[SQUARE, [c]]]), ('the last corner of the last of 41 parts', lambda c: ok + [[[(0, 0)]]] * 39 + [[[(0, 0)] * 40 + [c]]])):
            case(f'{name} at the end, {x} {y}', ask(ODD, q(c)), *fine); case(f'{name} beyond, {x} {y}', ask(ODD, q(d)), RANGE); case(f'{name} beyond in the last of 41, {x} {y}', ask(SIDE, *[ok] * 39, M, q(d)), RANGE); case(f'{name} beyond in the first of 41, {x} {y}', ask(ROUND, q(d), *[ok] * 40), RANGE); case(f'{name} beyond, and fill, {x} {y}', ask(3, q(d)), ARGUMENT)
    more = [M] * 1_000_000; far = [[[(181 * D, 0)]]]; case('an outline too many', ask(ODD, *more, M), SIZE); case('an outline too many, and one beyond the range', ask(ODD, far, *more), SIZE); case('an outline too many, and fill', ask(3, *more, M), ARGUMENT)
    q = ask(ODD, [[SQUARE, []], []], M, ok)
    for name, x in (('nothing', []), ('M', [M]), ('6 alone', [6]), ('6 0', [6, 0]), ('as section 1', [1, *q[1:]]), ('as section 3', [3, *q[1:]]), ('as section 5', [5, *q[1:]]), ('as section 7', [7, *q[1:]]), ('M in front', [M, *q[1:]]), ('one more', q + [0]), ('one more M', q + [M])): case(name, x, NOTHING)
    for i in range(1, len(q)): case(f'{i} words', q[:i], NOTHING)
    for i in range(len(q)):
        if q[i] is not M and i not in (3, 19): case(f'M at {i}', q[:i] + [M] + q[i + 1:], NOTHING)
    for i in (2, 3, 4, 5, 14, 15, 17, 18, 19):
        for v in (q[i] - 1 if q[i] else -2, q[i] + 1, -1, 2 ** 64 + q[i]):
            if (i, v) != (5, 3): case(f'{v} as the count at {i}', q[:i] + [v] + q[i + 1:], NOTHING)      # with a ring of three corners the numbers behind it are a question by chance

def by_chance(count, seed):
    """Corners on a coarse grid that parts, holes and outlines share, and a few questions with a fault."""
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    for i in range(count):
        s = pick((1, 1, 7, D // 1000, D // 4)); x0, y0 = pick((0, 0, 78, -5, 179)) * D, pick((0, 0, 13, -28, 59)) * D; k = pick((2, 3, 3, 4, 9)); corner = lambda: (x0 + r.randint(-k, k) * s, y0 + r.randint(-k, k) * s)
        def a_ring():
            if r.random() < .5: (a, b), (c, d) = corner(), corner(); return [(a, b), (c, b), (c, d), (a, d)][::pick((1, -1))]
            return [corner() for _ in range(pick((0, 1, 2, 3, 4, 5, 6, 9)))]
        shape = lambda: M if r.random() < .1 else [[a_ring() for _ in range(pick((0, 1, 1, 1, 2, 3)))] for _ in range(pick((0, 1, 1, 2, 3, 6)))]
        q = ask(pick(FILLS), *(shape() for _ in range(pick((0, 1, 1, 2, 5))))); case(str(i), q, *model.repaired_outlines(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 3, 10 ** 18)); case(f'{i} with a change', q, *model.repaired_outlines(q))

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def answers(folder, questions, work):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'repaired_outlines'), file, out], check=True, stdout=subprocess.DEVNULL, timeout=600); return out.read_text().split('\n')[:-1]
def by_hand(): asked.clear(); words(); shapes(); one_corner(); lists(); few_corners(); refusals(); return asked
def all_cases(count=4000, seed=1): by_hand(); count and knots(); by_chance(count, seed); return asked
def main(folder, count=4000, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}
    with tempfile.TemporaryDirectory() as t: got = answers(folder, [q for _, _, q, _ in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1; ours = model.repaired_outlines(q) if g not in ('by chance', 'many edges at a corner') else want
        if text(want) != a or text(want) != text(ours):
            wrong += 1
            if wrong < 25: print(g, name, '\n  ', text(q)[:300], '\n   wanted', text(want)[:400], '\n   got   ', a[:400], '\n   model ', text(ours)[:400])
    many = [a.split() for (g, *_), a in zip(l, got) if g == 'many edges at a corner']; print(f"{len(many)} outlines with {sum(meeting(list(map(int, a))) for a in many):,} corners at which four or more edges meet: {sum(a[1] == '3' for a in many)} with reason 3")
    print('; '.join(f'{g} {n}' for g, n in tally.items())); print(f'{len(l)} questions, {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
