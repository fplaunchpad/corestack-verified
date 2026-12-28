"""Every worked example of rule_1.md and rule_2.md, numbers that stand in their text, and limits
and other ways to the same answer that the examples leave out. Prints what differs, and a count."""
import random
import sys
from fractions import Fraction as F

import rule_1 as one
import rule_2 as two

_ = None                  # missing
MANY = 60                 # how many shapes and texts are tried in another way
tally = {'example': [0, 0], 'text': [0, 0], 'own': [0, 0]}


def check(kind, name, got, expected):
    """`example`: a worked example. `text`: another sentence of the words. `own`: worked out by
    hand, or in another way, for this file."""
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


def ring(*corners, unit=10**12):
    return [(int(F(x) * unit), int(F(y) * unit)) for x, y in corners]


def box(west, south, east, north, unit=10**12):
    return ring((west, south), (east, south), (east, north), (west, north), unit=unit)


FAR = 60_001 * 10**12     # 60.001 degrees
K = 100_000_000
HA = 100_000_000

# ================================================================ rule 1, section 2

FORMS = {
    '2.1': ([[box(0, 0, 2, 2)]], (4, 0, 0), (4, 0, 0), (4, 0, 0), True),
    '2.2': ([[ring((0, 0), (2, 2), (2, 0), (0, 2))]], (2, 0, 0), (2, 0, 0), (1, 1, 0), False),
    '2.3': ([[ring((0, 2), (2, 0), (2, 2), (0, 0))]], (2, 0, 0), (2, 0, 0), (1, 1, 0), False),
    '2.4': ([[ring((0, 0), (0, 4), (3, 1), (3, 3))]], (5, 0, 0), (5, 0, 0), (4, 1, 0), False),
    '2.5': ([[box(0, 0, 2, 2) * 2]], (0, 0, 0), (4, 0, 4), (4, 0, 4), False),
    '2.6': ([[ring((0, 0), (4, 0), (4, 4), (1, 4), (1, 1), (3, 1), (3, 3), (0, 3))]], (11, 0, 0), (15, 0, 4), (15, 0, 4), False),
    '2.7': ([[box(0, 0, 4, 4), box(3, 1, 6, 2)]], (17, 0, 0), (15, 2, 0), (15, 2, 0), False),
    '2.8': ([[box(0, 0, 2, 2)], [box(1, 0, 3, 2)]], (6, 0, 0), (6, 0, 0), (6, 0, 0), True),
    '2.9': ([[box(0, 0, 2, 2), box(1, 0, 3, 2)], [box(2, 0, 4, 2)]], (6, 0, 0), (6, 0, 0), (4, 2, 0), False),
    '2.10': ([[box(0, 0, 2, 2)], [box(2, 0, 4, 2)]], (8, 0, 0), (8, 0, 0), (8, 0, 0), True),
    '2.11, no part': ([], (0, 0, 0), (0, 0, 0), (0, 0, 0), True),
    '2.11, a ring of two': ([[ring((0, 0), (2, 2))]], (0, 0, 0), (0, 0, 0), (0, 0, 0), True),
}


def ask(outline, fill, *points, **named):
    return one.repaired(outline, **{**dict(kx=K, ky=K, points=ring(*points), fill=fill), **named})


for name, (outline, *expected, same) in FORMS.items():
    for fill, areas in zip(one.FILLS, expected):
        got = ask(outline, fill)
        check('example', f'1: {name} {fill}', (got['area'], got['lost'], got['added'], got['same']), (*(a * HA for a in areas), same))
check('example', '1: 2.2, the east half', ask(FORMS['2.2'][0], 'side', ('1.5', 1), ('0.5', 1))['in'], [True, False])
check('example', '1: 2.3, the west half', ask(FORMS['2.3'][0], 'side', ('1.5', 1), ('0.5', 1))['in'], [False, True])
check('example', '1: 2.4, the west half', ask(FORMS['2.4'][0], 'side', ('2.9', 2), ('0.5', 2))['in'], [False, True])
for fill in one.FILLS:
    check('example', f'1: 2.12 {fill}', ask(FORMS['2.1'][0], fill, (0, 1), (1, 0), (2, 1), (1, 2))['in'], [True, True, False, False])
    check('example', f'1: 2.12, 2.10 {fill}', ask(FORMS['2.10'][0], fill, (2, 1))['in'], [True])
    check('example', f'1: 2.12, 2.6 {fill}', ask(FORMS['2.6'][0], fill, (2, 2))['in'], [fill != 'odd'])
far = [[[(0, FAR), (0, 0), (1, 1)]]]
check('example', '1: 2.13', [why(one.repaired, far, 0, K, [], 'odd'), why(one.repaired, far, K, K, [(0, FAR)], 'odd'),
                             why(one.repaired, [], K, K, [(0, FAR)], 'odd')], ['Scale', 'Corner', 'Point'])
check('own', '1: 2, a half of a cm2 goes up', [one.repaired([[box(0, 0, 1, 1, 10**15)]], 1, ky, [], 'odd')['area'] for ky in (49, 50, 149, 150)], [0, 1, 1, 2])
check('own', '1: 2, not `same` though nothing is lost in cm2', [ask([[ring((0, 0), (2, 2), (2, 0), (0, 2), unit=1)]], 'side')[n] for n in ('area', 'lost', 'same')], [0, 0, False])
check('own', '1: 2, a part whose first ring has no corner', ask([[[], box(0, 0, 2, 2)]], 'odd', (1, 1)), {'in': [True], 'area': 4 * HA, 'lost': 0, 'added': 0, 'same': False})
check('own', '1: 2, `side` with a hole and nothing round it', ask([[[], box(0, 0, 2, 2)]], 'side')['area'], 0)
check('own', '1: 2, the limits', [why(ask, [[box(-180, -60, 180, 60, 10**15)]], 'odd', kx=k) for k in (0, 1, 120_000_000, 120_000_001)], ['Scale', 'accepted', 'accepted', 'Scale'])
check('own', '1: 2, the number of things', [why(ask, FORMS['2.7'][0], 'odd', (0, 0), most_things=n) for n in (13, 12)], ['accepted', 'Long'])

check('own', '1: 2, `round` looks at every hole', [ask([[box(0, 0, 4, 4), box(5, 5, 6, 6), box(1, 1, 2, 2)]], fill)['area'] for fill in one.FILLS], [16 * HA, 15 * HA, 15 * HA])

# In other ways: the turns times the area are the signed area of the ring, whatever its form
r = random.Random(7)


def lattice(size, corners):
    return [(r.randint(0, size), r.randint(0, size)) for _ in range(corners)]


def signed(some):
    return F(sum(p[0] * q[1] - q[0] * p[1] for p, q in one.edges_of(some)), 2)


def exchanged(rings):
    return [[(y, x) for x, y in some] for some in rings]


for n in range(MANY):
    rings = [lattice(6, r.randint(0, 7)) for _ in range(2)]
    found = list(one.pieces(rings))
    check('own', '1: pieces, the signed areas', [sum(p[0] * p[-1][k] for p in found) for k in (0, 1)], [signed(some) for some in rings])
    turned = list(one.pieces(exchanged(rings)))
    for way in (lambda t: t[0] % 2 or t[1] % 2, lambda t: t[0] and not t[1], lambda t: t[0] - t[1] >= 1):
        # exchanging the axes turns the sign of all turns
        check('own', '1: pieces, with the axes exchanged', sum(p[0] for p in turned if way([-t for t in p[-1]])), sum(p[0] for p in found if way(p[-1])))
for n in range(MANY):       # sides along the axes: count the unit squares by their centres
    outline = [[box(*sorted_box, unit=1) for _ in range(r.randint(1, 2)) for sorted_box in [(r.randint(0, 3), r.randint(0, 3), r.randint(3, 6), r.randint(3, 6))]]
               for _ in range(2)]
    twice = [[[(2 * x, 2 * y) for x, y in some] for some in part] for part in outline]
    centres = [(x, y) for x in range(1, 12, 2) for y in range(1, 12, 2)]
    for fill in one.FILLS:
        got = one.repaired([[[(x * 10**15, y * 10**15) for x, y in some] for some in part] for part in twice], 5, 5, [(x * 10**15, y * 10**15) for x, y in centres], fill)
        check('own', f'1: 2, squares counted, {fill}', got['area'], sum(got['in']))

# ================================================================ rule 1, section 3

S = 100_000_000
FIVE = [(500, 400), (500, 401), (390, 401)], [(500, 500), (500, _)], [(500, _), (300, _)], [(_, 900), (500, _)], [(0, 900), (500, 0)], []
REMAIN = [([2, 3], [2, 3], [1, 2]), ([1], [1, 2], [1, 2]), ([1], [1], [1]), ([2], [2], [2]), ([], [], [2]), ([], [], [])]


def stay(shapes, source, least=400 * S):
    return one.remaining([tuple(v if v is None else v * S for v in shape) for shape in shapes], source, least)


for n, (shapes, expected) in enumerate(zip(FIVE, REMAIN), 1):
    for source, those in zip(('column', 'each', 'drawn'), expected):
        check('example', f'1: 3.{n} {source}', stay(shapes, source)['remain'], those)
check('example', '1: 3.2, reason', stay(FIVE[1], 'column'), {'remain': [1], 'reasons': [0, 3], 'areas': [500 * S, _]})
check('example', '1: 3.5, reasons', stay(FIVE[4], 'column')['reasons'], [2, 4])
check('example', '1: 3.7', [why(one.remaining, [(-1, _)], 'each', -1), one.remaining([(400 * S + 1, _), (400 * S, _)], 'each', 400 * S)['remain'],
                            why(one.remaining, [(1, 10**17 + 1)], 'drawn', 0)], ['Least', [1], 'Area'])
check('text', '1: 3, 400 ha in cm2', 400 * S, 40_000_000_000)
check('own', '1: 3, areas', stay(FIVE[3], 'each')['areas'], [_, 500 * S])
check('own', '1: 3, a stored 0 is known', stay([(500, 0), (500, _)], 'column')['reasons'], [4, 3])
check('own', '1: 3, limits', [why(one.remaining, [(v, w)], 'each', least) for v, w, least in ((0, 0, 0), (10**17, 10**17, 10**17), (10**17 + 1, 0, 0), (-1, 0, 0), (1, 1, 10**17 + 1), (_, -1, 0))],
      ['accepted', 'accepted', 'Area', 'Area', 'Least', 'Area'])
check('own', '1: 3, long', [why(one.remaining, [(1, 1)] * 3, 'each', 0, most_shapes=n) for n in (3, 2)], ['accepted', 'Long'])

# ================================================================ rule 1, section 4

METRE = 10**10


def metres(*sides):
    return box(*sides, unit=METRE)


def grid(*rows, x0=0, y0=90):
    return (x0 * METRE, y0 * METRE, 30 * METRE, 30 * METRE, [list(row) for row in rows])


G = grid((1, 2), (3, 4), (5, 6))


def largest(body, square_metres, take, grow=15, small=900, maps=(G, G)):
    got = one.largest_at([body], K, K, square_metres * 10_000, grow * 1_000, small * 10_000, take, maps)
    return got[0] if maps[0] is maps[1] else got


holed = [metres(0, 0, 60, 60), metres(10, 10, 20, 20)]
for name, body, area, centre, touched, small in (
        ('4.1', [metres(0, 0, 10, 89)], 890, (5, 3, 3), (5, 3, 3), 900), ('4.2', [metres(0, 0, 10, 90)], 900, (_, 0, 0), (5, 3, 3), 900),
        ('4.3', [metres(30, 0, 40, 30)], 300, (6, 2, 2), (6, 1, 1), 900), ('4.4', [metres(31, 0, 40, 30)], 270, (6, 1, 1), (6, 1, 1), 900),
        ('4.5', holed, 3_500, (6, 3, 3), (6, 4, 4), 900), ('4.6', holed, 3_500, (6, 6, 6), (6, 4, 4), 3_501),
        ('4.7', [ring((15, 0), unit=METRE)], 0, (5, 1, 1), (_, 0, 0), 900), ('4.8', [metres(100, 0, 110, 10)], 100, (_, 0, 0), (_, 0, 0), 900)):
    check('example', f'1: {name} centre', largest(body, area, 'centre', small=small), centre)
    check('example', f'1: {name} touched', largest(body, area, 'touched', small=small), touched)
flat = [metres(0, 0, 60, 30)]
less, none_known = grid((1, 2), (3, 4), (5, _)), grid((1, 2), (3, 4), (_, _))
check('example', '1: 4.9', largest(flat, 1_800, 'centre', maps=(less, none_known)), [(5, 2, 1), (_, 2, 0)])
base = dict(outline=[flat], kx=K, ky=K, area=0, grow=0, small=0, take='centre', maps=[G, G])
check('example', '1: 4.10', [why(one.largest_at, **{**base, **change}) for change in (dict(area=-1, grow=-1), dict(grow=-1, maps=[G, (0, 0, 0, 1, [])]),
                             dict(maps=[(0, 0, 1, 1, [[1, 2], [1]]), (0, 0, 1, 1, [[10**15 + 1]])]))], ['Area', 'Margin', 'Map'])
check('own', '1: 4, two maps with their own grids, and centres on the south side', largest(flat, 1_800, 'centre', maps=(G, grid((7, 8), y0=15), )), [(6, 2, 2), (8, 2, 2)])
check('own', '1: 4, a map without rows, and with empty rows', largest(flat, 0, 'touched', maps=(grid(), grid((), ()))), [(_, 0, 0), (_, 0, 0)])
check('own', '1: 4, a slanted distance of exactly 5 m', [one.largest_at([[ring((18, 11), unit=METRE)]], K, K, 0, mm, 1, 'centre', [G, G])[0][1] for mm in (4_999, 5_000)], [0, 1])
check('own', '1: 4, an edge that cuts off a corner', [largest([ring(*corners, unit=METRE)], 0, 'touched')[1] for corners in (((0, 20), (10, 30)), ((0, 30), (30, 60)), ((29, 0), (31, 2)), ((30, 0), (30, 90)), ((0, 0), (0, 0)), ((1, 1),))], [1, 1, 2, 0, 0, 1])
check('own', '1: 4, `kx` and `ky` are not one', [one.largest_at([[ring((15, 0), unit=METRE)]], kx, ky, 0, 15_000, 1, 'centre', [G, G])[0][1] for kx, ky in ((K, K), (K, K + 1), (K // 2, K), (K + 1, K))], [1, 0, 1, 1])
check('own', '1: 4, long', [why(one.largest_at, **base, most_things=a, most_pixels=b) for a, b in ((7, 12), (6, 12), (7, 11))], ['accepted', 'Long', 'Long'])
for n in range(MANY):       # rectangles: a pixel is touched when the two open rectangles meet, or when a side runs within
    w, s = r.randint(-3, 8), r.randint(-3, 8)
    e, t = w + r.randint(0, 6), s + r.randint(0, 6)
    got = one.largest_at([[box(w, s, e, t, unit=2)]], 1, 1, 0, 0, 0, 'touched', [(0, 18, 6, 6, [[1] * 3] * 3)] * 2)[0][1]
    by_hand = sum(max(w, 3 * c) < min(e, 3 * c + 3) and max(s, 3 * q) < min(t, 3 * q + 3) or (w == e and 3 * c < w < 3 * c + 3 and max(s, 3 * q) < min(t, 3 * q + 3))
                  or (s == t and 3 * q < s < 3 * q + 3 and max(w, 3 * c) < min(e, 3 * c + 3)) or (w == e and s == t and 3 * c < w < 3 * c + 3 and 3 * q < s < 3 * q + 3)
                  for c in range(3) for q in range(3))
    check('own', '1: 4, rectangles touched', got, by_hand)

# ================================================================ rule 1, section 5

SHEDS = [('12_100', [[box(0, 0, 10, 10)]]), ('12_101', [[box(10, 0, 20, 10)]])]
FIELDS = 'villages', 'without a name', 'names', 'text', 'list'
five = [[[box(*sides)]] for sides in ((8, 4, 12, 6), (2, 2, 3, 3), (4, 10, 6, 12), (20, 10, 22, 12), (30, 0, 31, 1))]
for meet, expected in (('touch', ['12_100_12_101_0', '12_100_1', '12_100_2', '12_101_3', '_4']), ('area', ['12_100_12_101_0', '12_100_1', '_2', '_3', '_4'])):
    got = one.identifiers(five, SHEDS, one.ABSENT, meet)
    for n, (answer, text) in enumerate(zip(got, expected), 1):
        check('example', f'1: 5.{n} {meet}', answer['identifier'], text)
    check('example', f'1: 5.7, absent, {meet}', [answer[name] for answer in got for name in FIELDS], [_] * 25)


def villages(those, meet='touch', body=(2, 2, 3, 3)):
    got = one.identifiers([[[box(*body)]]], [], those, meet)[0]
    return tuple(got[name] for name in FIELDS)


SQUARE = [[box(0, 0, 10, 10)]]
check('example', '1: 5.6', villages([(name, SQUARE) for name in ('Tara', 'Asha', 'Asha', _, 'Do"b')]), (5, 1, 3, 'Asha, Do"b, Tara', '["Asha","Do\\"b","Tara"]'))
check('example', '1: 5.7', [villages([(_, SQUARE)]), villages([])], [(1, 1, 0, _, '[]'), (0, 0, 0, _, '[]')])
for hole, touch in ((box(3, 3, 6, 6), 0), (box(4, 4, 5, 5), 1)):
    check('example', '1: 5.8', [villages([('V', [[box(0, 0, 10, 10), hole]])], meet, (4, 4, 5, 5))[0] for meet in ('touch', 'area')], [touch, 0])
check('example', '1: 5.9', [one.identifiers([[[ring((10, 5))]]], SHEDS, [], meet)[0]['identifier'] for meet in ('touch', 'area')], ['12_100_12_101_0', '_0'])
check('example', '1: 5.10', why(one.identifiers, [far], [(_, [])], [], 'touch'), 'Corner')
check('own', '1: 5, the list', villages([(chr(n), SQUARE) for n in (0, 8, 9, 10, 11, 12, 13, 31, 32, 34, 47, 92, 127, 233, 0x1F600)])[-1],
      '["\\u0000","\\b","\\t","\\n","\\u000b","\\f","\\r","\\u001f"," ","\\"","/","\\\\","\x7f","é","\U0001F600"]')
check('own', '1: 5, the order of names', villages([(name, SQUARE) for name in ('b', 'ab', 'a', 'B', 'é', '', '\U0001F600', '\uFFFD')])[2:4], (8, ', a, ab, b, B, é, \uFFFD, \U0001F600'.replace(', a, ab, b, B', ', B, a, ab, b')))
check('own', '1: 5, only an empty name', villages([('', SQUARE)]), (1, 0, 1, '', '[""]'))
check('own', '1: 5, one in the other, both ways', [villages([('V', [[box(*v)]])], meet, b)[0] for v, b in (((0, 0, 9, 9), (2, 2, 3, 3)), ((2, 2, 3, 3), (0, 0, 9, 9))) for meet in ('touch', 'area')], [1] * 4)
check('own', '1: 5, a cross without a corner in the other', [villages([('V', [[box(4, 0, 5, 9)]])], meet, (0, 4, 9, 5))[0] for meet in ('touch', 'area')], [1, 1])
check('own', '1: 5, long', [why(one.identifiers, [SQUARE], [('ab', SQUARE)], [('abc', SQUARE)], 'touch', most_things=a, most_characters=b) for a, b in ((21, 3), (20, 3), (21, 2))], ['accepted', 'Long', 'Long'])
for n in range(MANY):
    p, q = ([r.randint(0, 5), r.randint(0, 5), r.randint(0, 5), r.randint(0, 5)] for _ in 'pq')
    p, q = ([min(v[0], v[2]), min(v[1], v[3]), max(v[0], v[2]), max(v[1], v[3])] for v in (p, q))
    sides = max(p[0], q[0]), min(p[2], q[2]), max(p[1], q[1]), min(p[3], q[3])
    check('own', '1: 5, rectangles meet', [one.do_meet([[box(*p, unit=1)]], [[box(*q, unit=1)]], meet) for meet in ('touch', 'area')], [sides[0] <= sides[1] and sides[2] <= sides[3], sides[0] < sides[1] and sides[2] < sides[3]])

# ================================================================ rule 1, section 6

POND, TANK = ([[metres(0, 0, 10, 10)]], 100, []), ([[metres(60, 0, 100, 50)]], 2_000, [])


def records(*points, noarea='zero', keep='closest', reach=90_000):
    got = one.census([], [POND, TANK], [], [(int(F(x) * METRE), int(F(y) * METRE), K, K, size, []) for x, y, size in points], reach, noarea, keep)
    return got['chosen'], got['kept']


check('example', '1: 6.1', [records((100, 5, size))[0] for size in (1_050, 1_051)], [[1], [2]])
check('example', '1: 6.2', [records(('100.001', 5, 1_050))[0], records((200, 5, 5))[0]], [[2], [0]])
check('example', '1: 6.3', [records((x, 5, _), noarea=noarea)[0] for x in (30, 150) for noarea in ('zero', 'only')], [[1], [0], [2], [2]])
two_points = (30, 5, 3_000), (30, 5, 1_900)
check('example', '1: 6.4', [records(*two_points, keep=keep) for keep in ('closest', 'first')], [([2, 2], [0, 2]), ([2, 2], [0, 1])])
check('example', '1: 6.5', records((30, 5, 2_100), (30, 5, 1_900)), ([2, 2], [0, 1]))
check('example', '1: 6.6', [records((150, 5, _), (150, 5, 9_000), noarea=noarea)[1] for noarea in ('only', 'zero')], [[0, 2], [0, 1]])


def table(point_values, census_columns=('depth', 'uid', 'owner')):
    bodies = [(POND[0], 100, ['Hire', '2']), (TANK[0], 2_000, ['Kere', '3'])]
    got = one.census(['name', 'depth'], bodies, list(census_columns), [(80 * METRE, 5 * METRE, K, K, 2_000, point_values)], 90_000, 'only', 'closest')
    return got['columns'], got['values']


check('example', '1: 6.7', table([_, '77', 'Asha']), (['name', 'depth', 'owner'], [['Hire', '2', _], ['Kere', '3', 'Asha']]))
check('example', '1: 6.7, a depth of 5', table(['5', '77', 'Asha'])[1][1], ['Kere', '5', 'Asha'])
bad = dict(body_columns=['depth', 'depth'], bodies=[(SQUARE, -1, ['1', '2'])], census_columns=[], points=[(0, 0, 0, 1, _, [])], reach=-1, noarea='only', keep='first')
check('example', '1: 6.8', [why(one.census, **bad), why(one.census, **{**bad, 'reach': 0, 'points': []})], ['Reach', 'Area'])


def in_order(name, function, good, faults):
    """faults: (reason, changes) in the order of the words. With all faults the first is given, and
    without the first ones the next."""
    check('own', f'{name}, the good input', why(function, **good), 'accepted')
    for i, (reason, change) in enumerate(faults):
        given = dict(good)
        for _reason, later in faults[:i - 1 if i else None:-1]:
            given.update(later)
        check('own', f'{name}, the order: {reason}', why(function, **given), reason)


# each change keeps the faults of the later ones
outline, record = [[[(0, 0), (1, 1)]]], [0, 0, K, K, _, ['1', '1']]
steps = [('Fields', dict(points=[record])), ('Names', dict(body_columns=['a', 'a'])), ('Area', dict(bodies=[(outline, -1, [])])), ('Point', dict(points=[[0, FAR] + record[2:]])),
         ('Corner', dict(bodies=[(far, -1, [])])), ('Scale', dict(points=[[0, FAR, 0] + record[3:]])), ('Reach', dict(reach=-1)), ('Long', dict(most_points=0))]
in_order('1: 6', one.census, dict(body_columns=[], bodies=[(outline, 1, [])], census_columns=[], points=[], reach=0, noarea='only', keep='first'), steps[::-1])
bent = [1, 2], [10**15 + 1]
steps = [('Value', dict(maps=[G, grid(bent[1])])), ('Map', dict(maps=[G, grid(*bent)])), ('Grid', dict(maps=[G, (0, FAR, 1, 1, bent)])), ('Margin', dict(small=-1)), ('Corner', dict(outline=far)),
         ('Area', dict(area=-1)), ('Scale', dict(ky=0)), ('Long', dict(most_pixels=8))]
in_order('1: 4', one.largest_at, base, steps[::-1])
check('own', '1: 6, the bodies have `uid`', one.census(['uid'], [(SQUARE, 1, ['7'])], ['uid', 'a'], [(0, 0, K, K, 1, ['8', '9'])], 0, 'only', 'first')['values'], [['7', '9']])
check('own', '1: 6, `first` with `only`', records((150, 5, _), (150, 5, 2_000), noarea='only', keep='first')[1], [0, 1])
check('own', '1: 6, reach of 0', [records((x, 5, 1), reach=0)[0] for x in (0, 10, 11, 100, 101)], [[1], [1], [0], [2], [0]])
check('own', '1: 6, three alike', [records(*[(150, 5, size)] * 3)[1] for size in (_, 5)], [[0, 1], [0, 1]])
check('own', '1: 6, the scale of each point', one.census([], [POND], [], [(20 * METRE, 5 * METRE, k, 1, 1, []) for k in (K, K + 1)], 10_000, 'only', 'first')['chosen'], [1, 0])

# ================================================================ rule 1, section 7


def squares(*corners):
    return [[[box(x, y, F(x) + 2, F(y) + 2)]] for x, y in corners]


BODIES, PONDS = squares((0, 0), (3, 0), (10, 0)), squares((1, 1), (2, 1), (20, 0))


def lines(bodies, ponds, meet, join):
    got = one.merged(bodies, ponds, meet, join)
    return [line[:2] for line in got['lines']], got['several']


check('example', '1: 7.1', lines(BODIES, PONDS, 'touch', 'groups'), ([([1, 2], [1, 2]), ([3], []), ([], [3])], []))
check('example', '1: 7.2', lines(BODIES, PONDS, 'touch', 'each'), ([([1], [1, 2]), ([2], [1, 2]), ([3], []), ([], [3])], [1, 2]))
for join in ('groups', 'each'):
    check('example', f'1: 7.3 {join}', lines(BODIES, PONDS, 'area', join), ([([1], [1]), ([2], [2]), ([3], []), ([], [3])], []))
    check('example', f'1: 7.5 {join}', [lines([], PONDS, 'touch', join)[0], lines(BODIES, [], 'touch', join)[0], lines([], [], 'touch', join)[0]],
          [[([], [n]) for n in (1, 2, 3)], [([n], []) for n in (1, 2, 3)], []])
    check('example', f'1: 7.6 {join}', lines([BODIES[0]] * 2, [], 'touch', join)[0], [([1], []), ([2], [])])
check('example', '1: 7.4', ask(one.merged(BODIES, PONDS, 'area', 'each')['lines'][0][2], 'odd')['area'], 7 * HA)
check('example', '1: 7.7', lines(squares((6, 0), (0, 0), (3, 0)), squares(('1.5', 0), ('4.5', 0)), 'area', 'groups'), ([([1, 2, 3], [1, 2])], []))
check('own', '1: 7, the outline', one.merged(BODIES, PONDS, 'touch', 'groups')['lines'][0][2], [BODIES[0][0], BODIES[1][0], PONDS[0][0], PONDS[1][0]])
check('own', '1: 7, refusals', [why(one.merged, [far], [SQUARE], 'touch', 'each', most_things=n) for n in (12, 13)], ['Long', 'Corner'])

# ================================================================ rule 2, section 2

M6 = 1_000_000


def cells(outline, by, holes='keep', side=10, least=300):
    return [(s['cells'], s['left']) for s in two.grid_cells(outline, side, least, by, holes)]


def plain(*sides):
    return box(*sides, unit=1)


FULL = [(i, j, M6) for i in (0, 1) for j in (0, 1)]
for by in ('whole', 'parts'):
    for holes in ('keep', 'fill'):
        way = f'{by} {holes}'
        check('example', f'2: 2.1 {way}', cells([[plain(0, 0, 20, 20)]], by, holes), [(FULL, 0)])
        check('example', f'2: 2.2 {way}', cells([[plain(0, 0, 13, 10)]], by, holes), [([(0, 0, M6), (1, 0, 300_000)], 0)])
        check('example', f'2: 2.3 {way}', cells([[plain(0, 0, 129, 100)]], by, holes, side=100), [([(0, 0, M6)], 224_806)])
        check('example', f'2: 2.4 {way}', cells([[plain(0, 0, 5, 5)]], by, holes), [([], M6)])
        check('example', f'2: 2.7 {way}', cells([[ring((0, 0), (20, 20), (20, 0), (0, 20), unit=1)]], by, holes), [([(i, j, 500_000) for i, j, _s in FULL], 0)])
        check('example', f'2: 2.9 {way}', cells([[ring((0, 0), (30, 0), unit=1)]], by, holes), [([], _)])
        check('example', f'2: 2.8 {way}', cells([], by, holes), [([], _)] if by == 'whole' else [])
apart = [[plain(0, 0, 12, 10)], [plain(18, 0, 30, 10)]]
check('example', '2: 2.5 parts', cells(apart, 'parts'), [([(0, 0, M6)], 166_667)] * 2)
check('example', '2: 2.5 whole', cells(apart, 'whole'), [([(0, 0, M6), (1, 0, 400_000), (2, 0, M6)], 0)])
for by in ('whole', 'parts'):
    check('example', f'2: 2.6 {by}', [cells([[plain(0, 0, 10, 10), plain(1, 1, 9, 10)]], by, holes) for holes in ('keep', 'fill')], [[([], M6)], [([(0, 0, M6)], 0)]])
check('example', '2: 2.9, 4 cells', [why(two.grid_cells, [[ring((0, 0), (30, 0), unit=1)]], 10, 300, 'whole', 'keep', most_cells=n) for n in (4, 3)], ['accepted', 'Large'])
check('example', '2: 2.1, 9 cells', [why(two.grid_cells, [[plain(0, 0, 20, 20)]], 10, 300, 'whole', 'keep', most_cells=n) for n in (9, 8)], ['accepted', 'Large'])
check('example', '2: 2.10', [why(two.grid_cells, [], 0, 0, 'whole', 'keep'), why(two.grid_cells, far, 10**12, 0, 'whole', 'keep'),
                             why(two.grid_cells, [[plain(0, 0, 4_000, 2_500)]], 1, 300, 'whole', 'keep')], ['Side', 'Least', 'Large'])
check('own', '2: 2, holes go into the grid with `keep`', [cells([[plain(10, 0, 20, 10), plain(5, 0, 7, 10)]], 'whole', holes)[0][0] for holes in ('keep', 'fill')],
      [[(0, 0, 700_000), (1, 0, 500_000)], [(0, 0, M6)]])
check('own', '2: 2, a filled hole out of range', why(two.grid_cells, [[plain(0, 0, 1, 1), far[0][0]]], 1, 1, 'whole', 'fill'), 'Corner')
for n in range(MANY):       # with the least of 1 all but slivers is kept, and the shares add up
    outline = [[lattice(20, r.randint(3, 6)) for _ in range(r.randint(1, 2))] for _ in range(r.randint(1, 2))]
    got, side = two.grid_cells(outline, 7, 1, 'whole', 'keep')[0], 7
    area = sum(p[0] for p in one.pieces([some for part in outline for some in part]) if one.odd_in(one.by_part(outline, p[-1])))
    check('own', '2: 2, the shares add up', abs(sum(c[2] for c in got['cells']) * side**2 - area * M6) <= F(1002, 2) * 9 * side**2, True)
    turned = two.grid_cells([exchanged(part) for part in outline], 7, 300, 'whole', 'keep')[0]
    check('own', '2: 2, with the axes exchanged', (sorted((j, i, share) for i, j, share in turned['cells']), turned['left']), tuple(two.grid_cells(outline, 7, 300, 'whole', 'keep')[0].values()))
check('text', '2: 2, 13, areas of a cell of 0.004 degree are not 16 ha', [round(100 * (1 - F(16 * 10, ha))) for ha in (192, 173)], [17, 8])

# ================================================================ rule 2, section 3

CROPS = [8, 9, 10, 11]


def share(classes, crops=CROPS, over=400):
    return two.crop_share([classes], crops, over)[0]


check('example', '2: 3.1', share([8, 8, 6, 6, 6]), (5, 5, 400_000, False))
check('example', '2: 3.2', share([8, 8, 6, 6, _]), (5, 4, 500_000, True))
check('example', '2: 3.3', [share(classes, over=over) for classes in ([_, _], []) for over in (400, 0)], [(2, 0, _, False)] * 2 + [(0, 0, _, False)] * 2)
check('example', '2: 3.4', [share([12] * 3, crops)[2] for crops in (CROPS, [9, 10, 11, 12])], [0, M6])
check('example', '2: 3.5', [share(classes, over=0)[3] for classes in ([6], [6, 8])], [False, True])
check('example', '2: 3.6', [share([8], [])[2], why(two.crop_share, [[0]], [14], 0), why(two.crop_share, [[0]], [], 0)], [0, 'Crops', 'Code'])
check('example', '2: 3.7', share([8, 6, 6])[2], 333_333)
check('own', '2: 3, a class twice in `crops`', share([8, 6, 6], [8, 8]), share([8, 6, 6], [8]))
check('own', '2: 3, over = 1,000', share([8], over=1_000)[3], False)
check('own', '2: 3, limits', [why(two.crop_share, [[8, 8], [8]], CROPS, over, a, b) for over, a, b in ((1_000, 2, 3), (1_001, 2, 3), (-1, 2, 3), (0, 1, 3), (0, 2, 2))], ['accepted', 'Over', 'Over', 'Long', 'Long'])

# ================================================================ rule 2, section 4

FIRST = (['area', 'name'], [('A', ['5', 'Hire']), ('B', ['7', 'Kere']), (_, ['1', 'Tota'])])
ONE = (['ci', 'area'], [('B', ['1.2', '8']), ('A', ['0.9', '5'])])
TWO = (['ndvi'], [('A', ['0.4'])])
TWICE = (['ndvi'], [('A', ['0.4']), ('A', ['0.6'])])


def rows(further, join='inner', clash='last', twice='refuse'):
    got = two.joined(FIRST, further, join, twice, clash)
    return got['columns'], got['lines'], got['absent']


ALL_NAMES, LINE_A = ['area', 'name', 'ci', 'ndvi'], ('A', ['5', 'Hire', '0.9', '0.4'], [])
LAST = (_, ['1', 'Tota', _, _], [])
check('example', '2: 4.1', rows([ONE, TWO]), (ALL_NAMES, [LINE_A], []))
check('example', '2: 4.2', rows([ONE, TWO], 'left'), (ALL_NAMES, [LINE_A, ('B', ['8', 'Kere', '1.2', _], ['area']), LAST], []))
check('example', '2: 4.3', rows([ONE, TWO], 'left', 'first'), (ALL_NAMES, [LINE_A, ('B', ['7', 'Kere', '1.2', _], ['area']), LAST], []))
check('example', '2: 4.4', rows([ONE, one.ABSENT]), (ALL_NAMES[:3], [('A', ['5', 'Hire', '0.9'], []), ('B', ['8', 'Kere', '1.2'], ['area'])], [2]))
check('example', '2: 4.5', rows([ONE, (['ndvi'], [])]), (ALL_NAMES, [], []))
check('example', '2: 4.6', rows([(['area'], [('A', [_])])]), (['area', 'name'], [('A', ['5', 'Hire'], [])], []))
check('example', '2: 4.7', [why(two.joined, FIRST, [ONE, TWICE], 'inner', 'refuse', 'last'), rows([ONE, TWICE], twice='all')[1]],
      ['Twice 2', [('A', ['5', 'Hire', '0.9', v], []) for v in ('0.4', '0.6')]])
check('example', '2: 4.8', rows([]), (*FIRST[:1], [(key, values, []) for key, values in FIRST[1]], []))
check('example', '2: 4.9', [why(two.joined, FIRST, [(['ci'], [('A', [])]), (['x', 'x'], [])], 'left', 'all', 'last'), rows([(['ci'], [('a', ['1'])])])[1]], ['Names', []])
check('own', '2: 4, absent tables are counted for the place', why(two.joined, FIRST, [one.ABSENT, TWICE], 'inner', 'refuse', 'last'), 'Twice 2')
check('own', '2: 4, two lines without a key', rows([(['ci'], [(_, ['1']), (_, ['2'])])], 'left')[1][2], (_, ['1', 'Tota', _], []))
check('own', '2: 4, a key twice in the first table', len(two.joined((['a'], [('A', ['1']), ('A', ['1'])]), [TWICE], 'inner', 'all', 'last')['lines']), 4)
check('own', '2: 4, `last` passes over a missing value, `first` too', [two.joined((['a'], [('A', [_])]), [(['a'], [('A', [v])]) for v in ('1', '2', _)], 'left', 'refuse', clash)['lines'] for clash in ('last', 'first')],
      [[('A', ['2'], ['a'])], [('A', ['1'], ['a'])]])
check('own', '2: 4, in doubt though the first and the last are alike', two.joined((['a'], [('A', ['1'])]), [(['a'], [('A', [v])]) for v in ('2', '1')], 'left', 'refuse', 'last')['lines'], [('A', ['1'], ['a'])])
check('own', '2: 4, long and large', [why(two.joined, FIRST, [TWICE, TWICE], 'left', 'all', 'last', **{name: n}) for name, n in (('most_tables', 2), ('most_tables', 1), ('most_columns', 2), ('most_columns', 1), ('most_lines', 3), ('most_lines', 2), ('most_joined', 6), ('most_joined', 5))],
      ['accepted', 'Long'] * 3 + ['accepted', 'Large'])

# ================================================================ rule 2, sections 5 to 7

m, cm = 10**9, 10**7
check('example', '2: 5.1 to 5.4', [two.pixel_area(*v) for v in ((30 * m, 0, 0, -30 * m), (0, 10 * m, 10 * m, 0), (6 * m, 8 * m, 8 * m, -6 * m), (cm, 0, 0, cm // 2), (cm, 0, 0, cm // 2 - 1))], [9_000_000, 1_000_000, 1_000_000, 1, 0])
check('example', '2: 5.5', [why(two.pixel_area, *v) for v in ((1, 1, 1, 1), (0, 1, 1, 10**15 + 1))], ['Flat', 'Grid'])
check('own', '2: 5, the limits', two.pixel_area(10**15, -10**15, 10**15, 10**15), 2 * 10**16)

WAYS = ('skip', 'low'), ('skip', 'middle'), ('skip', 'late'), ('skip', 'none'), ('vote', 'middle'), ('vote', 'low')
YEARS = {'6.1': ([6, 8, 8], [8] * 6), '6.2': ([10, 12, 8], [8, 12, 8, _, 12, 8]), '6.3': ([6, _, _], [6, 6, 6, 6, _, _]), '6.4': ([8, _, 6], [6, 8, 6, _, _, 6]),
         '6.5': ([8, 6, 6, 8], [6, 6, 8, _, 6, 6]), '6.6': ([7, 8, 6, 6, 8], [6, 6, 8, _, 6, 6]), '6.7': ([_, _], [_] * 6)}


def voted(years, gaps, tie):
    return two.most_frequent(len(years), [years], gaps, tie)[0]


for name, (years, expected) in YEARS.items():
    check('example', f'2: {name}', [voted(years, *way)[0] for way in WAYS], expected)
check('example', '2: 6.8', [[voted(YEARS[name][0], gaps, 'low')[1:] for gaps in ('skip', 'vote')] for name in ('6.2', '6.3', '6.4', '6.7')],
      [[(1, 3, True)] * 2, [(1, 1, False), (2, 1, False)], [(1, 2, True), (1, 2, True)], [(0, 0, False), (2, 0, False)]])
check('example', '2: 6.9', [voted([13], 'skip', 'low')[0], *(why(two.most_frequent, 1, [[v]], 'skip', 'low') for v in (0, 14)), why(two.most_frequent, 0, [], 'skip', 'low')], [13, 'Code', 'Code', 'Years'])
check('text', '2: 6, three years with `middle`', [voted([a, b, c], 'skip', 'middle')[0] for a in (6, 7) for b in (6, 7) for c in (6, 8)], [6, 6, 6, 7, 6, 6, 7, 7])
check('own', '2: 6, `none` with a vote for missing', voted([_, 6], 'vote', 'none'), (_, 1, 1, True))
check('own', '2: 6, `late` with a vote for missing', voted([6, _], 'vote', 'late'), (_, 1, 1, True))
check('own', '2: 6, the earlier of two years in the middle', voted([6, 8], 'skip', 'middle')[0], 6)
check('own', '2: 6, the last year or the one in the middle voted for no leader', [voted([6, 6, 8, 8, 7], 'skip', 'late')[0], voted([8, 8, 7, 6, 6], 'skip', 'middle')[0]], [8, 8])
check('own', '2: 6, 100 years', [why(two.most_frequent, n, [[6] * n], 'skip', 'low') for n in (100, 101)], ['accepted', 'Years'])

SOIL = [280, _, 300, 310, _, 0], [8, 9, 6, _, _, 11]
check('example', '2: 7', two.soil_on_land(*SOIL, CROPS), {'values': [280, _, _, _, _, 0], 'numbers': [2, 1, 1, 1, 1]})
check('example', '2: 7, no land', two.soil_on_land(*SOIL, []), {'values': [_] * 6, 'numbers': [0, 0, 3, 1, 2]})
check('example', '2: 7, no pixel', two.soil_on_land([], [], CROPS)['numbers'], [0] * 5)
check('example', '2: 7, Land', why(two.soil_on_land, [1], [14], [0]), 'Land')
check('own', '2: 7, order', [why(two.soil_on_land, v, c, land, n) for v, c, land, n in (([1, 1], [14], [0], 1), ([10**12 + 1, 1], [14], [0], 2), ([10**12 + 1], [14], [1], 1), ([10**12 + 1], [_], [1], 1), ([-10**12], [_], [1], 1))],
      ['Long', 'Map', 'Code', 'Value', 'accepted'])

# ================================================================ rule 2, section 8

DATES = [(10, 2_000, 100), (20, 3_000, 20), (30, _, 80), (40, 6_001, 50)]


def green(drop, first, last, end, dates=DATES):
    got = two.greenness(dates, drop, first, last, end)
    return got['mean'], got['k'], got['n']


check('example', '2: 8.1', two.greenness(DATES, [20], 10, 40, 'with'), {'series': [2_000, _, _, 6_001], 'mean': 4_001, 'k': 2, 'n': 4})
check('example', '2: 8.2 to 8.5', [green([20], 10, 40, 'without'), green([], 10, 40, 'with'), green([20], 20, 30, 'with'), green([20], 40, 40, 'with'), green([20], 40, 40, 'without')],
      [(2_000, 1, 3), (3_667, 3, 4), (_, 0, 2), (6_001, 1, 1), (_, 0, 0)])
check('example', '2: 8.4, `without`', green([20], 20, 31, 'without'), (_, 0, 2))
check('example', '2: 8.6', [two.greenness([(1, 5, _)], drop, 0, 2, 'with')['series'] for drop in ([], [20])], [[5], [_]])
check('example', '2: 8.7', green([], 0, 2, 'with', [(1, -1, _), (1, 0, _)])[0], 0)
check('example', '2: 8.8', why(two.greenness, [(1, 10_001, _)], [], 41, 40, 'with'), 'Window')
check('example', '2: 8.9', why(two.greenness, [(1, 10_001, _)], [101], 40, 40, 'with'), 'Value')
check('own', '2: 8, the rest of the order', [why(two.greenness, [(d, 1, w)], drop, 0, 1, 'with', a, b) for d, w, drop, a, b in ((10**6 + 1, 101, [], 1, 1), (10**6, 101, [], 1, 1), (1, 1, [101], 1, 1), (1, 1, [1, 1], 1, 1), (1, 1, [1], 0, 1))],
      ['Day', 'Weight', 'Weight', 'Long', 'Long'])

# ================================================================ rule 2, section 9

def fires(*pixels, Y=21, least=1_000):
    got = two.fire(Y, [(part * 100_000, *rest) for part, *rest in pixels], least)
    return got['mean power'], got['peak'], got['days a year']


rest = (10, 0, 0, 0), (10, 0, 0, 0)
check('example', '2: 9.1', fires((10, 800, 800, 1), *rest), (1_270, 800, 48))
check('example', '2: 9.2', [fires((6, 800, 800, 1), *rest, least=least) for least in (1_000, 0)], [(879, 800, 0), (879, 800, 29)])
check('example', '2: 9.3', fires((5, 800, 800, 1), (5, 800, 800, 1)), (3_810, 800, 48))
check('example', '2: 9.4', fires((10, _, 7, _)), (_, 7, _))
check('example', '2: 9.5', fires((10, _, 7, 0), (5, 21, _, _)), (100, 7, 0))
check('example', '2: 9.6', fires(), (_, _, _))
check('example', '2: 9.7', [two.fire(21, pixels, 0)[name] for pixels in ([(M6, _, 7, 0), (M6 // 2, 21, _, _)], []) for name in ('parts', 'parts with days')], [1_500_000, 1_000_000, 0, 0])
check('example', '2: 9.8', [why(two.fire, 0, [(0, _, _, _)], 0), why(two.fire, 1, [(0, _, _, -1)], 0)], ['Years', 'Part'])
check('text', '2: 9, fire days of 60 years', 21_960, 60 * 366)
check('own', '2: 9, limits', [why(two.fire, 1, [(1, *v)], 0) for v in ((600_000_000, 10_000_000, 21_960), (600_000_001, 0, 0), (0, 10_000_001, 0), (0, 0, 21_961))], ['accepted'] + ['Value'] * 3)
check('own', '2: 9, just below `least`', [fires((1, 0, 0, days), Y=1, least=1_000)[2] for days in (9, 10)], [0, 1_000])

# ================================================================ rule 2, section 10


def wanted(text):
    got = two.intervals(text)
    return [F(c, M6) for c in got['cuts']], got['labels']


for name, text, cuts, labels in (('10.1', '5-10', [5, 10], [0, 1, 0]), ('10.2', '5-10,10-15', [5, 15], [0, 1, 0]), ('10.3', '20-30, 5-10', [5, 10, 20, 30], [0, 1, 0, 1, 0]),
                                 ('10.4', '<5, > 7', [5, 7], [1, 0, 1]), ('10.5', '<5, >3', [], [1]), ('10.6', '-3--1', [-3, -1], [0, 1, 0]), ('10.6', '-3 - -1', [-3, -1], [0, 1, 0]),
                                 ('10.7', '5-10, 6-7, 8-12', [5, 12], [0, 1, 0]), ('10.8', '<5, >5', [], [1])):
    check('example', f'2: {name} {text}', wanted(text), (cuts, labels))
for text, expected in (('7', 'Single 1'), ('5-10, 10-5', 'Order 2'), ('5-5', 'Order 1'), ('', 'Text 1'), ('5-10,', 'Text 2'), ('5\u201310', 'Text 1'), ('7, x', 'Single 1'),
                       ('5 - 1.1234567', 'Text 1'), ('1000000001-5', 'Number 1'), ('-5', 'Single 1')):
    check('example', f'2: 10.9 {text}', why(two.intervals, text), expected)
check('example', '2: 10, the input', wanted('5.5-7.2, >9'), ([F(11, 2), F(36, 5), 9], [0, 1, 0, 1]))
check('own', '2: 10, more texts', [why(two.intervals, text) for text in ('5-\t7', '\t5-7', '5 -7', '- 5-7', '5--7', '5---7', '5-7-9', '+5-7', '.5-7', '5.-7', '1 0-20', '<-5', '< 5-7', '<', '> <5', '\u0665-7', '1000000000.000001', '<1000000000', '<-1000000000.1', '5-7, ,x', '5-7\n', '05-007.10', '0--0')],
      ['Text 1', 'Text 1', 'accepted', 'Text 1', 'Order 1', 'Text 1', 'Text 1', 'Text 1', 'Text 1', 'Text 1', 'Text 1', 'accepted', 'Text 1', 'Text 1', 'Text 1', 'Text 1', 'Number 1', 'accepted', 'Number 1', 'Text 2', 'Text 1', 'accepted', 'Order 1'])
check('own', '2: 10, six digits', two.intervals('0.000001-0.1')['cuts'], [1, 100_000])
check('own', '2: 10, 10,000 characters', [why(two.intervals, '1-2' + ' ' * n) for n in (9_997, 9_998)], ['accepted', 'Long'])
for n in range(MANY):       # one label for each value that is tried
    those = [r.choice([(None, r.randint(0, 9)), (r.randint(0, 9), None), (lambda a: (a, a + r.randint(1, 5)))(r.randint(0, 9))]) for _ in range(r.randint(1, 4))]
    got = two.intervals(','.join(f'<{b}' if a is None else f'>{a}' if b is None else f'{a} - {b}' for a, b in those))
    for x in range(-2, 32):
        x = F(x, 2)
        check('own', '2: 10, value by value', got['labels'][sum(c <= x * M6 for c in got['cuts'])], int(any((a is None or a <= x) and (b is None or x < b) for a, b in those)))
    check('own', '2: 10, no two neighbours alike', any(a == b for a, b in zip(got['labels'], got['labels'][1:])), False)

# ================================================================ rule 2, sections 11 and 12

check('example', '2: 11', [two.dry_curve_number(C) for C in (0, 5_000, 7_500, 10_000, 6_000, 1, 2)], [0, 3_000, 5_625, 10_000, 3_913, 0, 1])
check('example', '2: 11, Number', why(two.dry_curve_number, 10_001), 'Number')
check('own', '2: 11, the only two halves go up', [C for C in range(10_001) if F(7_500 * C, 17_500 - C).denominator == 2], [700, 5_500])
check('own', '2: 11, the only two halves go up', [two.dry_curve_number(C) for C in (700, 5_500)], [313, 3_438])
check('own', '2: 11, below 0 and missing', [why(two.dry_curve_number, -1), two.dry_curve_number(_)], ['Number', _])
check('text', '2: 11, it grows and is never above C', all(two.dry_curve_number(C) <= C and two.dry_curve_number(C) <= two.dry_curve_number(C + 1) for C in range(10_000)), True)
check('text', '2: 11, the water held back is 7/3', {(25_400 / (F(75 * c) / (175 - c)) - 254) / (F(25_400, c) - 254) for c in range(1, 100)}, {F(7, 3)})
check('text', '2: 11, the other formula at 75', round(100 * F(42, 10) * 75 / (10 - F(58, 1000) * 75)), 5_575)
check('example', '2: 12', [two.gradient(T) for T in (0, F(1, 100), 1, 2, F(1, 4 * 10**12), F(1, 4 * 10**12 + 1), F(1, 3))], [0, 100_000, M6, 1_414_214, 1, 0, 577_350])
check('example', '2: 12, Slope', why(two.gradient, 242_000_001), 'Slope')
check('own', '2: 12, limits', [why(two.gradient, T) for T in (F(1, 16 * 10**24), F(1, 16 * 10**24 + 1), -1, 242_000_000, 242_000_000 + F(1, 7), F(2, 32 * 10**24))], ['accepted', 'Slope', 'Slope', 'accepted', 'Slope', 'accepted'])
check('own', '2: 12, at a half and beside it', [two.gradient(F((2 * d - 1)**2 * 10**9 + e, 4 * 10**21)) for d in (1, 2, 577_350, 15_000_000_000) for e in (-1, 0, 1)], [d + e for d in (1, 2, 577_350, 15_000_000_000) for e in (-1, 0, 0)])
check('own', '2: 12, missing', two.gradient(_), _)

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'), ('own', 'worked out by hand, or in another way')):
    good_ones, bad_ones = tally[kind]
    print(f'{good_ones:5} of {good_ones + bad_ones} checks agree: {name}')
sys.exit(any(v for _good, v in tally.values()))
