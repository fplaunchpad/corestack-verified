"""The examples of the rule and others for ties, both sides of the limits and every reason: examples.py PROGRAM. They are run and not proved.
Each is a line and the line that is expected, worked out by hand from the words of the rule. model.py has to agree with each."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import answer, merge, outline, pixels, places, records, remain, repair, say, text
E = []
def put(name, q, want): E.append((name, q if isinstance(q, str) else say(q), want if isinstance(want, str) else say(want)))
K, HA, T, M, E15 = 100_000_000, 10 ** 8, 10 ** 12, 10 ** 10, 10 ** 15  # mm in a degree, cm2 in a hectare, a thousandth of a degree, a metre, a degree
def box(a, b, c, d): return [(a, b), (c, b), (c, d), (a, d)]
def up(u, *rings): return [[(round(x * u), round(y * u)) for x, y in r] for r in rings]  # one part
def one(u, *l): return [up(u, box(*l))]

# {1 Section 2}  outline, then area, lost and added for each way, in ha, and whether they are the same.
A = [(0, 0), (2, 2), (2, 0), (0, 2)]; S = box(0, 0, 2, 2)
shapes = {'2.1': ([up(T, S)], (4, 0, 0), (4, 0, 0), (4, 0, 0), 1), '2.2': ([up(T, A)], (2, 0, 0), (2, 0, 0), (1, 1, 0), 0), '2.3': ([up(T, A[::-1])], (2, 0, 0), (2, 0, 0), (1, 1, 0), 0),
 '2.4': ([up(T, [(0, 0), (0, 4), (3, 1), (3, 3)])], (5, 0, 0), (5, 0, 0), (4, 1, 0), 0), '2.5': ([up(T, S + S)], (0, 0, 0), (4, 0, 4), (4, 0, 4), 0),
 '2.6': ([up(T, [(0, 0), (4, 0), (4, 4), (1, 4), (1, 1), (3, 1), (3, 3), (0, 3)])], (11, 0, 0), (15, 0, 4), (15, 0, 4), 0), '2.7': ([up(T, box(0, 0, 4, 4), box(3, 1, 6, 2))], (17, 0, 0), (15, 2, 0), (15, 2, 0), 0),
 '2.8': ([up(T, box(0, 0, 2, 2)), up(T, box(1, 0, 3, 2))], (6, 0, 0), (6, 0, 0), (6, 0, 0), 1), '2.9': ([up(T, box(0, 0, 2, 2), box(1, 0, 3, 2)), up(T, box(2, 0, 4, 2))], (6, 0, 0), (6, 0, 0), (4, 2, 0), 0),
 '2.10': ([up(T, box(0, 0, 2, 2)), up(T, box(2, 0, 4, 2))], (8, 0, 0), (8, 0, 0), (8, 0, 0), 1), '2.11': ([], (0, 0, 0), (0, 0, 0), (0, 0, 0), 1), '2.11, two corners': ([up(T, [(0, 0), (2, 2)])], (0, 0, 0), (0, 0, 0), (0, 0, 0), 1)}
WAYS = ('odd', 'round', 'side')
for name, (o, *figures, same) in shapes.items():
    for fill, f in zip(WAYS, figures): put(f'{name}, {fill}', repair(fill, K, K, o, []), [0, *(v * HA for v in f), same])
# On which side the half lies that `side` keeps.
def at(o, points, *want): 
    for fill, w in zip(WAYS, want): q = repair(fill, K, K, o, [(round(x * T), round(y * T)) for x, y in points]); f = shapes[next(k for k, v in shapes.items() if v[0] is o)]; put(f'points, {fill}, {points}', q, [0, *(v * HA for v in f[1 + WAYS.index(fill)]), f[4], *w])
at(shapes['2.2'][0], [(1.5, 1), (.5, 1)], (1, 1), (1, 1), (1, 0)); at(shapes['2.3'][0], [(1.5, 1), (.5, 1)], (1, 1), (1, 1), (0, 1)); at(shapes['2.4'][0], [(.5, 2), (2.9, 2)], (1, 1), (1, 1), (1, 0))
at(shapes['2.1'][0], [(0, 1), (1, 0), (2, 1), (1, 2), (0, 0), (2, 2)], *[(1, 1, 0, 0, 1, 0)] * 3); at(shapes['2.10'][0], [(2, 1)], *[(1,)] * 3); at(shapes['2.6'][0], [(2, 2)], (0,), (1,), (1,)); at(shapes['2.9'][0], [(2.5, 1), (3.5, 1), (.5, 1)], (1, 1, 1), (1, 1, 1), (0, 1, 1))
put('2.13, scale', repair('odd', 0, K, [up(1, [(0, 60 * E15 + T)])], []), '21'); put('2.13, corner', repair('odd', K, K, [up(1, [(0, 60 * E15 + T)])], [(0, 60 * E15 + T)]), '22'); put('2.13, point', repair('odd', K, K, [up(1, S)], [(0, 60 * E15 + T)]), '23')
put('part without a ring', repair('side', K, K, [[], [[]]], [(0, 0)]), '0 0 0 0 1 0'); put('hole outside a ring that is not wound', repair('odd', K, K, [up(T, [], S)], [(T, T)]), [0, 4 * HA, 0, 0, 0, 1]); put('the same, round', repair('round', K, K, [up(T, [], S)], [(T, T)]), [0, 0, 4 * HA, 0, 0, 0])
put('a hole that goes round as its ring does', repair('side', K, K, [up(T, box(0, 0, 4, 4), box(1, 1, 2, 2))], [(1.5 * T // 1, 1.5 * T // 1)] and [(3 * T // 2, 3 * T // 2)]), [0, 15 * HA, 0, 0, 1, 0])
# A half goes up: 1 cm by 1 cm is 10^5 by 10^5 ... units with these scales, so a triangle with these sides is half a cm2, and a little less is 0.
cm = E15 // K * 10; put('half a cm2', repair('odd', K, K, [up(cm, [(0, 0), (1, 0), (0, 1)])], []), '0 1 0 0 1'); put('one unit less', repair('odd', K, K, [up(1, [(0, 0), (cm, 0), (0, cm - 1)])], []), '0 0 0 0 1'); put('one and a half', repair('odd', K, K, [up(cm, [(0, 0), (3, 0), (0, 1)])], []), '0 2 0 0 1')
put('scales', repair('odd', 120_000_000, 1, one(E15, 0, 0, 1, 1), []), [0, 1_200_000, 0, 0, 1]); put('scale too large', repair('odd', 120_000_001, 1, [], []), '21'); put('ky 0', repair('odd', 1, 0, [], []), '21')
whole = [up(E15, box(-180, -60, 180, 60))]; put('the whole range', repair('side', K, K, whole, [(-180 * E15, -60 * E15), (180 * E15, 60 * E15)]), [0, 360 * 120 * K * K // 100, 0, 0, 1, 1, 0])
for i, c in enumerate(((180 * E15 + 1, 0), (-180 * E15 - 1, 0), (0, 60 * E15 + 1), (0, -60 * E15 - 1))): put(f'out of range {i}', repair('odd', K, K, [[S, [(1, 1), c]]], [c]), '22'); put(f'point out of range {i}', repair('odd', K, K, [], [(0, 0), c]), '23')
# Points where a hole decides: a hole across the side of its ring, and one of two holes, of which the first goes round the other way.
at(shapes['2.7'][0], [(3.5, 1.5), (5, 1.5), (1, 1)], (0, 1, 1), (0, 0, 1), (0, 0, 1))
for fill in WAYS: put(f'two holes, {fill}', repair(fill, K, K, [up(T, box(0, 0, 4, 4), box(1, 1, 2, 2)[::-1], box(2.5, 1, 3.5, 2))], [(3 * T // 2, 3 * T // 2), (3 * T, 3 * T // 2), (T // 2, T // 2)]), [0, 14 * HA, 0, 0, 1, 0, 0, 1])
put('kx 1 and the largest ky', repair('odd', 1, 120_000_000, one(E15, 0, 0, 1, 1), []), [0, 1_200_000, 0, 0, 1]); put('ky too large', repair('odd', 1, 120_000_001, [], []), '21')

# {1 Section 3}
def left(source, l, least=400): return remain(source, least * HA, [(d and d * HA if d is None or d else d, s if not s else s * HA) for d, s in l])
def told(numbers, *l): return [0, len(numbers), *numbers, *(v for r, a in l for v in ([r, 0] if a is None else [r, 1, a * HA]))]
N = None
for source, numbers, l in (('column', [2, 3], [(4, 400), (0, 401), (0, 401)]), ('each', [2, 3], [(4, 400), (0, 401), (0, 401)]), ('drawn', [1, 2], [(0, 500), (0, 500), (4, 390)])): put(f'3.1, {source}', left(source, [(500, 400), (500, 401), (390, 401)]), told(numbers, *l))
for source, numbers, l in (('column', [1], [(0, 500), (3, N)]), ('each', [1, 2], [(0, 500), (0, 500)]), ('drawn', [1, 2], [(0, 500), (0, 500)])): put(f'3.2, {source}', left(source, [(500, 500), (500, N)]), told(numbers, *l))
for source in ('column', 'each', 'drawn'): put(f'3.3, {source}', left(source, [(500, N), (300, N)]), told([1], (0, 500), (4, 300))); put(f'3.4, {source}', left(source, [(N, 900), (500, N)]), told([2], (1, N), (0, 500))); put(f'3.6, {source}', left(source, []), '0 0')
for source, numbers, a in (('column', [], (4, 0)), ('each', [], (4, 0)), ('drawn', [2], (0, 500))): put(f'3.5, {source}', left(source, [(0, 900), (500, 0)]), told(numbers, (2, N), a))
put('a stored area of a shape without area is no column', left('column', [(0, 900), (500, N)]), told([2], (2, N), (0, 500)))
put('3.7, least', remain('column', -1, [(-1, N)]), '31'); put('3.7, one more', remain('each', 400 * HA, [(400 * HA + 1, N), (400 * HA, N)]), [0, 1, 1, 0, 1, 400 * HA + 1, 4, 1, 400 * HA]); put('3.7, stored', remain('drawn', 0, [(1, 10 ** 17), (1, 10 ** 17 + 1)]), '32')
put('the largest', remain('column', 10 ** 17, [(10 ** 17, 10 ** 17)]), [0, 0, 4, 1, 10 ** 17]); put('least too large', remain('column', 10 ** 17 + 1, []), '31'); put('drawn below 0', remain('drawn', 0, [(1, 1), (-1, N)]), '32'); put('least 0', remain('each', 0, [(1, N), (1, 0), (1, 1)]), '0 2 1 3 0 1 1 4 1 0 0 1 1')
put('3 has no other source', '3 3 0 0', '2')

# {1 Section 4}  Positions in metres. A second map beside the first one: the same rows, or none.
ROWS = [[1, 2], [3, 4], [5, 6]]; G = lambda rows=ROWS: (0, 90 * M, 30 * M, 30 * M, rows); NONE = (0, 0, 1, 1, [])
def body(take, o, area, rows=ROWS, small=900, grow=15): return pixels(take, K, K, area * 10_000, grow * 1000, small * 10_000, o, G(rows), NONE)
def map_(best, taken, known): return [0, *([0] if best is None else [1, best]), taken, known, 0, 0, 0]
H = [up(M, box(0, 0, 60, 60), box(10, 10, 20, 20))]
for name, o, area, small, centre, touched in (('4.1', one(M, 0, 0, 10, 89), 890, 900, (5, 3, 3), (5, 3, 3)), ('4.2', one(M, 0, 0, 10, 90), 900, 900, (N, 0, 0), (5, 3, 3)), ('4.3', one(M, 30, 0, 40, 30), 300, 900, (6, 2, 2), (6, 1, 1)), ('4.4', one(M, 31, 0, 40, 30), 270, 900, (6, 1, 1), (6, 1, 1)),
    ('4.5', H, 3500, 900, (6, 3, 3), (6, 4, 4)), ('4.6', H, 3500, 3501, (6, 6, 6), (6, 4, 4)), ('4.7', [up(M, [(15, 0)])], 0, 900, (5, 1, 1), (N, 0, 0)), ('4.8', one(M, 100, 0, 110, 10), 100, 900, (N, 0, 0), (N, 0, 0))):
    put(f'{name}, centre', body('centre', o, area, small=small), map_(*centre)); put(f'{name}, touched', body('touched', o, area, small=small), map_(*touched))
put('4.9', body('centre', one(M, 0, 0, 60, 30), 1800, [[1, 2], [3, 4], [5, N]]), map_(5, 2, 1)); put('4.9, both', body('centre', one(M, 0, 0, 60, 30), 1800, [[1, 2], [3, 4], [N, N]]), map_(N, 2, 0))
put('4.10, area', pixels('centre', K, K, -1, -1, 0, [], NONE, NONE), '42'); put('4.10, margin', pixels('centre', K, K, 0, -1, 0, [], (0, 0, 0, 1, []), NONE), '44'); put('4.10, map', pixels('centre', K, K, 0, 0, 0, [], (0, 0, 1, 1, [[1, 2], [E15 + 1]]), NONE), '46')
put('corner before margin', pixels('centre', K, K, 0, -1, 0, [up(1, [(0, 61 * E15)])], NONE, NONE), '43'); put('area before corner', pixels('centre', K, K, 10 ** 17 + 1, 0, 0, [up(1, [(0, 61 * E15)])], NONE, NONE), '42'); put('scale before area', pixels('centre', 0, K, -1, 0, 0, [], NONE, NONE), '41')
put('grid before map', pixels('centre', K, K, 0, 0, 0, [], NONE, (0, 0, 1, E15 + 1, [[1], []])), '45'); put('a hole of 20 m with a margin of 15', body('centre', [up(M, box(0, 0, 60, 90), box(5, 65, 25, 85))], 5000, small=5001), map_(6, 6, 6)); put('without the margin', body('centre', [up(M, box(0, 0, 60, 90), box(5, 65, 25, 85))], 5000, small=5000), map_(6, 5, 5))
# Each part of the second map is looked at too, and has its own answer.
two = lambda m, n, o=one(M, 0, 0, 60, 90), **k: pixels('centre', K, K, 10 ** 8, k.get('grow', 0), k.get('small', 0), o, m, n)
put('two maps', two(G(), G([[7, N], [8, -9]])), '0 1 6 6 6 1 8 4 3'); put('values below 0', two(G([[-5, -7]]), G([[N, -E15]])), [0, 1, -5, 2, 2, 1, -E15, 2, 1]); put('0 and missing', two(G([[-5, 0], [N, N]]), G([[0, N]])), '0 1 0 4 2 1 0 2 1')
for i in range(2):
    pair = lambda m: two(*([m, NONE] if i == 0 else [NONE, m]))
    for name, m, want in (('x0', (180 * E15 + 1, 0, 1, 1, []), 45), ('y0', (0, -60 * E15 - 1, 1, 1, []), 45), ('dx', (0, 0, 0, 1, []), 45), ('dy', (0, 0, 1, 0, []), 45), ('dx large', (0, 0, E15 + 1, 1, []), 45), ('uneven', (0, 0, 1, 1, [[1], [1], [1, 1]]), 46), ('uneven, empty', (0, 0, 1, 1, [[], [N]]), 46), ('value', (0, 0, 1, 1, [[N], [E15 + 1]]), 47), ('value low', (0, 0, 1, 1, [[-E15 - 1]]), 47)): put(f'map {i + 1}, {name}', pair(m), str(want))
    put(f'map {i + 1}, at the limits', pair((-180 * E15, 60 * E15, E15, E15, [[], []])), '0 0 0 0 0 0 0')
put('grow at its limit', two(NONE, NONE, grow=10 ** 6, small=10 ** 17), '0 0 0 0 0 0 0'); put('grow too large', two(NONE, NONE, grow=10 ** 6 + 1), '44'); put('small too large', two(NONE, NONE, small=10 ** 17 + 1), '44')
# Exactly on the margin and one unit beyond it: 15 m are 15 x 10^10 units. The nearest edge is upright, then a corner at 9 m and 12 m.
far = lambda d: pixels('centre', K, K, 0, 15000, 1, [up(1, [(45 * M + 15 * M + d, 0), (45 * M + 15 * M + d, 90 * M)])], G(), NONE); put('15 m from an edge', far(0), map_(6, 3, 3)); put('one unit more', far(1), map_(N, 0, 0))
cor = lambda d: pixels('centre', K, K, 0, 15000, 1, [up(1, [(45 * M + 9 * M + d, 15 * M - 12 * M)])], G(), NONE); put('15 m from a corner', cor(0), map_(6, 1, 1)); put('one unit more from a corner', cor(1), map_(N, 0, 0))
put('an edge between two equal corners in a pixel', body('touched', [up(M, [(45, 45), (45, 45)])], 0), map_(4, 1, 1)); put('an edge along a side', body('touched', [up(M, [(30, 0), (30, 90)])], 0), map_(N, 0, 0)); put('an edge through a corner only', body('touched', [up(M, [(0, 30), (30, 60)])], 0), map_(3, 1, 1))
put('the largest value', two(G([[E15, 1]]), G([[1, E15]])), [0, 1, E15, 2, 2, 1, E15, 2, 2])
# An edge that ends on a side of a pixel does not enter the pixel behind it.
for name, l, v in (('west', [(30, 45), (60, 50)], 4), ('east', [(0, 45), (30, 50)], 3), ('south and north', [(10, 30), (15, 60)], 3), ('the first row', [(10, 60), (15, 90)], 1)): put(f'an edge that ends on a side, {name}', body('touched', [up(M, l)], 0), map_(v, 1, 1))
# With a degree of half the length to the north, 30 m of latitude are 15 m.
half = lambda d: pixels('centre', K, K // 2, 0, 15000, 1, [up(1, [(45 * M, 15 * M - 30 * M - d)])], G(), NONE); put('another scale to the north', half(0), map_(6, 1, 1)); put('another scale to the north, one unit more', half(1), map_(N, 0, 0))

# {1 Section 5}
W = [('12_100', one(T, 0, 0, 10, 10)), ('12_101', one(T, 10, 0, 20, 10))]; bodies = [one(T, 8, 4, 12, 6), one(T, 2, 2, 3, 3), one(T, 4, 10, 6, 12), one(T, 20, 10, 22, 12), one(T, 30, 0, 31, 1)]
def ids(*l): return [0, *(v for s, n in l for v in (*text(s), n, 0))]
put('5.1 to 5.5, touch', places('touch', bodies, W, N), ids(('12_100_12_101_0', 2), ('12_100_1', 1), ('12_100_2', 1), ('12_101_3', 1), ('_4', 0))); put('5.1 to 5.5, area', places('area', bodies, W, N), ids(('12_100_12_101_0', 2), ('12_100_1', 1), ('_2', 0), ('_3', 0), ('_4', 0)))
def names(n, blank, *l, listed): return [1, n, blank, len(l), *text(', '.join(l) if l else N), *text(listed)]
sq = one(T, 0, 0, 10, 10); b = [one(T, 2, 2, 3, 3)]
put('5.6', places('area', b, [], [(n, sq) for n in ('Tara', 'Asha', 'Asha', N, 'Do"b')]), [0, *text('_0'), 0, *names(5, 1, 'Asha', 'Do"b', 'Tara', listed='["Asha","Do\\"b","Tara"]')])
put('5.7, no name', places('touch', b, [], [(N, sq)]), [0, *text('_0'), 0, *names(1, 1, listed='[]')]); put('5.7, empty', places('touch', b, [], []), [0, *text('_0'), 0, *names(0, 0, listed='[]')]); put('5.7, absent', places('touch', b, [], N), [0, *text('_0'), 0, 0])
for how, hole, meets in (('touch', (3, 3, 6, 6), 0), ('area', (3, 3, 6, 6), 0), ('touch', (4, 4, 5, 5), 1), ('area', (4, 4, 5, 5), 0)): put(f'5.8, {how}, {hole}', places(how, [one(T, 4, 4, 5, 5)], [('w', [up(T, box(0, 0, 10, 10), box(*hole))])], N), ids(('w_0', 1) if meets else ('_0', 0)))
put('5.9, touch', places('touch', [[up(T, [(10, 5)])]], W, N), ids(('12_100_12_101_0', 2))); put('5.9, area', places('area', [[up(T, [(10, 5)])]], W, N), ids(('_0', 0))); put('5.10', places('touch', [[up(1, [(0, 60 * E15 + T)])]], [(N, [])], N), '51'); put('no text', places('touch', [], [('a', []), (N, [])], N), '52')
put('5, an outline inside', places('touch', [sq], [('in', one(T, 4, 4, 5, 5))], N), ids(('in_0', 1))); put('5, a corner in an edge', places('touch', [[up(T, [(0, 5), (-1, 6), (-1, 4)])]], W, N), ids(('12_100_0', 1))); put('5, edges that cross and no corner within', places('area', [one(T, -1, 4, 11, 6)], W[:1], N), ids(('12_100_0', 1)))
put('5, the same outline twice in one is none', places('area', [sq], [('w', [up(T, box(0, 0, 10, 10), box(0, 0, 10, 10))])], N), ids(('_0', 0)))
for size, want in ((10_000, N), (10_001, 50)):
    for i in range(2): n = ('\u20ac' * size, sq); q = places('touch', b, [n] if i == 0 else [], [n] if i else N); put(f'a text of {size}, {i}', q, str(want) if want else [0, *text(n[0] + '_0' if i == 0 else '_0'), 1 - i, *([0] if i == 0 else names(1, 0, n[0], listed=f'["{n[0]}"]'))])
signs = [(chr(c), sq) for c in range(35)] + [('\\', sq), ('\x7f', sq), ('\u2028', sq)]; quoted = ''.join({8: '\\b', 9: '\\t', 10: '\\n', 12: '\\f', 13: '\\r', 34: '\\"'}.get(c, '\\u00%02x' % c if c < 32 else chr(c)) + '","' for c in range(35)) + '\\\\","\x7f","\u2028'
put('each sign below 35, in order', places('touch', b, [], signs[::-1]), [0, *text('_0'), 0, *names(38, 0, *(n for n, _ in signs), listed=f'["{quoted}"]')])
put('order', places('touch', b, [], [(n, sq) for n in ('b', 'ab', 'a', '', '\U0001F600', '\uffff', 'B', 'a')]), [0, *text('_0'), 0, *names(8, 0, '', 'B', 'a', 'ab', 'b', '\uffff', '\U0001F600', listed='["","B","a","ab","b","\uffff","\U0001F600"]')])
put('an empty text of a watershed', places('touch', b, [('', sq), ('', sq)], N), ids(('__0', 2))); put('eleven bodies', places('touch', [[]] * 11, W, N), ids(*((f'_{i}', 0) for i in range(11))))
for c, good in ((-1, 0), (0, 1), (55295, 1), (55296, 0), (57343, 0), (57344, 1), (1_114_111, 1), (1_114_112, 0)): put(f'character {c}', [5, 0, 1, 0, 1, 1, c, 0, -1], [0, 2, 95, 48, 0, 0] if good else '2')
put('5, edges that cross and no corner within, touch', places('touch', [one(T, -1, 4, 11, 6)], W[:1], N), ids(('12_100_0', 1)))
# Two edges whose boxes overlap: the line of one parts the ends of the other, and the edges do not meet. Then two that go side by side.
for name, k, l in (('one line', [(0, 0), (20, 20)], [(30, 0), (19, 60)]), ('side by side', [(0, 0), (20, 20)], [(3, 0), (23, 20)])):
    for i, (a, b_) in enumerate(((k, l), (l, k))): put(f'5, boxes only, {name}, {i}', places('touch', [[up(T, a)]], [('w', [up(T, b_)])], N), ids(('_0', 0)))
put('5, a corner beyond the end of a side', places('touch', [one(T, 10, 12, 12, 14), one(T, 22, 10, 24, 12)], W, N), ids(('_0', 0), ('_1', 0))); put('5, 124 bodies', places('touch', [[]] * 124, W, N), ids(*((f'_{i}', 0) for i in range(124))))
bad_land = [up(1, [(0, 61 * E15)])]; put('5, corner of a watershed', places('touch', [], [('a', sq), ('b', bad_land)], N), '51'); put('5, corner of a village', places('touch', [], [], [('a', sq), ('b', bad_land)]), '51')

# {1 Section 6}
B1, B2 = one(M, 0, 0, 10, 10), one(M, 60, 0, 100, 50); R = 90_000
def census(points, noarea='zero', keep='closest', reach=R, waters=((B1, 100), (B2, 2000)), columns=(), names_=(), own=((), ()), theirs=None): return records(noarea, keep, reach, columns, names_, [(o, s, v) for (o, s), v in zip(waters, own)], [(round(x * M), round(y * M), K, K, s, () if theirs is None else theirs[i]) for i, (x, y, s) in enumerate(points)])
def kept(chosen, keeps, *tail): return [0, len(chosen), *chosen, len(keeps), *keeps, *(tail or (0,))]
put('6.1, 1,050', census([(100, 5, 1050)]), kept([1], [1, 0])); put('6.1, 1,051', census([(100, 5, 1051)]), kept([2], [0, 1])); put('6.2', census([(100.001, 5, 1050), (200, 5, 5)]), kept([2, 0], [0, 1]))
for noarea, first in (('zero', 1), ('only', 0)): put(f'6.3, {noarea}', census([(30, 5, N), (150, 5, N)], noarea), kept([first, 2], [first, 2]))
put('6.4, closest', census([(30, 5, 3000), (30, 5, 1900)]), kept([2, 2], [0, 2])); put('6.4, first', census([(30, 5, 3000), (30, 5, 1900)], keep='first'), kept([2, 2], [0, 1])); put('6.5', census([(30, 5, 2100), (30, 5, 1900)]), kept([2, 2], [0, 1]))
put('6.6, only', census([(150, 5, N), (150, 5, 9000)], 'only'), kept([2, 2], [0, 2])); put('6.6, zero', census([(150, 5, N), (150, 5, 9000)]), kept([2, 2], [0, 1])); put('6.6, only and first', census([(150, 5, N), (150, 5, 9000)], 'only', 'first'), kept([2, 2], [0, 1]))
for depth, got in ((N, '3'), ('5', '5')): put(f'6.7, {depth}', census([(150, 5, 2000)], columns=['name', 'depth'], names_=['depth', 'uid', 'owner'], own=(['x', '1'], ['Kere', '3']), theirs=[[depth, '77', 'Asha']]), kept([2], [0, 1], 3, *(v for s in ('name', 'depth', 'owner', 'x', '1', N, 'Kere', got, 'Asha') for v in text(s))))
put('uid of the bodies', census([(150, 5, 2000)], columns=['uid'], names_=['uid'], own=(['a'], [N]), theirs=[['77']]), kept([2], [0, 1], 1, *text('uid'), *text('a'), *text(N))); put('an empty value is known', census([(150, 5, 2000)], columns=['a'], names_=['a'], own=(['a'], ['b']), theirs=[['']]), kept([2], [0, 1], 1, *text('a'), *text('a'), *text('')))
put('6.8, reach', records('zero', 'closest', -1, [], [], [], [(0, 0, 0, K, N, [])]), '61'); put('6.8, area', records('zero', 'closest', 0, ['depth', 'depth'], [], [(B1, -1, [N, N])], []), '65')
out = [up(1, [(0, 61 * E15)])]; w = lambda o=B1, s=1, v=(): (o, s, v); p = lambda x=0, y=0, kx=K, s=1, v=(): (x, y, kx, K, s, v)
for name, a, want in (('scale and corner', (0, [], [], [w(out)], [p(kx=0)]), 62), ('corner and position', (0, [], [], [w(out)], [p(y=61 * E15)]), 63), ('position and size', (0, [], [], [w(s=-1)], [p(y=61 * E15)]), 64), ('size of a point and names', (0, ['a', 'a'], [], [], [p(), p(s=10 ** 13 + 1)]), 65), ('names and fields', (0, [], ['uid', 'b', 'uid'], [], [p()]), 66),
    ('a body with too few', (0, ['a'], [], [w()], []), 67), ('a point with too many', (0, [], [], [], [p(v=['x'])]), 67), ('reach', (10 ** 7 + 1, [], [], [], []), 61), ('names of the bodies', (0, ['a', 'b', 'a'], [], [], []), 66)): put(f'6, {name}', records('only', 'first', *a), str(want))
put('6, sizes at the limits', records('only', 'closest', 10 ** 7, [], [], [w(s=10 ** 13), w(s=0)], [p(s=10 ** 13), p(s=0)]), kept([1, 2], [1, 2])); put('6, a size of 0 is known', census([(30, 5, 0), (30, 5, N)], 'only'), kept([1, 0], [1, 0]))
cols = [str(i) for i in range(1001)]; put('1,000 columns', records('only', 'first', 0, cols[:1000], cols[1:], [], []), [0, 0, 0, 1001, *(v for s in cols for v in text(s))]); put('1,001 columns', records('only', 'first', 0, cols, [], [], []), '60'); put('1,001 columns of the census', records('only', 'first', 0, [], cols, [], []), '60')
for d in (0, 1): put(f'one unit, {d}', records('zero', 'first', 90_000, [], [], [(B1, 1, [])], [(100 * M + d, 5 * M, K, K, 1, [])]), kept([1 - d], [1 - d]))
put('6, beyond the end of a side', census([(10, 30, 5), (30, 10, 5), (10, 10, 5)], reach=0), kept([0, 0, 1], [3, 0]))
for d in (0, 1):
    for name, x, y, kx, ky in (('north', 0, 20 * M + d, K, K // 2), ('east', 20 * M + d, 0, K // 2, K)): put(f'6, another scale to the {name}, {d}', records('zero', 'first', 10_000, [], [], [([[[(0, 0)]]], 1, [])], [(x, y, kx, ky, 1, [])]), kept([1 - d], [1 - d]))

# {1 Section 7}
sq2 = lambda x, y: one(T, x, y, x + 2, y + 2); L, P = [sq2(0, 0), sq2(3, 0), sq2(10, 0)], [sq2(1, 1), sq2(2, 1), sq2(20, 0)]
def lines(l, shared, L=L, P=P): return [0, len(l), *(v for b, p in l for v in (len(b), *b, len(p), *p, *outline([q for i in b for q in L[i - 1]] + [q for i in p for q in P[i - 1]]))), len(shared), *shared]
put('7.1', merge('touch', 'groups', L, P), lines([([1, 2], [1, 2]), ([3], []), ([], [3])], [])); put('7.2', merge('touch', 'each', L, P), lines([([1], [1, 2]), ([2], [1, 2]), ([3], []), ([], [3])], [1, 2]))
for join in ('groups', 'each'): put(f'7.3, {join}', merge('area', join, L, P), lines([([1], [1]), ([2], [2]), ([3], []), ([], [3])], [])); put(f'7.5, no body, {join}', merge('touch', join, [], P), lines([([], [1]), ([], [2]), ([], [3])], [])); put(f'7.5, no pond, {join}', merge('touch', join, L, []), lines([([1], []), ([2], []), ([3], [])], [])); put(f'7.5, neither, {join}', merge('touch', join, [], []), '0 0 0'); put(f'7.6, {join}', merge('touch', join, [L[0], L[0]], []), lines([([1], []), ([2], [])], [], [L[0], L[0]]))
put('7.4', repair('odd', K, K, L[0] + P[0], []), [0, 7 * HA, 0, 0, 1]); chain = [sq2(6, 0), sq2(0, 0), sq2(3, 0)], [sq2(1.5, 0), sq2(4.5, 0)]; put('7.7', merge('area', 'groups', *chain), lines([([1, 2, 3], [1, 2])], [], *chain)); put('7.7, each', merge('area', 'each', *chain), lines([([1], [2]), ([2], [1]), ([3], [1, 2])], [1, 2], *chain))
put('7, corner of a pond', merge('touch', 'each', [[]], [[], out]), '71'); put('7, corner of a body', merge('touch', 'each', [out], []), '71')

# {1 More of each}
# A ring in a hole is land again, in all three questions that ask whether a point is in an outline.
nest = [up(M, box(0, 0, 60, 90), box(5, 5, 55, 85), box(10, 10, 50, 80))]; put('a ring in a hole, pixels', body('centre', nest, 5000), map_(6, 6, 6)); put('a ring in a hole, points', repair('odd', K, K, nest, [(30 * M, 45 * M), (7 * M, 45 * M), (2 * M, 45 * M)]), [0, 42_000_000, 0, 0, 0, 1, 0, 1])
put('a ring in a hole, a point of the census', records('zero', 'first', 0, [], [], [(nest, 1, [])], [(30 * M, 45 * M, K, K, 1, []), (7 * M, 45 * M, K, K, 1, [])]), kept([1, 0], [1]))
# Of an outline with parts only the second, or a second ring, is where the other outline is, and no edges meet.
apart = [up(T, box(30, 0, 31, 1)), up(T, box(4, 4, 5, 5))]; put('5, only the second part is within', places('touch', [apart, sq], [('w', sq), ('v', apart)], N), ids(('w_v_0', 2), ('w_v_1', 2)))
put('7, only the second part is within', merge('touch', 'each', [sq], [apart]), lines([([1], [1])], [], [sq], [apart]))
# A pond that three bodies meet, and a chain whose pairs come in the wrong order.
three = [one(T, 0, 0, 1, 1), one(T, 2, 0, 3, 1), one(T, 4, 0, 5, 1)], [one(T, 0, 0, 5, 1)]; put('7, a pond in three lines', merge('area', 'each', *three), lines([([1], [1]), ([2], [1]), ([3], [1])], [1], *three))
row = [one(T, 4 * k, 0, 4 * k + 2, 1) for k in range(12)], [one(T, 4 * k + 1, 0, 4 * k + 5, 1) for k in range(11)]; row = [row[0][0], *row[0][:0:-1]], row[1]; put('7, a long chain', merge('area', 'groups', *row), lines([(range(1, 13), range(1, 12))], [], *row))
for i, m in enumerate((lambda m: two(m, NONE), lambda m: two(NONE, m))): put(f'map {i + 1}, the second row without a pixel', m((0, 0, 1, 1, [[N], []])), '46'); put(f'map {i + 1}, a row without a pixel between others', m((0, 0, 1, 1, [[N], [], [N]])), '46')
put('6, in a large body and far from its edges', records('zero', 'first', 90_000, [], [], [(one(M, 0, 0, 1000, 1000), 1, [])], [(500 * M, 500 * M, K, K, 1, [])]), kept([1], [1]))
put('2, a hole that goes round nothing', repair('side', K, K, [up(T, box(0, 0, 4, 4), [(1, 1), (3, 3), (3, 1), (1, 3)])], [(1_200 * 10 ** 9, 2 * T), (2_800 * 10 ** 9, 2 * T)]), [0, 15 * HA, 0, HA, 0, 1, 0])


# {1 The ends of each range}  For each number of the rule that has a range: the least, the next, the one before the largest and the largest, and each power
# of ten between them with its neighbours, in a question whose answer depends on it. What is wanted is worked out by a short line from the words of the rule.
def ends(low, high): return sorted({v for w in [low, high, *(s * 10 ** k for k in range(19) for s in (1, -1))] for v in (w - 1, w, w + 1) if low <= v <= high})
DEGREES = (('x', 180, lambda v, w: (v, w)), ('y', 60, lambda v, w: (w, v)))
def dot(x, y): return [[[(x, y)]]]  # one corner, which belongs to its outline and is in none
def on(yes): return kept([int(yes)], [int(yes)])
BIG = 120_000_000
for v in ends(1, BIG):  # a square of one degree has an area of kx . ky / 100
    for kx, ky in ((v, 100), (100, v)): put(f'2, a square of a degree, {kx}, {ky}', repair('odd', kx, ky, one(E15, 0, 0, 1, 1), []), [0, v, 0, 0, 1])
    # One mm to the east or to the north is 10^15 / v units, and what is more is too far.
    d = E15 // v
    for i, far_ in enumerate((d, d + 1)):
        for name, x, y, kx, ky in (('kx', far_, 0, v, 1), ('ky', 0, far_, 1, v)):
            put(f'4, {name} {v}, {i}', pixels('centre', kx, ky, 0, 1, 1, dot(x + 1, y - 1), (0, 0, 2, 2, [[7]]), NONE), map_(7, 1, 1) if i == 0 else map_(N, 0, 0)); put(f'6, {name} {v}, {i}', records('zero', 'first', 1, [], [], [(dot(0, 0), 1, [])], [(x, y, kx, ky, 1, [])]), on(i == 0))
for name, top, at_ in DEGREES:
    for v in ends(-top * E15, top * E15):
        c = min(v, top * E15 - 1); o = [[[at_(c, 0), at_(c + 1, 0), at_(c + 1, 1), at_(c, 1)]]]  # one unit wide: its west and its south side are in
        put(f'2, {name} {v}', repair('odd', K, K, o, [at_(c, 0), at_(c + 1, 0)]), [0, 0, 0, 0, 1, 1, 0]); near = v - 1 if v == top * E15 else v + 1
        put(f'4, {name} of a corner {v}', pixels('centre', K, K, 0, 1, 1, dot(*at_(v, 0)), NONE, (*((v - 1, 1) if name == 'x' else (-1, v + 1)), 2, 2, [[7]]) if abs(v) < top * E15 else (*((near - 1, 1) if name == 'x' else (-1, near + 1)), 2, 2, [[7]])), [0, 0, 0, 0, 1, 7, 1, 1])
        put(f'5, {name} {v}, touch', places('touch', [dot(*at_(v, 0))], [('a', dot(*at_(near, 0))), ('b', dot(*at_(v, 0)))], [('c', dot(*at_(v, 0))), ('d', dot(*at_(near, 0)))]), [0, *text('b_0'), 1, *names(1, 0, 'c', listed='["c"]')])
        put(f'5, {name} {v}, area', places('area', [o], [('a', o)], N), ids(('a_0', 1))); put(f'7, {name} {v}', merge('touch', 'each', [dot(*at_(v, 0))], [dot(*at_(near, 0)), dot(*at_(v, 0))]), lines([([1], [2]), ([], [1])], [], [dot(*at_(v, 0))], [dot(*at_(near, 0)), dot(*at_(v, 0))]))
        put(f'6, {name} {v}', records('zero', 'first', 0, [], [], [(dot(*at_(near, 0)), 1, []), (dot(*at_(v, 0)), 1, [])], [(*at_(v, 0), K, K, 1, [])]), kept([2], [0, 1]))
        # The one pixel is two units wide, and 1 mm is 10^7 units: a corner this far from its centre towards the middle of the map is near.
        for i in (0, 1):
            c = v + (1 if name == 'x' else -1); c += (10 ** 7 + i) * (-1 if v > 0 else 1); m = (v, 1, 2, 2, [[7]]) if name == 'x' else (-1, v, 2, 2, [[7]])
            put(f'4, {name}0 {v}, {i}', two(m, NONE, dot(*at_(c, 0)), grow=1, small=2 * 10 ** 8), map_(7, 1, 1) if i == 0 else map_(N, 0, 0)); put(f'4, {name}0 {v}, second, {i}', two(NONE, m, dot(*at_(c, 0)), grow=1, small=2 * 10 ** 8), [0, 0, 0, 0, 1, 7, 1, 1] if i == 0 else [0] * 7)
for v in ends(0, 10 ** 17):
    if v:
        put(f'3, drawn {v}', remain('drawn', v - 1, [(v, 1)]), [0, 1, 1, 0, 1, v]); put(f'4, area {v} is below small', pixels('centre', K, K, v - 1, 15_000, v, dot(0, 0), (-M, M, 2, 2, [[7]]), NONE), map_(7, 1, 1))
        for source in ('column', 'each'): put(f'3, stored {v}, {source}', remain(source, v - 1, [(1, v)]), [0, 1, 1, 0, 1, v])
        put(f'3, drawn {v}, at the limit', remain('drawn', v, [(v, 1)]), [0, 0, 4, 1, v])
    else: put('3, drawn 0', remain('drawn', v, [(v, 1)]), '0 0 2 0')
    put(f'3, stored {v}, at the limit', remain('each', v, [(1, v)]), [0, 0, 4, 1, v]); put(f'4, area {v} is small', pixels('centre', K, K, v, 15_000, v, dot(0, 0), (-M, M, 2, 2, [[7]]), NONE), map_(N, 0, 0))
for v in ends(0, 10 ** 6):  # with a margin of 0 only what is in the outline is taken, and a corner is not
    for i in (0, 1): put(f'4, grow {v}, {i}', pixels('centre', K, K, 0, v, 1, dot(v * 10 ** 7 + i + 1, 0), (0, 1, 2, 2, [[7]]), NONE), map_(7, 1, 1) if v and i == 0 else map_(N, 0, 0))
for v in ends(0, 10 ** 7):
    for i in (0, 1): put(f'6, reach {v}, {i}', records('zero', 'first', v, [], [], [(dot(0, 0), 1, [])], [(v * 10 ** 7 + i, 0, K, K, 1, [])]), on(i == 0))
for v in ends(1, E15):  # the centre of the second pixel is one and a half pixels from the first side
    low, high = 3 * v // 2, -(-3 * v // 2)
    for i, last in enumerate(((low, 1 - high), (low + 1, -high))): put(f'4, dx {v}, {i}', two((0, 1, v, 2, [[5, 7]]), NONE, one(1, 0, -1, last[0], 1)), map_((5, 7)[i], i + 1, i + 1)); put(f'4, dy {v}, {i}', two(NONE, (0, 0, 2, v, [[5], [7]]), one(1, 0, last[1], 2, 1)), [0, 0, 0, 0, 1, (5, 7)[i], i + 1, i + 1])
    if v > 1: put(f'4, dx {v}, touched', pixels('touched', K, K, 0, 0, 0, dot(v + 1, -1), (0, 0, v, 2, [[5, 7]]), (0, 0, v, 2, [[N, N, 8]])), map_(7, 1, 1)[:5] + [0, 1, 0]); put(f'4, dy {v}, touched', pixels('touched', K, K, 0, 0, 0, dot(1, -v - 1), (0, 0, 2, v, [[5], [7]]), NONE), map_(7, 1, 1))
for v in ends(-E15, E15): low = max(v - 1, -E15); put(f'4, value {v}', two(G([[low, v], [N, N]]), G([[v, N], [low, low]])), [0, 1, v, 4, 2, 1, v, 4, 3])
for v in ends(0, 10 ** 13):  # the body of just this size, and not one that is 1 more or less, and the first of two that are as far
    other = v + 1 if v < 10 ** 13 else v - 1; o = dot(0, 0); ask = lambda *sizes: records('only', 'first', 0, [], [], [(o, s, []) for s in sizes], [(0, 0, K, K, v, [])]); put(f'6, size {v}', ask(other, v), kept([2], [0, 1]))
    if 0 < v < 10 ** 13: put(f'6, size {v}, as far', ask(v + 1, v - 1), kept([1], [1, 0]))
    put(f'6, size {v}, the closest point', records('only', 'closest', 0, [], [], [(o, v, [])], [(0, 0, K, K, other, []), (0, 0, K, K, v, [])]), kept([1, 1], [2]))
put('6, a body too large', records('only', 'first', 0, [], [], [w(s=10 ** 13 + 1)], []), '65'); put('6, a point below 0', records('only', 'first', 0, [], [], [], [p(s=-1)]), '65')
# Lists: how long they are, and where in them the one stands that is different.
for v in (0, 1, 2, 9, 10, 99, 100, 999, 1000):
    c = cols[:v]; put(f'6, {v} columns', records('only', 'first', 0, c, c[::-1], [(dot(0, 0), 1, ['a'] * v)], [(0, 0, K, K, 1, ['b'] * v)]), [0, 1, 1, 1, 1, v, *(u_ for s in c for u_ in text(s)), *[1, 98] * v])
    for i in ({0, v // 2, v - 1} if v else ()): put(f'6, one of {v} columns twice, {i}', records('only', 'first', 0, [*c[1:], c[i]], [], [], []), '66' if i else [0, 0, 0, v, *(u_ for s in [*c[1:], c[0]] for u_ in text(s))]); put(f'6, one of {v} rows is short, {i}', records('only', 'first', 0, ['a'], [], [(dot(0, 0), 1, ['b'] * (j != i)) for j in range(v)], []), '67')
for size in (0, 1, 2, 99, 100, 9_999, 10_000):
    n = 'ab' * (size // 2) + 'c' * (size % 2); put(f'5, a text of {size} letters', places('touch', b, [(n, sq)], [(n, sq)]), [0, *text(n + '_0'), 1, *names(1, 0, n, listed=f'["{n}"]')])
for k in (1, 2, 3, 4, 9, 10, 11): put(f'5, {k} watersheds and villages', places('touch', b, [(str(i), sq) for i in range(k)], [(str(k - i), sq) for i in range(k)]), [0, *text('_'.join(map(str, range(k))) + '_0'), k, *names(k, 0, *sorted(str(i + 1) for i in range(k)), listed='[' + ','.join(f'"{s}"' for s in sorted(str(i + 1) for i in range(k))) + ']')])
put('5, 1,001 bodies', places('touch', [[]] * 1001, W, N), ids(*((f'_{i}', 0) for i in range(1001))))
for c in (1, 31, 32, 55294, 57345, 1_114_110): put(f'5, character {c}', places('touch', b, [(chr(c), sq)], []), [0, *text(chr(c) + '_0'), 1, *names(0, 0, listed='[]')])
long_ = [('ab' * 5000 + 'c', out)]; put('5, a long text before a corner', places('touch', [out], long_, N), '50'); put('5, a long name before a corner', places('touch', [out], [], long_), '50'); put('6, columns before the reach', records('only', 'first', -1, cols, [], [], []), '60'); put('6, reach before the scale', records('only', 'first', -1, [], [], [], [p(kx=0)]), '61')
# Rows of a map: the one of another length stands first, in the middle or last, and has none, one less or one more.
for k in (2, 3, 5):
    for i in range(k):
        for size in (0, 1, 3): rows_ = [[1] * (size if j == i else 2) for j in range(k)]; put(f'4, row {i} of {k} has {size}', two((0, 0, 1, 1, rows_), NONE), '46'); put(f'4, row {i} of {k} of the second map has {size}', two(NONE, (0, 0, 1, 1, rows_)), '46')
        off_ = [[1, E15 + 1 if j == i else 1] for j in range(k)]; put(f'4, a value of row {i} of {k}', two((0, 0, 1, 1, off_), NONE), '47'); put(f'4, a value of row {i} of {k} of the second map', two(NONE, (0, 0, 1, 1, off_)), '47')
for k in (1, 2, 3, 10):  # which of k has the corner that is out of range, and with what reason
    for i in range(k):
        l = [out if j == i else sq for j in range(k)]; pairs_ = [('a', o) for o in l]; parts = [q for o in l for q in o]; rings_ = [[r_ for q in parts for r_ in q]]
        for name, q, want in (('part', repair('odd', K, K, parts, []), 22), ('ring', repair('side', K, K, rings_, []), 22), ('point', repair('round', K, K, [], [parts[j][0][0] for j in range(k)]), 23), ('part, section 4', pixels('centre', K, K, 0, 0, 0, parts, NONE, NONE), 43), ('body', places('touch', l, [], N), 51), ('watershed', places('touch', [], pairs_, N), 51), ('village', places('touch', [], [], pairs_), 51), ('body, section 6', records('only', 'first', 0, [], [], [w(o) for o in l], []), 63), ('body, section 7', merge('touch', 'each', l, []), 71), ('pond', merge('touch', 'each', [], l), 71)): put(f'{name} {i} of {k} is out of range', q, str(want))
        put(f'5, watershed {i} of {k} has no text', places('touch', [], [(N if j == i else 'a', sq) for j in range(k)], N), '52'); put(f'3, shape {i} of {k}', remain('drawn', 0, [(10 ** 17 + (j == i), N) for j in range(k)]), '32'); put(f'6, scale of point {i} of {k}', records('only', 'first', 0, [], [], [], [p(kx=BIG + (j == i)) for j in range(k)]), '62')
# How often a point is wound round, and how many ponds, bodies or parts are at one place.
for k in (1, 2, 3, 4, 5):
    S2 = box(0, 0, 2, 2); odd_, s4 = k % 2 * 4, 4 * HA
    for way, ring_ in (('its way', S2 * k), ('the other way', S2[::-1] * k)):
        for fill, a in (('odd', odd_), ('round', 4), ('side', 4)): put(f'2, {k} times round, {way}, {fill}', repair(fill, K, K, [up(T, ring_)], [(T, T)]), [0, a * HA, 0, (a - odd_) * HA, k % 2, int(a > 0)])
    for fill in WAYS: put(f'2, {k} parts at one place, {fill}', repair(fill, K, K, [up(T, S2)] * k, [(T, T)]), [0, s4, 0, 0, 1, 1])
    for join in ('groups', 'each'):
        q = [sq] * k, [sq]; put(f'7, {k} bodies and a pond, {join}', merge('area', join, *q), lines([(range(1, k + 1), [1])] if join == 'groups' else [([i], [1]) for i in range(1, k + 1)], [1] if join == 'each' and k > 1 else [], *q)); q = q[::-1]; put(f'7, a body and {k} ponds, {join}', merge('area', join, *q), lines([([1], range(1, k + 1))], [], *q))

# {1 Lines}
put('no number', '2 a', '1'); put('a bare minus', '3 0 0 0 -', '1'); put('a plus', '+3 0 0 0', '1'); put('nothing', '', '2'); put('section 1', '1', '2'); put('section 8', '8 0 0 0', '2'); put('one number too many', '3 0 0 0 0', '2'); put('one too few', '3 0 0', '2'); put('a count below 0', '3 0 0 -1', '2'); put('zeros in front and tabs', '03\t00  -0 000', '0 0')
def check(run):
    with tempfile.TemporaryDirectory(prefix='shapes-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, q, _ in E)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')
    bad = int(len(got) != len(E) + 1)
    if bad: print('lines', len(got), len(E))
    for (name, q, want), g in zip(E, got):
        by_model = answer(q)
        if g != want or by_model != want: bad += 1; print(f'{name}: {q[:200]}\n   program {g[:200]}\n   model   {by_model[:200]}\n   wanted  {want[:200]}')
    print(f'examples: {len(E)} lines, {bad} wrong'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
