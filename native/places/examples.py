"""The examples of the rule and others, each with the answer worked out by hand from the words of the rule: examples.py PROGRAM
E has a name, the question as `numbers` takes it, and the lines of the answer behind the first, parted by `;`. A text for a refusal is `!` and its number.
A rectangle is west, south, east, north in hundredths of a degree. Shares are written in percent with `%`, and stand for millionths."""
import pathlib, re, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ask import DEG, HUN, ask, box, numbers, packed, rect
E = []
def e(name, answer, *a, **k): E.append((name, (a, k), answer))
def pts(*l, u=HUN): return [(x * u, y * u) for x, y in l]
def at(x, y, u=HUN): return (round(x * u), round(y * u))
A = ['aa ', 'BB', 'cc']; T = [(None, ['Aa', 'Bb', 'Cc'], box(0, 0, 10, 10))]; line_6 = [[pts((5, 5), (6, 6))]]
W = [(1, [], box(2, 2, 4, 4)), (2, [], box(10, 0, 20, 10)), (3, [], box(10, 10, 12, 12)), (4, [], box(-9, 0, 1, 10)), (5, [], box(30, 0, 40, 10))]
def three(name, answer, meet=0, least=0, asked=A, one=T, two=W): e(name, answer, 3, meet, least, asked=asked, one=one, two=two)

# {1 Section 3}
three('3.1', '1 0 0;1 100%;4 10%'); three('3.2', '1 0 0;1 100%;2 0;3 0;4 10%', 1)
three('3.3', '1 0 0;1 100%;4 10%', 0, 100_000); three('3.3 more', '1 0 0;1 100%', 0, 100_001)
three('3.4', '0 0 0', asked=['aa ', 'B_b', 'CC']); three('3.4 a space', '1 0 0;1 100%;4 10%', asked=['aa ', ' BB', 'CC']); three('3.5', '0 0 0', asked=['aa', 'bb', 'Cc (North)'])
three('3.6', '2 0 0;1 100%;2 100%;4 10%', one=T + [(None, ['aa', 'bb', 'cc'], box(10, 0, 20, 10))]); three('3.7', '1 0 0;1 50%', two=[(1, [], box(2, 2, 4, 4)), (1, [], box(12, 2, 14, 4))])
three('3.8', '1 0 1;1 100%;4 10%', two=W + [(6, [], line_6)]); three('3.8 touch', '1 0 1;1 100%;2 0;3 0;4 10%;6 M', 1, two=W + [(6, [], line_6)])
three('3.9', '1 1 0;1 100%;4 10%', one=T + [(None, [None, 'Bb', 'Cc'], box(10, 0, 20, 10))]); three('3.10', '!10', 1, 1_000_001); three('3.10 a blank', '!10', asked=['--', 'bb', 'cc'])
three('3.11', '1 0 0;2 0;3 0;4 10%', 1, one=[(None, ['aa', 'bb', 'cc'], [[rect(0, 0, 10, 10), rect(1, 1, 5, 5)]])])
three('names: signs that become spaces', '1 0 0;1 100%;4 10%', asked=['a-_a', 'b\tb', '\nc\r c'], one=[(None, ['A  A', '_B -b_', 'c\r\nC'], box(0, 0, 10, 10))])
three('names: a no-break space is no space', '0 0 0', asked=['a\xa0a', 'bb', 'cc'], one=[(None, ['a a', 'bb', 'cc'], box(0, 0, 10, 10))])
three('names: a letter with an accent has no small form', '0 0 0', asked=['\xc4', 'bb', 'cc'], one=[(None, ['\xe4', 'bb', 'cc'], box(0, 0, 10, 10))])
three('names: the signs beside A and Z', '0 0 0', asked=['@[', 'bb', 'cc'], one=[(None, ['`{', 'bb', 'cc'], box(0, 0, 10, 10))]); three('names: A and Z themselves', '1 0 0;1 100%;4 10%', asked=['AZ', 'bb', 'cc'], one=[(None, ['az', 'bb', 'cc'], box(0, 0, 10, 10))])
three('names: the signs 8, 11, 12 and 14 are letters', '0 4 0', asked=['a', 'b', 'c'], one=[(None, [chr(n), 'b', 'c'], []) for n in (8, 11, 12, 14)] + [(None, [chr(n), 'b', 'c'], []) for n in (9, 10, 13, 32)])
three('each of the three texts counts', '1 0 0;1 100%;4 10%', one=T + [(None, ['x', 'bb', 'cc'], box(10, 0, 20, 10)), (None, ['aa', 'x', 'cc'], box(10, 0, 20, 10)), (None, ['aa', 'bb', 'x'], box(10, 0, 20, 10))])
three('a blank in each of the three', '1 3 0;1 100%;4 10%', one=T + [(None, ['', 'bb', 'cc'], box(10, 0, 20, 10)), (None, ['aa', '_', 'cc'], box(10, 0, 20, 10)), (None, ['aa', 'bb', None], box(10, 0, 20, 10))])
three('watersheds in another order', '1 0 0;1 100%;4 10%', two=W[::-1]); three('no watershed', '1 0 0', two=[]); three('no line of tehsils', '0 0 1', one=[], two=W[:2] + [(9, [], [])]); three('touch without a line found', '0 0 0', 1, one=[])
three('least 1,000,000', '1 0 0;1 100%', 0, 1_000_000); three('a share of a third goes down', '1 0 0;7 333333', two=[(7, [], box(0, 0, 10, 30))]); three('two thirds go up', '1 0 0;7 666667', two=[(7, [], box(0, 0, 10, 15))])
three('a half goes up', '1 0 0;7 1', two=[(7, [], [[pts((0, 0), (2_000_000, 0), (2_000_000, 1), (0, 1), u=10**10)]])], one=[(None, ['aa', 'bb', 'cc'], [[pts((0, 0), (1, 0), (1, 1), (0, 1), u=10**10)]])])
three('two parts over each other count once', '1 0 0;7 100%', two=[(7, [], box(0, 0, 4, 4)), (7, [], box(0, 0, 4, 4))]); three('no area in two lines of one number', '1 0 1', two=[(7, [], line_6), (7, [], [])]); three('a chosen share that rounds to 0', '1 0 0;7 0', two=[(7, [], [[pts((-999_999_9, 0), (1, 0), (1, 1), (-999_999_9, 1), u=10**9)]])])
three('the number 1,000,000,000', '1 0 0;1000000000 100%', two=[(10**9, [], box(0, 0, 1, 1))]); three('the number 0', '!12', two=[(0, [], [])]); three('the number 1,000,000,001', '!12', two=[(10**9 + 1, [], [])]); three('least -1', '!10', 0, -1); three('meet 2', '!10', 2); three('meet -1', '!10', -1); three('least is looked at with touch', '!10', 1, -1)

# {1 Section 4}
S = [(1, [], box(0, 0, 10, 10)), (2, [], box(10, 0, 20, 10)), (3, [], box(20, 0, 30, 10))]
def four(name, f, largest, first, l=S):
    for pick, answer in enumerate((largest, first)): e(f'{name}, pick {pick}', answer, 4, pick, one=l, two=[(None, [], f)])
four('4.1', box(9, 2, 19, 8), '1 2 90% 1', '1 1 10% 1'); four('4.2', box(5, 2, 15, 8), '1 1 50% 1', '1 1 50% 1'); four('4.3', box(5, 2, 15, 8), '1 1 50% 1', '1 2 50% 1', [S[1], S[0], S[2]]); four('4.4', at(10, 5), '1 2 100% 0', '1 1 0 1'); four('4.5', at(30, 5), '2 0 M 0', '1 3 0 0')
four('4.6', box(30, 0, 40, 10), '2 0 M 0', '1 3 0 0'); four('4.7', [[pts((5, 5), (15, 5))]], '2 0 M 0', '1 1 M 0'); four('4.8', None, '3 0 M 0', '3 0 M 0'); four('4.8 no part', [], '3 0 M 0', '3 0 M 0'); four('4.9', box(5, 0, 25, 10), '1 2 50% 2', '1 1 25% 2')
four('4.10', at(50, 50), '2 0 M 0', '2 0 M 0'); four('4.10 no watershed', at(5, 5), '2 0 M 0', '2 0 M 0', []); four('4.11', box(-10, 0, 10, 10), '1 1 50% 0', '1 1 50% 0')
four('parts without a corner', [[[], []], []], '3 0 M 0', '3 0 M 0'); four('one corner in the second ring', [[[], pts((5, 5))]], '2 0 M 0', '1 1 M 0'); four('a corner alone, on a side', [[pts((10, 5))]], '2 0 M 0', '1 1 M 0')
four('a position in two', at(5, 5), '1 1 100% 1', '1 4 100% 1', [(4, [], box(0, 0, 9, 9)), (1, [], box(0, 0, 10, 10))]); four('one number in two lines', box(5, 2, 15, 8), '1 7 100% 0', '1 7 100% 0', [(7, [], box(0, 0, 10, 10)), (7, [], box(10, 0, 20, 10))])
four('the place in the list is that of the first line', box(5, 2, 25, 8), '1 8 75% 1', '1 8 75% 1', [(8, [], box(50, 0, 60, 10)), (3, [], box(0, 0, 10, 10)), (8, [], box(10, 0, 40, 10))])
four('the corners of a watershed', at(0, 0), '1 1 100% 0', '1 1 100% 0', S[:1]); four('the corner in the north east', at(10, 10), '2 0 M 0', '1 1 0 0', S[:1]); four('the west side', at(0, 5), '1 1 100% 0', '1 1 100% 0', S[:1]); four('the south side', at(5, 0), '1 1 100% 0', '1 1 100% 0', S[:1]); four('the north side', at(5, 10), '2 0 M 0', '1 1 0 0', S[:1])
four('one unit north of it', (5 * HUN, 10 * HUN + 1), '2 0 M 0', '2 0 M 0', S[:1]); four('one unit below the north side', (5 * HUN, 10 * HUN - 1), '1 1 100% 0', '1 1 100% 0', S[:1]); four('one unit east of it', (10 * HUN + 1, 5 * HUN), '2 0 M 0', '2 0 M 0', S[:1])
four('in a hole', at(5, 5), '2 0 M 0', '2 0 M 0', [(1, [], [[rect(0, 0, 10, 10), rect(2, 2, 8, 8)]])]); four('on the side of a hole', at(8, 5), '1 1 100% 0', '1 1 100% 0', [(1, [], [[rect(0, 0, 10, 10), rect(2, 2, 8, 8)]])]); four('on the slanted side of a triangle', at(5, 5), '2 0 M 0', '1 1 0 0', [(1, [], [[pts((0, 0), (10, 0), (0, 10))]])])
four('outlines that cross with no corner in the other', box(4, -5, 6, 15), '1 1 50% 0', '1 1 50% 0', S[:1]); four('a watershed inside the feature', box(-5, -5, 15, 15), '1 1 25% 0', '1 1 25% 0', S[:1]); four('a watershed without area', box(0, 0, 10, 10), '2 0 M 0', '1 6 0 0', [(6, [], line_6)])
e('several features, in their order', '1 1 100% 0;3 0 M 0;1 3 100% 0;2 0 M 0', 4, 0, one=S, two=[(None, [], at(5, 5)), (None, [], None), (None, [], at(25, 5)), (None, [], at(99, 5))]); e('no feature', '', 4, 0, one=S)
e('pick 2', '!10', 4, 2, one=S); e('pick -1', '!10', 4, -1, one=S)

# {1 Section 5}
def five(name, answer, areas, works): e(name, answer, 5, one=[(None, [], b) for b in areas], two=[(None, [], w) for w in works])
two = [box(0, 0, 10, 10), box(10, 0, 20, 10)]
five('5.1', '3 2 1;1;1;0;1;0;M', two, [at(5, 5), at(10, 5), at(20, 5), at(0, 0), at(20, 10), None]); five('5.2', '0 1 1;0;M', [], [at(5, 5), None]); five('5.3', '0 0 0', two, []); five('5.4', '2 0 0;1;1', [two[0], two[0]], [at(5, 5)] * 2)

# {1 Section 6}
V = [(11, [], box(0, 0, 10, 10)), (12, [], box(10, 0, 20, 10)), (13, [], box(15, 0, 20, 10)), (None, [], box(18, 0, 30, 10))]
def six(name, answer, *l, v=V): e(name, answer, 6, one=v, two=[(n, [t], p) for n, p, t in l])
six('6.1', '3 1 0 0;1 11 1;2 12 1;3 12 1;3 13 1', (1, at(5, 5), 'f'), (2, at(10, 5), 'f'), (3, at(16, 5), 'f')); six('6.2', '2 1 0 0;1 12 1;1 13 1;2 0 1', (1, at(19, 5), 'f'), (2, at(25, 5), 'f'), (3, at(30, 5), 'f'))
six('6.3', '1 0 1 1;4 11 1', (4, at(5, 5), 'f'), (4, at(16, 5), 'f'), (5, None, 'f')); six('6.4', '0 0 1 1', (4, None, 'f'), (4, at(5, 5), 'f')); six('6.5', '3 0 0 0;1 11 0;2 11 0;3 11 1', (1, at(5, 5), '_ '), (2, at(5, 5), None), (3, at(5, 5), 'f'))
six('6.6', '1 0 0 0;1 11 1', (1, at(6, 5), 'f'), v=V[:1] + [(11, [], box(5, 0, 15, 10))]); six('6.7', '1 0 0 0;1 0 1', (1, at(5, 5), 'f'), v=[(0, [], box(0, 0, 10, 10))]); six('the village number 1', '1 0 0 0;1 1 1', (1, at(5, 5), 'f'), v=[(1, [], box(0, 0, 10, 10))])
six('numbers below 0 are no number', '1 0 0 0;1 0 1', (1, at(5, 5), 'f'), v=[(-1, [], box(0, 0, 10, 10)), (-9999, [], box(0, 0, 10, 10)), (-10**9, [], box(0, 0, 10, 10))]); six('pairs by growing number', '1 1 0 0;9 2 1;9 5 1;9 30 1', (9, at(5, 5), 'f'), v=[(n, [], box(0, 0, 10, 10)) for n in (30, 2, 5)])
six('facilities in the order of the list', '2 0 0 0;8 11 1;3 11 1', (8, at(5, 5), 'f'), (3, at(6, 5), 'f')); six('three times one number', '1 0 2 0;4 11 1', *[(4, at(5, 5), 'f')] * 3); six('a repeat without a place is a repeat', '1 0 1 0;4 11 1', (4, at(5, 5), 'f'), (4, None, 'f')); six('outside all is in no count', '0 0 0 0', (1, at(50, 5), 'f'))
six('the village number 10^9', '1 0 0 0;1000000000000 1000000000 1', (10**12, at(5, 5), 'f'), v=[(10**9, [], box(0, 0, 10, 10))]); six('the village number 10^9 + 1', '!12', v=[(10**9 + 1, [], [])]); six('the village number -10^9 - 1', '!12', v=[(-10**9 - 1, [], [])])
six('the facility number 0', '!12', (0, None, 'f')); six('the facility number 10^12 + 1', '!12', (10**12 + 1, None, 'f')); six('a repeat out of range', '!12', (1, at(5, 5), 'f'), (1, (0, 60 * DEG + 1), 'f'))

# {1 Section 7}
def seven(name, answer, o): e(name, answer, 7, one=[(None, [], o)])
def spot(x, y): return f'{round(x * HUN)} {round(y * HUN)}'
seven('7.1', spot(5, 5), box(0, 0, 10, 10)); seven('7.2', spot(1, 5), [[rect(0, 0, 10, 10), rect(2, 4, 9, 6)]]); seven('7.3', spot(1.5, 5), [[rect(0, 0, 10, 10), rect(3, 4, 7, 6)]]); seven('7.4', spot(13, 4), box(0, 0, 4, 2) + box(10, 0, 16, 8)); seven('7.5', spot(2.5, 5), [[pts((0, 0), (10, 0), (0, 10))]])
seven('7.6', spot(2.5, 7), [[pts((0, 0), (10, 0), (10, 4), (0, 10))]]); seven('7.7', 'M M', [[pts((0, 0), (5, 5))]]); seven('7.8', 'M M', [[pts((0, 5), (4, 5), (2, 5))]]); seven('7.9', 'M M', []); seven('7, pieces that meet', spot(2.5, 5), [[rect(0, 0, 5, 10), rect(5, 0, 10, 10)]]); seven('7.10', '1 1', box(0, 0, 1, 1, 1))
seven('of equal parts the first', spot(13, 5), box(10, 0, 16, 10) + box(0, 0, 6, 10)); seven('parts without a corner', spot(5, 5), [[], [[]]] + box(0, 0, 10, 10)); seven('halves below 0 go up', '0 0', box(-1, -1, 0, 0, 1)); seven('-3 / 2 is -1', '-1 -1', box(-2, -2, -1, -1, 1)); seven('a corner at half height', spot(5, 7.5), [[pts((0, 0), (10, 0), (10, 5), (10, 10), (0, 10))]])
seven('one corner', 'M M', [[pts((3, 3))]]); seven('the widest is not the first', spot(6.5, 5), [[rect(0, 0, 10, 10), rect(1, 4, 3, 6)]])

# {1 Section 8}
L = [(None, [], (77 * DEG, 28 * DEG))]; O = [(None, [], (0, 0))]
def deg(k, x, y): return (k, [], (round(x * 1000) * 10**12, round(y * 1000) * 10**12))
def eight(name, answer, *l, k=2, one=L): e(name, answer, 8, k, one=one, two=list(l))
eight('8.1', '1 1 10309 0;1 3 0 0', deg(1, 77.105, 28), deg(1, 77, 28.1), deg(2, 77, 28)); eight('8.2', '1 1 9818 1;2 0 M 0', deg(1, 76.9, 28), deg(1, 77.1, 28)); eight('8.3', '1 1 9818 1;2 0 M 0', deg(1, 77.1, 28), deg(1, 76.9, 28)); eight('8.4', '2 0 M 0;1 2 11120 0', (1, [], None), deg(2, 77, 27.9)); eight('8.5', '2 0 M 0;2 0 M 0')
eight('8.6', '3 0 M 0;3 0 M 0', deg(1, 0, 0), one=[(None, [], None)]); eight('8.6 no facility', '3 0 M 0;3 0 M 0', one=[(None, [], None)])
for y, m in ((4_496_601_818, 0), (4_496_601_819, 1), (13_489_805_455, 1), (13_489_805_456, 2)): eight(f'8.7 {y}', f'1 1 {m} 0', (1, [], (0, y)), k=1, one=O); eight(f'8.7 {y}, to the south', f'1 1 {m} 0', (1, [], (0, -y)), k=1, one=O)
# 1.8 * 10^-15 m below a half: whoever takes a doubt of 10^44 for one of 10^41 gives up here.
eight('8.7 just below a half', '1 1 0 0', (1, [], (74_832, 4_496_601_818)), k=1, one=O)
eight('8.8', '1 1 1 1', (1, [], (0, 4_496_601_819)), (1, [], (0, 4_496_601_900)), k=1, one=O); eight('8.8 turned', '1 1 1 1', (1, [], (0, 4_496_601_900)), (1, [], (0, 4_496_601_819)), k=1, one=O)
for name, p, q, m in (('the same meridian', (180, 0), (-180, 0), 0), ('half round', (0, 0), (180, 0), 20_015_114), ('over the pole', (0, 60), (180, 60), 6_671_705)): eight('8.9 ' + name, f'1 1 {m} 0', (1, [], (q[0] * DEG, q[1] * DEG)), k=1, one=[(None, [], (p[0] * DEG, p[1] * DEG))])
# Less than 10^-17 m above a half: the rule lets a program give up here, and this one does when the facility could be nearest.
for x, y in ((4_496_599_253, 4_803_453), (4_496_428_708, 39_456_167)): eight(f'state 4, {x}', '4 0 M 0;1 2 1 0', (1, [], (-x, y)), (2, [], (x, y + 1)), (1, [], (0, 9 * 10**9)), one=O); eight(f'no state 4 when another one is nearer, {x}', '1 2 0 0;2 0 M 0', (1, [], (0, 3 * (y + x))), (1, [], (0, 0)), one=O)
eight('the first at the distance is not the first of the class', '1 3 0 1;1 2 0 0', deg(1, 78, 28), deg(2, 77, 28), deg(1, 77, 28), deg(1, 77, 28)); eight('three places', '1 1 0 0;3 0 M 0;1 1 11120 0', deg(1, 77, 28), k=1, one=L + [(None, [], None), (None, [], (77 * DEG, 279 * DEG // 10))]); eight('no place', '', deg(1, 77, 28), one=[])
eight('K 1000', '2 0 M 0;' * 999 + '1 1 0 0', deg(1000, 77, 28), k=1000); eight('K 1001', '!10', k=1001); eight('K 0', '!10', k=0); eight('the class 0', '!12', deg(0, 77, 28)); eight('a class above K', '!12', deg(3, 77, 28))

# {1 Section 9}
D = [3000, None, 1000, 3000]
def nine(name, answer, take, gaps, *groups, d=D, k=None): e(name, answer, 9, take, gaps, len(d) if k is None else k, one=[(v, [], None) for v in d], two=[(None, [g], None) for g in groups])
G = [3, 1, 4], [4, 3, 1], [1, 2], [2], []
nine('9 far strict', '3000 1 3 3;3000 4 3 3;M 0 1 2;M 0 0 1;M 0 0 0', 0, 0, *G); nine('9 far skip', '3000 1 3 3;3000 4 3 3;3000 1 1 2;M 0 0 1;M 0 0 0', 0, 1, *G); nine('9 near strict', '1000 3 3 3;1000 3 3 3;M 0 1 2;M 0 0 1;M 0 0 0', 1, 0, *G); nine('9 near skip', '1000 3 3 3;1000 3 3 3;3000 1 1 2;M 0 0 1;M 0 0 0', 1, 1, *G)
nine('near: of equal ones the first in the group', '3000 4 2 2', 1, 0, [4, 1]); nine('a missing one in front', '3000 1 1 2', 0, 1, [2, 1]); nine('the distances 0 and 20,015,114', '0 1 2 2', 1, 0, [2, 1], d=[0, 20_015_114]); nine('the distance 20,015,115', '!12', 0, 0, d=[20_015_115]); nine('the distance -1', '!12', 0, 0, d=[-1]); nine('the distance -9999', '!12', 0, 0, d=[-9999])
nine('no group', '', 0, 0); nine('ten classes, far', '9 10 10 10', 0, 0, list(range(1, 11)), d=list(range(10))); nine('take 2', '!10', 2, 0); nine('take -1', '!10', -1, 0); nine('gaps 2', '!10', 0, 2); nine('gaps -1', '!10', 0, -1); nine('K 0 in section 9', '!10', 0, 0, d=[]); nine('K 1001 in section 9', '!10', 0, 0, d=[0] * 1001); nine('K 1000 in section 9', '5 1000 1 1', 0, 0, [1000], d=[1] * 999 + [5])

# {1 What is refused}  Two reasons at once: the first counts.
north = (None, [], [[[(0, 60 * DEG + 1)]]])
three('refused: least and a corner', '!10', 0, 1_000_001, one=T + [(None, A, north[2])]); three('refused: 1,001 spaces are blank', '!10', asked=['aa', 'bb', ' ' * 1001]); three('refused: 1,001 letters asked', '!11', asked=['aa', 'bb', 'c' * 1001]); three('1,000 letters asked', '0 0 0', asked=['aa', 'bb', 'c' * 1000])
three('refused: 1,001 letters in a line', '!11', one=[(None, ['a', 'b', 'c' * 1001], [])]); three('refused: 1,001 spaces in a line', '!11', one=[(None, [' ' * 1001, 'b', 'c'], [])]); three('1,000 letters in a line', '0 0 0', one=[(None, ['a' * 1000, 'b', 'c'], [])], two=[]); six('refused: a name of 1,001', '!11', (1, None, 'n' * 1001)); six('a name of 1,000', '1 0 0 0;1 11 1', (1, at(5, 5), 'n' * 1000))
three('refused: a long text and a corner', '!11', one=[(None, ['a' * 1001, 'b', 'c'], north[2])]); nine('refused: three distances for K 2, one -1', '!11', 0, 0, d=[1, 2, -1], k=2); nine('refused: one distance for K 2', '!11', 0, 0, d=[1], k=2); nine('refused: the class 3 of 2', '!12', 0, 0, [3], d=[1, 2]); nine('refused: the class 0', '!12', 0, 0, [1, 0], d=[1, 2]); nine('refused: 3 and 3', '!11', 0, 0, [3, 3], d=[1, 2]); nine('refused: a class twice, apart', '!11', 0, 0, [1], [1, 2, 1], d=[1, 2])
nine('refused: K and a class twice', '!10', 0, 0, [1, 1], d=[1], k=0); nine('refused: 1,001 groups', '!11', 0, 0, *[[]] * 1001); nine('1,000 groups', ';'.join(['M 0 0 0'] * 1000), 0, 0, *[[]] * 1000)
for name, p in (('60 degrees north', (0, 60 * DEG)), ('60 degrees south', (0, -60 * DEG)), ('180 degrees west', (-180 * DEG, 0)), ('180 degrees east', (180 * DEG, 0))):
    x, y = p; far = (x + (x > 0) - (x < 0), y + (y > 0) - (y < 0))
    five(name, '0 1 0;0', [], [p]); five(name + ' and one unit', '!12', [], [far]); five(name + ', a corner', '0 0 0', [[[[p]]]], []); five(name + ' and one unit, a corner', '!12', [[[[(0, 0), far]]]], []); eight(name + ' and one unit, a place', '!12', one=[(None, [], far)])
    seven(name + ' and one unit, an outline', '!12', [[], [[], [(0, 0), far]]]); four(name + ' and one unit, a feature', far, '!12', '!12'); three(name + ' and one unit, a watershed', '!12', two=[(1, [], [[[far]]])]); three(name + ' and one unit, a tehsil that is not asked for', '!12', one=T + [(None, ['x', 'y', 'z'], [[[far]]])])

# {1 What is no question}
def no(name, l): E.append((name, l, None))
ok = numbers(5, two=[(None, [], (1, 2))])
no('an empty file', []); no('a number', [5]); no('section 2', numbers(2)); no('section 10', numbers(10)); no('section 0', numbers(0)); no('section -1', numbers(-1)); no('a number more', ok + [0]); no('a number less', ok[:-1]); no('a list of -1 lines', [5, 0, 0, 0, 0, -1, 0]); no('a kind of place 3', numbers(5, two=[(None, [], None)])[:-1] + [3]); no('a kind of number 2', [5, 0, 0, 0, 0, 0, 1, 2, 0, 0]); no('a row of -2', [3, 0, 0, 0, 3, -2, -1, -1, 0, 0])
no('an argument that section 5 has not', numbers(5, 1)); no('the same, the second', numbers(5, 0, 1)); no('the same, the third', numbers(5, 0, 0, 1)); no('a second argument in section 4', numbers(4, 0, 1)); no('a third in section 3', numbers(3, 0, 0, 1, asked=A)); no('a second in section 8', numbers(8, 1, 1)); no('an argument in section 7', numbers(7, 1, one=[(None, [], [])]))
no('two texts asked', numbers(3, asked=['a', 'b'])); no('four texts asked', numbers(3, asked=['a', 'b', 'c', 'd'])); no('texts asked in section 5', numbers(5, asked=['a'])); no('two outlines in section 7', numbers(7, one=[(None, [], []), (None, [], [])])); no('no outline in section 7', numbers(7)); no('a second list in section 7', numbers(7, one=[(None, [], [])], two=[(None, [], [])]))
no('a watershed without a number', numbers(4, one=[(None, [], [])])); no('a watershed at a position', numbers(4, one=[(1, [], (0, 0))])); no('a watershed M', numbers(4, one=[(1, [], None)])); no('a feature with a number', numbers(4, two=[(1, [], None)])); no('a work that is an outline', numbers(5, two=[(None, [], [])])); no('a facility without a number', numbers(6, two=[(None, ['f'], None)])); no('a facility without a name', numbers(6, two=[(1, [], None)])); no('a facility with two names', numbers(6, two=[(1, ['f', 'g'], None)]))
no('a facility without a class', numbers(8, 1, two=[(None, [], None)])); no('a place that is an outline', numbers(8, 1, one=[(None, [], [])])); no('a group M', numbers(9, 0, 0, 1, one=[(1, [], None)], two=[(None, [None], None)])); no('a tehsil with two texts', numbers(3, asked=A, one=[(None, ['a', 'b'], [])])); no('a tehsil with a number', numbers(3, asked=A, one=[(1, ['a', 'b', 'c'], [])])); no('a distance with a position', numbers(9, 0, 0, 1, one=[(1, [], (0, 0))]))

def file_of(q): return packed(q if isinstance(q, list) else numbers(*q[0], **q[1]))
def text_of(answer):
    if answer is None: return '1\n'
    if answer.startswith('!'): return answer[1:] + '\n'
    return '0\n' + ''.join(re.sub(r'(\d+)%', r'\g<1>0000', l) + '\n' for l in answer.split(';') if l)
if __name__ == '__main__':
    bad = 0
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        for name, q, answer in E:
            got, want = ask(sys.argv[1], file_of(q), t), text_of(answer)
            if got != want: bad += 1; print('WRONG', name, repr(got)[:300], 'and not', repr(want)[:300])
    print(f'{len(E) - bad} of {len(E)} examples as worked out by hand'); sys.exit(bad > 0)
