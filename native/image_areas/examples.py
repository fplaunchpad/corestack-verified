"""The worked examples of the rule and others, with answers worked out by hand from its words: examples.py PROGRAM. For each range there is one at each
of its ends, one beside it on both sides, and where it can be the answer depends on it. There is one for each refusal, and one for each with the next."""
import pathlib, struct, subprocess, sys, tempfile
M, T = -10 ** 18, 10 ** 13
E = []  # name, the numbers of IN, the lines of OUT with blanks between them
def add(name, numbers, want): E.append((name, numbers, ' '.join(want.replace('|', ' ').split())))
def groups(pixels, lists, images, lo=-T, hi=T, least=0, a=1, b=1):
    """A pixel is a weight and a class, a list is None for the word all."""
    return [1, len(pixels), len(lists), len(images), lo, hi, least, a, b, *(-1 if l is None else len(l) for l in lists), *(c for l in lists for c in l or []), *(w for w, _ in pixels), *(c for _, c in pixels), *(v for i in images for v in i)]
def G(name, pixels, lists, images, want, **more): add(name, groups(pixels, lists, images, **more), want)
def rings(spots, px=0, py=0, h=1000, kx=10 ** 8, ky=10 ** 8, inner=50_000, step=50_000, R=3, wanted=(8, 9, 10, 11)):
    """A pixel is x, y, class and height."""
    return [2, len(spots), R, len(wanted), px, py, h, kx, ky, inner, step, *wanted, *(s[k] for k in range(4) for s in spots)]
def R(name, spots, want, **more): add(name, rings(spots, **more), want)
def changed(l, *new):
    l = list(l)
    for i, v in new: l[i] = v
    return l

# {1 The groups of section 5}
SIX = list(zip([4, 4, 2, 1, 4, 5], [8, 10, 6, 8, M, 12])); A, B = [10, 20, 30, M, 40, M], [-3, M, 0, 7, 5, M]; CROPS = [8, 9, 10, 11]
G('1, 2, 12', SIX, [CROPS, [6, 13], [12], None, [7]], [], '0 6 20 4 | 3 9 450000 | 1 2 100000 | 1 5 250000 | 6 20 1000000 | 0 0 0')
G('3, 4, 5', SIX, [CROPS, [6, 13], [12], None, [7]], [A, B], '''0 6 20 4 | 3 9 450000 | 1 2 100000 | 1 5 250000 | 6 20 1000000 | 0 0 0
   | 15 0 2 8 888889 | -1 0 2 5 555556 | 30 0 1 2 1000000 | 0 0 1 2 1000000 | - 3 0 0 0 | - 3 0 0 0 | 24 0 4 14 700000 | 1 0 4 11 550000 | - 2 0 0 - | - 2 0 0 -''')
G('5, a = 100', SIX, [None], [A], '0 6 20 4 | 6 20 1000000 | 2429 0 4 14 700000', a=100)
G('6, lo = 0', SIX, [CROPS, None], [B], '0 6 20 4 | 3 9 450000 | 6 20 1000000 | 7 0 1 1 111111 | 4 0 3 7 350000', lo=0)
G('6, lo = -3', SIX, [CROPS], [B], '0 6 20 4 | 3 9 450000 | -1 0 2 5 555556', lo=-3)
G('hi = 7', SIX, [CROPS], [B], '0 6 20 4 | 3 9 450000 | -1 0 2 5 555556', hi=7); G('hi = 6', SIX, [CROPS], [B], '0 6 20 4 | 3 9 450000 | -3 0 1 4 444444', hi=6)
G('lo and hi are equal', SIX, [CROPS], [B], '0 6 20 4 | 3 9 450000 | 7 0 1 1 111111', lo=7, hi=7)
G('7, just enough', SIX, [CROPS], [A], '0 6 20 4 | 3 9 450000 | 15 0 2 8 888889', least=888_888); G('7, just too little', SIX, [CROPS], [A], '0 6 20 4 | 3 9 450000 | - 4 2 8 888889', least=888_889)
two = [(1, 1), (1, 1)]
G('8, met', two, [None], [[5, M]], '0 2 2 0 | 2 2 1000000 | 5 0 1 1 500000', least=500_000); G('8, not met', two, [None], [[5, M]], '0 2 2 0 | 2 2 1000000 | - 4 1 1 500000', least=500_001)
G('9, nothing known', two, [None], [[M, M]], '0 2 2 0 | 2 2 1000000 | - 3 0 0 0'); G('9, all known', two, [None], [[5, 6]], '0 2 2 0 | 2 2 1000000 | 6 0 2 2 1000000', least=10 ** 6)
G('9, nothing known and least 1,000,000', two, [None], [[M, M]], '0 2 2 0 | 2 2 1000000 | - 3 0 0 0', least=10 ** 6)
G('10', two, [None], [[1, 2], [-1, -2]], '0 2 2 0 | 2 2 1000000 | 2 0 2 2 1000000 | -1 0 2 2 1000000')
G('10, weights 3 and 1', [(3, 1), (1, 1)], [None], [[0, 2]], '0 2 4 0 | 2 4 1000000 | 1 0 2 4 1000000'); G('10, weights 1 and 3', [(1, 1), (3, 1)], [None], [[0, -2]], '0 2 4 0 | 2 4 1000000 | -1 0 2 4 1000000')
G('11', [], [None, [7]], [[], []], '0 0 0 0 | 0 0 - | 0 0 - | - 1 0 0 - | - 1 0 0 - | - 1 0 0 - | - 1 0 0 -'); G('no pixel and no image', [], [[3]], [], '0 0 0 0 | 0 0 -')
G('13, twice in a list', SIX, [[8, 8], [8]], [A], '0 6 20 4 | 2 5 250000 | 2 5 250000 | 10 0 1 4 800000 | 10 0 1 4 800000')
G('13, two groups with one class', SIX, [[8], [8, 10]], [], '0 6 20 4 | 2 5 250000 | 3 9 450000'); G('one group twice', SIX, [[12], [12]], [A], '0 6 20 4 | 1 5 250000 | 1 5 250000 | - 3 0 0 0 | - 3 0 0 0')
G('14', [(1, M), (1, M)], [None, [0]], [[1, 3]], '0 2 2 2 | 2 2 1000000 | 0 0 0 | 2 0 2 2 1000000 | - 2 0 0 -')
G('15, a third', [(1, 5), (2, 6)], [[5]], [], '0 2 3 0 | 1 1 333333'); G('15, half a millionth', [(1, 5), (1_999_999, 6)], [[5]], [], '0 2 2000000 0 | 1 1 1'); G('15, less', [(1, 5), (2_000_000, 6)], [[5]], [], '0 2 2000001 0 | 1 1 0')
G('half a millionth of a group', [(1, 5), (1_999_999, 5)], [[5]], [[3, M]], '0 2 2000000 0 | 2 2000000 1000000 | 3 0 1 1 1'); G('less than half a millionth of a group', [(1, 5), (2_000_000, 5)], [[5]], [[3, M]], '0 2 2000001 0 | 2 2000001 1000000 | 3 0 1 1 0')
G('16', [(3, 0), (1, 0)], [None], [[5_000_000, -3_000_000], [-1, -2]], '0 2 4 0 | 2 4 1000000 | 432 0 1 3 750000 | - 3 0 0 0', lo=0, a=864, b=10 ** 7)
one = [(1, 1)]; ONE = '0 1 1 0 | 1 1 1000000 |'
add('17, T and a weight', groups([(0, 1)], [None], [[0]] * 1001), '11'); add('17, n times T', [1, 2_000_000, 1, 501, 0, 0, 0, 1, 1, -1], '11'); G('17, an empty list', one, [[]], [], '11'); G('17, weight and class', [(0, 256)], [None], [], '12')
G('17, limits and a value', one, [None], [[T + 1]], '14', lo=5, hi=4); G('17, a value', one, [None], [[T + 1]], '15'); G('17, a value in no group', one, [[2]], [[T + 1]], '15'); G('17, the value 10^13', one, [None], [[T]], f'{ONE} {T} 0 1 1 1000000')
G('17, least and scale', one, [None], [[0]], '16', least=10 ** 6 + 1, b=0)

# {1 The rings of section 5}
def ring(name, *l, **more): R(name, [s[:4] for s in l], '0 ' + ' '.join(str(s[4]) for s in l), **more)
ring('18', (10 ** 6, 0, 8, 999, 1), (10 ** 6 + 1, 0, 8, 999, 2), (500_000, 0, 8, 999, 0), (500_001, 0, 8, 999, 1))
ring('19', (600_000, 800_000, 8, 999, 1), (-600_000, -800_001, 8, 999, 2), (2 * 10 ** 6, 0, 8, 999, 3), (2 * 10 ** 6 + 1, 0, 8, 999, 0))
ring('20', *((10 ** 6, 0, 8, v, c) for v, c in ((1000, 0), (1001, 0), (M, '-'), (999, 1)))); ring('21', (10 ** 6, 0, 6, 999, 0), (10 ** 6, 0, 6, M, 0), (10 ** 6, 0, M, 1000, 0), (10 ** 6, 0, M, 999, '-'), (0, 0, M, M, 0), (10 ** 6, 0, M, M, '-'))
ring('22', (10 ** 6, 0, 8, 999, '-'), (10 ** 6, 0, 6, 999, 0), (10 ** 6, 0, M, 999, '-'), (0, 0, 8, 999, 0), h=M); ring('23, inner 0', (0, 0, 8, 999, 1), (1, 0, 8, 999, 1), inner=0); ring('23, inner 1', (0, 0, 8, 999, 0), inner=1)
G('24', list(zip([1] * 5, [1, 1, 0, M, 3])), [[1], [2], [3]], [[100, 300, 5, 7, M]], '0 5 5 1 | 2 2 400000 | 0 0 0 | 1 1 200000 | 200 0 2 2 1000000 | - 2 0 0 - | - 3 0 0 0')
spot = [(10 ** 6, 0, 8, 999)]
R('25, R', spot, '21', R=256); R('25, ky and step', spot, '23', ky=0, step=0); R('25, y and class', [(0, 6 * 10 ** 10 + 1, 256, 0)], '25'); R('25, h', spot, '27', h=1_000_001)

# {1 The ends of the ranges of section 2}
G('the word all beside a list', [(2, 0), (3, 255)], [None, [0], [255], [0, 255]], [[7, 9]], '0 2 5 0 | 2 5 1000000 | 1 2 400000 | 1 3 600000 | 2 5 1000000 | 8 0 2 5 1000000 | 7 0 1 2 1000000 | 9 0 1 3 1000000 | 8 0 2 5 1000000')
G('the classes 1 and 254', [(2, 1), (3, 254)], [[1], [254]], [], '0 2 5 0 | 1 2 400000 | 1 3 600000')
for c in (-1, 256, -9999): G(f'the class {c}', [(1, c)], [None], [], '13'); G(f'the class {c} in a list', one, [[c]], [], '13'); G(f'the class {c} as the last of the last list', one, [[1], [1, c]], [], '13')
G('M in a list', one, [[M]], [], '13'); G('M behind a class in a list', one, [[1, M]], [], '13'); G('a wrong class of the last pixel', [(1, 1), (1, 256)], [None], [], '13')
G('a list of 256', [(1, 255), (1, 0)], [[*range(256)]], [], '0 2 2 0 | 2 2 1000000'); G('a list of 256, the last one counts', [(1, 9), (1, 0)], [[0] * 255 + [9]], [], '0 2 2 0 | 2 2 1000000'); G('a list of 255', [(1, 9), (1, 0)], [[0] * 254 + [9]], [], '0 2 2 0 | 2 2 1000000')
G('a list of 257', one, [[0] * 257], [], '11'); G('a list of 257 as the second', one, [[1], [0] * 257], [], '11'); G('an empty list as the second', one, [[1], []], [], '11'); G('an empty list as the first', one, [[], [1]], [], '11')
for k in (-2, -5, M): add(f'the length {k}', changed(groups(one, [None], []), (9, k)), '11')
for w in (1, 2, 10 ** 12 - 1, 10 ** 12): G(f'the weight {w}', [(w, 1)], [None], [[3]], f'0 1 {w} 0 | 1 {w} 1000000 | 3 0 1 {w} 1000000')
for w in (0, -1, 10 ** 12 + 1, M): G(f'the weight {w}', [(w, 1)], [None], [], '12'); G(f'the weight {w} of the last pixel', [(1, 1), (w, 1)], [None], [], '12')
for v in (-T, 1 - T, -9999, -1, 0, 1, T - 1, T): G(f'the value {v}', one, [None], [[v]], f'{ONE} {v} 0 1 1 1000000')
for v in (-T - 1, T + 1): G(f'the value {v} alone', one, [None], [[v]], '15'); G(f'the value {v} in the last image', two, [None], [[1, 1], [1, v]], '15')
G('lo is the largest', one, [None], [[T], [T - 1]], f'{ONE} {T} 0 1 1 1000000 | - 3 0 0 0', lo=T); G('lo is one less', one, [None], [[T - 1], [T - 2]], f'{ONE} {T - 1} 0 1 1 1000000 | - 3 0 0 0', lo=T - 1)
G('hi is the least', one, [None], [[-T], [1 - T]], f'{ONE} {-T} 0 1 1 1000000 | - 3 0 0 0', hi=-T); G('hi is one more', one, [None], [[1 - T], [2 - T]], f'{ONE} {1 - T} 0 1 1 1000000 | - 3 0 0 0', hi=1 - T)
G('lo is one more than the least', one, [None], [[-T], [1 - T]], f'{ONE} - 3 0 0 0 | {1 - T} 0 1 1 1000000', lo=1 - T); G('hi is one less than the largest', one, [None], [[T], [T - 1]], f'{ONE} - 3 0 0 0 | {T - 1} 0 1 1 1000000', hi=T - 1)
for name, more in (('lo too small', dict(lo=-T - 1)), ('lo too large', dict(lo=T + 1)), ('hi too large', dict(hi=T + 1)), ('hi too small', dict(hi=-T - 1)), ('lo above hi', dict(lo=1, hi=0)), ('lo missing', dict(lo=M)), ('hi missing', dict(hi=M))): G(name, one, [None], [], '14', **more)
large = [(1, 1), (999_999, 1)]; LARGE = '0 2 1000000 0 | 2 1000000 1000000 |'
G('least 0', large, [None], [[5, M]], f'{LARGE} 5 0 1 1 1', least=0); G('least 1', large, [None], [[5, M]], f'{LARGE} 5 0 1 1 1', least=1); G('least 2', large, [None], [[5, M]], f'{LARGE} - 4 1 1 1', least=2)
G('least 1 and less than that', [(1, 1), (10 ** 6, 1)], [None], [[5, M]], '0 2 1000001 0 | 2 1000001 1000000 | - 4 1 1 1', least=1)
G('least 999,999', large, [None], [[M, 5]], f'{LARGE} 5 0 1 999999 999999', least=999_999); G('least 1,000,000', large, [None], [[M, 5]], f'{LARGE} - 4 1 999999 999999', least=10 ** 6)
for v in (-1, 10 ** 6 + 1): G(f'least {v}', one, [None], [], '16', least=v)
for a in (1, 2, 10 ** 9 - 1, 10 ** 9): G(f'a = {a}', one, [None], [[3], [T], [-T]], f'{ONE} {3 * a} 0 1 1 1000000 | {a * T} 0 1 1 1000000 | {-a * T} 0 1 1 1000000', a=a)
G('b = 2', one, [None], [[3], [-3], [2]], f'{ONE} 2 0 1 1 1000000 | -1 0 1 1 1000000 | 1 0 1 1 1000000', b=2)
G('b = 10^12', one, [None], [[T], [5 * 10 ** 11], [5 * 10 ** 11 - 1], [-5 * 10 ** 11], [-5 * 10 ** 11 - 1]], f'{ONE} 10 0 1 1 1000000 | 1 0 1 1 1000000 | 0 0 1 1 1000000 | 0 0 1 1 1000000 | -1 0 1 1 1000000', b=10 ** 12)
G('b = 10^12 - 1', one, [None], [[5 * 10 ** 11 - 1], [5 * 10 ** 11]], f'{ONE} 0 0 1 1 1000000 | 1 0 1 1 1000000', b=10 ** 12 - 1)
G('a and b at their ends', one, [None], [[T], [1]], f'{ONE} 10000000000 0 1 1 1000000 | 0 0 1 1 1000000', a=10 ** 9, b=10 ** 12)
for name, more in (('a = 0', dict(a=0)), ('a = 10^9 + 1', dict(a=10 ** 9 + 1)), ('b = 0', dict(b=0)), ('b = 10^12 + 1', dict(b=10 ** 12 + 1)), ('a = -1', dict(a=-1)), ('b = -1', dict(b=-1))): G(name, one, [None], [], '17', **more)
G('300 groups', [(1, 7)], [[7]] + [[8]] * 298 + [[7]], [], '0 1 1 0 | 1 1 1000000 |' + '0 0 0 |' * 298 + '1 1 1000000'); G('299 groups', [(1, 7)], [[8]] * 298 + [[7]], [], '0 1 1 0 |' + '0 0 0 |' * 298 + '1 1 1000000')
G('301 groups', one, [None] * 301, [], '11'); G('no group', one, [], [], '11'); G('no group and a wrong weight', [(0, 1)], [], [], '11')
G('1,000 images', one, [None], [[k] for k in range(1000)], ONE + '|'.join(f'{k} 0 1 1 1000000' for k in range(1000))); G('999 images', one, [None], [[k] for k in range(999)], ONE + '|'.join(f'{k} 0 1 1 1000000' for k in range(999))); G('1,001 images', one, [None], [[0]] * 1001, '11')
head = lambda n, g, t: [1, n, g, t, 0, 0, 0, 1, 1]
for name, l, want in (('n = -1', head(-1, 1, 0), '11'), ('n = 10,000,001', head(10 ** 7 + 1, 1, 0), '11'), ('n = 10,000,000 without its pixels', head(10 ** 7, 1, 0) + [-1], '2'), ('G = -1', head(0, -1, 0), '11'), ('T = -1', head(0, 1, -1), '11'),
    ('n T = 10^9 without its images', head(10 ** 6, 1, 1000) + [-1], '2'), ('n T = 10^9 + 1,000', head(10 ** 6 + 1, 1, 1000) + [-1], '11'), ('n T = 10^9 with the largest n', head(10 ** 7, 1, 100) + [-1], '2'), ('n T above 10^9 with the largest n', head(10 ** 7, 1, 101) + [-1], '11'), ('n is missing', head(M, 1, 0), '11'), ('all sizes huge', head(2 ** 62, 2 ** 62, 2 ** 62), '11')): add(name, l, want)
G('0, 1, 2 and 3 pixels: 1', [(5, 3)], [[3]], [[8]], '0 1 5 0 | 1 5 1000000 | 8 0 1 5 1000000'); G('3 pixels, one weight each', [(1, 3), (2, 3), (4, 3)], [[3]], [[1, 0, 0], [0, 1, 0], [0, 0, 1], [7, 7, 7]], '0 3 7 0 | 3 7 1000000 | 0 0 3 7 1000000 | 0 0 3 7 1000000 | 1 0 3 7 1000000 | 7 0 3 7 1000000')
G('three groups and three images', [(1, 1), (1, 2), (1, 3)], [[1], [2], [3]], [[1, 2, 3], [4, 5, 6], [7, 8, 9]], '0 3 3 0 |' + '1 1 333333 |' * 3 + '|'.join(f'{v} 0 1 1 1000000' for v in (1, 4, 7, 2, 5, 8, 3, 6, 9)))
G('sums beyond 64 bits', [(10 ** 12, 1)] * 3, [None], [[T] * 3, [T, T, -T]], f'0 3 {3 * 10 ** 12} 0 | 3 {3 * 10 ** 12} 1000000 | {T} 0 3 {3 * 10 ** 12} 1000000 | 3333333333333 0 3 {3 * 10 ** 12} 1000000')

# {1 The ends of the ranges of section 3}  In [near] one unit is 10^-9 mm to the east, so 180 degrees are 180 mm.
near = dict(kx=1, ky=1, inner=0, step=1)
ring('x at its ends', (18 * 10 ** 10, 0, 8, 0, 180), (18 * 10 ** 10 - 1, 0, 8, 0, 180), (179 * 10 ** 9, 0, 8, 0, 179), (-18 * 10 ** 10, 0, 8, 0, 180), (1 - 18 * 10 ** 10, 0, 8, 0, 180), R=255, **near)
ring('y at its ends', (0, 6 * 10 ** 10, 8, 0, 60), (0, 6 * 10 ** 10 - 1, 8, 0, 60), (0, 59 * 10 ** 9, 8, 0, 59), (0, -6 * 10 ** 10, 8, 0, 60), (0, 1 - 6 * 10 ** 10, 8, 0, 60), R=255, **near)
for s in (1, -1):
    ring(f'px at its end {s}', (0, 0, 8, 0, 180), (-s * 10 ** 9, 0, 8, 0, 181), (s * 18 * 10 ** 10, 0, 8, 0, 1), R=255, px=s * 18 * 10 ** 10, **near); ring(f'px beside its end {s}', (-s, 0, 8, 0, 180), (-s - s * 10 ** 9, 0, 8, 0, 181), R=255, px=s * (18 * 10 ** 10 - 1), **near)
    ring(f'py at its end {s}', (0, 0, 8, 0, 60), (0, -s * 10 ** 9, 8, 0, 61), (0, s * 6 * 10 ** 10, 8, 0, 1), R=255, py=s * 6 * 10 ** 10, **near); ring(f'py beside its end {s}', (0, -s, 8, 0, 60), (0, -s - s * 10 ** 9, 8, 0, 61), R=255, py=s * (6 * 10 ** 10 - 1), **near)
    R(f'px beyond its end {s}', spot, '22', px=s * (18 * 10 ** 10 + 1)); R(f'py beyond its end {s}', spot, '22', py=s * (6 * 10 ** 10 + 1)); R(f'x beyond its end {s}', spot + [(s * (18 * 10 ** 10 + 1), 0, 8, 0)], '25'); R(f'y beyond its end {s}', spot + [(0, s * (6 * 10 ** 10 + 1), 8, 0)], '25')
ring('across the whole map', (-18 * 10 ** 10, -6 * 10 ** 10, 8, 0, 190), px=18 * 10 ** 10, py=6 * 10 ** 10, R=190, kx=1, ky=1, inner=0, step=2)  # 360 and 120: 379.47, and 190 times 2 is 380
for k in ('kx', 'ky'):
    p = lambda d, c: (d, 0, 8, 0, c) if k == 'kx' else (0, d, 8, 0, c); rest = dict(kx=1, ky=1, step=1, R=3)
    ring(f'{k} = 1', p(2 * 10 ** 9, 2), p(2 * 10 ** 9 + 1, 3), **{**rest, 'inner': 0}); ring(f'{k} = 2', p(10 ** 9, 2), p(10 ** 9 + 1, 3), **{**rest, 'inner': 0, k: 2})
    # 112,000,000 times 8,000,009 is 896,001,008,000,000, a little more than 896,001 mm. With one less it is a little less.
    ring(f'{k} = 112,000,000', p(8_000_009, 2), **{**rest, 'inner': 896_000, k: 112_000_000}); ring(f'{k} = 111,999,999', p(8_000_009, 1), **{**rest, 'inner': 896_000, k: 111_999_999})
    for v in (0, -1, 112_000_001): R(f'{k} = {v}', spot, '23', **{k: v})
ring('inner = 1', (10, 0, 8, 0, 0), (11, 0, 8, 0, 1), (20, 0, 8, 0, 1), (21, 0, 8, 0, 2), inner=1, step=1); ring('inner = 0', (10, 0, 8, 0, 1), (11, 0, 8, 0, 2), inner=0, step=1)
ring('one step beyond the inner circle', (10 ** 9, 0, 8, 0, 0), (10 ** 9 + 1, 0, 8, 0, 1), (2 * 10 ** 9, 0, 8, 0, 1), (2 * 10 ** 9 + 1, 0, 8, 0, 2), kx=1, ky=1, inner=1, step=1); ring('one step beyond an inner circle of 179', (0, 0, 8, 0, 0), (179 * 10 ** 9, 0, 8, 0, 0), (179 * 10 ** 9 + 1, 0, 8, 0, 1), kx=1, ky=1, inner=179, step=1)
ring('inner = 10,000,000', (10 ** 8, 0, 8, 0, 0), (10 ** 8 + 1, 0, 8, 0, 1), inner=10 ** 7, step=1); ring('inner = 9,999,999', (10 ** 8, 0, 8, 0, 1), (10 ** 8 - 10, 0, 8, 0, 0), (10 ** 8 + 1, 0, 8, 0, 2), inner=10 ** 7 - 1, step=1)
ring('step = 2', (20, 0, 8, 0, 1), (21, 0, 8, 0, 2), inner=0, step=2); ring('step = 10,000,000', (10 ** 8, 0, 8, 0, 1), (10 ** 8 + 1, 0, 8, 0, 2), inner=0, step=10 ** 7); ring('step = 9,999,999', (10 ** 8 - 10, 0, 8, 0, 1), (10 ** 8, 0, 8, 0, 2), inner=0, step=10 ** 7 - 1)
for v in (-1, 10 ** 7 + 1): R(f'inner = {v}', spot, '24', inner=v)
for v in (0, -1, 10 ** 7 + 1): R(f'step = {v}', spot, '24', step=v)
ring('R = 255', (256 * 10 ** 8, 0, 8, 0, 255), (256 * 10 ** 8 + 1, 0, 8, 0, 0), (255 * 10 ** 8, 0, 8, 0, 254), inner=10 ** 7, step=10 ** 7, R=255); ring('R = 254', (256 * 10 ** 8, 0, 8, 0, 0), (255 * 10 ** 8, 0, 8, 0, 254), inner=10 ** 7, step=10 ** 7, R=254)
ring('R = 1', (10 ** 6, 0, 8, 0, 1), (10 ** 6 + 1, 0, 8, 0, 0), R=1); ring('R = 2', (15 * 10 ** 5, 0, 8, 0, 2), (15 * 10 ** 5 + 1, 0, 8, 0, 0), R=2); R('R = 0', spot, '21', R=0); R('R = -1', spot, '21', R=-1)
ring('heights at their ends', (10 ** 6, 0, 8, -100_000, 0), (10 ** 6, 0, 8, -99_999, 0), h=-100_000); ring('h is one more than the least', (10 ** 6, 0, 8, -100_000, 1), (10 ** 6, 0, 8, -99_999, 0), h=-99_999)
ring('h is the largest', (10 ** 6, 0, 8, 10 ** 6, 0), (10 ** 6, 0, 8, 10 ** 6 - 1, 1), h=10 ** 6); ring('h is one less than the largest', (10 ** 6, 0, 8, 10 ** 6 - 1, 0), (10 ** 6, 0, 8, 10 ** 6, 0), (10 ** 6, 0, 8, 10 ** 6 - 2, 1), h=10 ** 6 - 1)
ring('heights below 0', (10 ** 6, 0, 8, -6, 1), (10 ** 6, 0, 8, -5, 0), (10 ** 6, 0, 8, -4, 0), h=-5); ring('h = -1', (10 ** 6, 0, 8, -2, 1), (10 ** 6, 0, 8, -1, 0), h=-1); ring('h = -9999', (10 ** 6, 0, 8, -10_000, 1), (10 ** 6, 0, 8, -9999, 0), h=-9999); ring('h = 0', (10 ** 6, 0, 8, -1, 1), (10 ** 6, 0, 8, 0, 0), h=0)
ring('no height with h at its least', (10 ** 6, 0, 8, M, '-'), h=-100_000)
for v in (-100_001, 10 ** 6 + 1): R(f'h = {v}', spot, '27', h=v); R(f'the height {v}', spot + [(0, 0, 8, v)], '27')
ring('the classes 0 and 255 are wanted', (10 ** 6, 0, 0, 0, 1), (10 ** 6, 0, 255, 0, 1), (10 ** 6, 0, 1, 0, 0), (10 ** 6, 0, 254, 0, 0), wanted=(0, 255)); ring('the classes 1 and 254 are wanted', (10 ** 6, 0, 1, 0, 1), (10 ** 6, 0, 254, 0, 1), (10 ** 6, 0, 0, 0, 0), wanted=(1, 254))
ring('all classes are wanted', (10 ** 6, 0, 7, 0, 1), (10 ** 6, 0, M, 0, '-'), wanted=range(256)); ring('256 wanted, the last one counts', (10 ** 6, 0, 7, 0, 1), wanted=[8] * 255 + [7]); ring('one class is wanted', (10 ** 6, 0, 8, 0, 1), (10 ** 6, 0, 9, 0, 0), wanted=[8]); ring('three are wanted', (10 ** 6, 0, 1, 0, 1), (10 ** 6, 0, 2, 0, 1), (10 ** 6, 0, 3, 0, 1), (10 ** 6, 0, 4, 0, 0), wanted=(1, 2, 3))
R('no class is wanted', spot, '21', wanted=()); R('257 are wanted', spot, '21', wanted=[8] * 257)
for c in (-1, 256): R(f'class {c}', spot + [(0, 0, c, 0)], '26'); R(f'class {c} is wanted', spot, '26', wanted=(8, c))
R('M is wanted', spot, '26', wanted=(8, M)); R('no pixel', [], '0'); R('no pixel and a wrong height of the point', [], '27', h=10 ** 6 + 1)
for name, l, want in (('n = -1', [2, -1, 3, 1, 0, 0, 0, 1, 1, 0, 1, 8], '21'), ('n = 10,000,001', [2, 10 ** 7 + 1, 3, 1, 0, 0, 0, 1, 1, 0, 1, 8], '21'), ('n = 10,000,000 without its pixels', [2, 10 ** 7, 3, 1, 0, 0, 0, 1, 1, 0, 1, 8], '2')): add('rings, ' + name, l, want)
ring('the same distance all round', *((x * a, y * b, 8, 0, 1) for x, y in ((600_000, 800_000), (800_000, 600_000), (10 ** 6, 0), (0, 10 ** 6)) for a in (1, -1) for b in (1, -1)))
ring('kx and ky differ', (2 * 10 ** 6, 0, 8, 0, 1), (0, 2 * 10 ** 6, 8, 0, 3), kx=5 * 10 ** 7, ky=10 ** 8); ring('the point is not at 0', (77 * 10 ** 9 + 10 ** 6, 13 * 10 ** 9, 8, 0, 1), (77 * 10 ** 9, 13 * 10 ** 9 + 10 ** 6 + 1, 8, 0, 2), (0, 0, 8, 0, 0), px=77 * 10 ** 9, py=13 * 10 ** 9)

# {1 Two reasons at once}  Each reason with the next in the order of the rule, and with the length of the file, which comes behind the sizes.
good = groups([(1, 1)], [[1]], [[5]]); add('a good question', good, '0 1 1 0 | 1 1 1000000 | 5 0 1 1 1000000')  # 0 to 8, then 9 the length, 10 the class of the list, 11 the weight, 12 the class, 13 the value
places = dict(weight=(11, 0), class_=(12, 256), listed=(10, 256), lo=(4, T + 1), value=(13, T + 1), least=(6, -1), a=(7, 0), b=(8, 0)); order = [('weight', 12), ('class_', 13), ('lo', 14), ('value', 15), ('least', 16), ('a', 17)]
for (p, c), (q, d) in zip(order, order[1:]): add(f'groups: {p} and {q}', changed(good, places[p], places[q]), str(c)); add(f'groups: {q} alone', changed(good, places[q]), str(d))
for p, q, c in (('weight', 'listed', 12), ('listed', 'lo', 13), ('least', 'b', 16)): add(f'groups: {p} and {q}', changed(good, places[p], places[q]), str(c))
add('groups: b alone', changed(good, places['b']), '17'); add('groups: a number less and a wrong weight', changed(good, places['weight'])[:-1], '2'); add('groups: a number more', good + [0], '2'); add('groups: a number less', good[:-1], '2'); add('groups: a size and the length', changed(good, (3, 1001))[:-1], '11'); add('groups: a list and the length', changed(good, (9, 0)), '11')
add('groups: no room for the lists', head(0, 2, 0) + [-1], '2'); add('groups: no room for the lists, and one is wrong', head(0, 3, 0) + [0, -1], '2'); add('groups: nine numbers', head(0, 1, 0), '2'); add('groups: eight numbers', head(0, 1, 0)[:8], '1')
nice = rings([(10 ** 6, 0, 8, 999)], wanted=[8]); add('a good question about rings', nice, '0 1')  # 0 to 10, then 11 the wanted class, 12 x, 13 y, 14 the class, 15 the height
places = dict(px=(4, 18 * 10 ** 10 + 1), py=(5, 6 * 10 ** 10 + 1), kx=(7, 0), ky=(8, 0), inner=(9, -1), step=(10, 0), x=(12, 18 * 10 ** 10 + 1), y=(13, 6 * 10 ** 10 + 1), class_=(14, 256), wanted=(11, 256), h=(6, 10 ** 6 + 1), height=(15, 10 ** 6 + 1))
order = [('px', 'py', 22), ('kx', 'ky', 23), ('inner', 'step', 24), ('x', 'y', 25), ('class_', 'wanted', 26), ('h', 'height', 27)]
for p, q, c in order: add(f'rings: {p} alone', changed(nice, places[p]), str(c)); add(f'rings: {q} alone', changed(nice, places[q]), str(c))
for k, l in enumerate(order[:-1]):
    for p in l[:2]:
        for q in order[k + 1][:2]: add(f'rings: {p} and {q}', changed(nice, places[p], places[q]), str(l[2]))
add('rings: a number less and a wrong point', changed(nice, places['px'])[:-1], '2'); add('rings: a number more', nice + [0], '2'); add('rings: a size and the length', changed(nice, (2, 256))[:-1], '21'); add('rings: eleven numbers', nice[:11], '2'); add('rings: ten numbers', nice[:10], '1')
for v in (0, 3, 4, 5, -1, M, 257, 2 ** 62): add(f'the question {v}', changed(good, (0, v)), '1')

# {1 Each refusal with the other arguments empty, missing or of another kind}  What is wrong is refused also where nothing would need it.
nothing = {'no pixel': dict(pixels=[], images=[[]]), 'no pixel and no image': dict(pixels=[], images=[]), 'no image': dict(pixels=one, images=[]), 'no class': dict(pixels=[(1, M)], images=[[0]]), 'no value': dict(pixels=one, images=[[M]]), 'no member': dict(pixels=[(1, 9)], images=[[0]])}
for where, q in nothing.items():
    for l_ in ([None], [[1]], [None, [1]]):
        said = f'{where}, {"all" if l_ == [None] else "a list" if len(l_) == 1 else "both"}'
        for name, more, want in (('lo', dict(lo=-T - 1), 14), ('lo missing', dict(lo=M), 14), ('hi', dict(hi=T + 1), 14), ('hi missing', dict(hi=M), 14), ('lo above hi', dict(lo=1, hi=0), 14), ('least -1', dict(least=-1), 16), ('least too large', dict(least=10 ** 6 + 1), 16), ('least missing', dict(least=M), 16),
            ('a = 0', dict(a=0), 17), ('a too large', dict(a=10 ** 9 + 1), 17), ('a missing', dict(a=M), 17), ('b = 0', dict(b=0), 17), ('b too large', dict(b=10 ** 12 + 1), 17), ('b missing', dict(b=M), 17)): G(f'{name}: {said}', q['pixels'], l_, q['images'], str(want), **more)
        for c in (-1, 256, M): G(f'the class {c} in a list behind: {said}', q['pixels'], l_ + [[1, c]], q['images'], '13')
        for w in (0, 10 ** 12 + 1, M):
            if q['pixels']: G(f'the weight {w}: {said}', [(w, q['pixels'][0][1])], l_, q['images'], '12')
        for v in (-T - 1, T + 1):
            if q['pixels'] and q['images']: G(f'the value {v}: {said}', q['pixels'], l_, [[v]], '15'); G(f'the value {v} before: {said}', q['pixels'], l_, [[v]] + q['images'], '15')
        if q['pixels']: G(f'a pixel of the class 256 behind: {said}', q['pixels'] + [(1, 256)], l_, [i + [0] for i in q['images']], '13')
    for k in (0, -2, 257, M): add(f'the length {k}: {where}', changed(groups(q['pixels'], [None], q['images']), (9, k)), '11')
    for g in (0, 301): G(f'{g} groups: {where}', q['pixels'], [None] * g, q['images'], '11')
for t in (-1, 1001, M): add(f'T = {t} and no pixel', head(0, 1, t) + [-1], '11')
for n in (-1, 10 ** 7 + 1, M): add(f'n = {n} and an image', head(n, 1, 1) + [-1], '11')
# 1,000,000,001 is 7 times 11, 13, 19 and 52,579, so it is 133 images of 7,518,797 pixels, or 143, 209 and 247 of others. One pixel less is no Size.
for t in (133, 143, 209, 247): add(f'n T = 10^9 + 1, {t} images', head((10 ** 9 + 1) // t, 1, t) + [-1], '11'); add(f'n T below 10^9, {t} images', head((10 ** 9 + 1) // t - 1, 1, t) + [-1], '2')
spots = {'no pixel': [], 'the point': [(0, 0, 8, 0)], 'far away': [(10 ** 9, 0, 8, 0)], 'a class that is not wanted': [(10 ** 6, 0, 6, 0)], 'no class': [(10 ** 6, 0, M, 0)], 'no height': [(10 ** 6, 0, 8, M)], 'nothing known': [(10 ** 6, 0, M, M)]}
for where, l_ in spots.items():
    for h in (1000, M):
        said = f'{where}, h {"missing" if h == M else h}'
        for k, v, want in (('R', 0, 21), ('R', 256, 21), ('R', M, 21), ('px', -18 * 10 ** 10 - 1, 22), ('px', 18 * 10 ** 10 + 1, 22), ('px', M, 22), ('py', -6 * 10 ** 10 - 1, 22), ('py', 6 * 10 ** 10 + 1, 22), ('py', M, 22), ('kx', 0, 23), ('kx', 112_000_001, 23), ('kx', M, 23), ('ky', 0, 23), ('ky', 112_000_001, 23), ('ky', M, 23),
            ('inner', -1, 24), ('inner', 10 ** 7 + 1, 24), ('inner', M, 24), ('step', 0, 24), ('step', 10 ** 7 + 1, 24), ('step', M, 24), ('wanted', (8, -1), 26), ('wanted', (256, 8), 26), ('wanted', (M,), 26), ('wanted', (), 21), ('wanted', [8] * 257, 21)): R(f'{k} is {str(v)[:20]}: {said}', l_, str(want), **{'h': h, k: v})
        for j, s in enumerate(l_):
            for k, v, want in ((0, 18 * 10 ** 10 + 1, 25), (0, -18 * 10 ** 10 - 1, 25), (0, M, 25), (1, 6 * 10 ** 10 + 1, 25), (1, -6 * 10 ** 10 - 1, 25), (1, M, 25), (2, -1, 26), (2, 256, 26), (3, -100_001, 27), (3, 10 ** 6 + 1, 27)): R(f'number {k} of the pixel is {v}: {said}', [changed(s, (k, v))], str(want), h=h)
    for h in (-100_001, 10 ** 6 + 1): R(f'h = {h}: {where}', l_, '27', h=h)

# {1 Series with class maps}  For each map open, and for each group m, S, share and S in the other unit; then for each image each group with the five figures.
def series(weights, lists, maps, images, names, unit=(1, 1), **more):
    q = groups([(w, 0) for w in weights], lists, images, **more); s = len(q) - len(weights) * (1 + len(images)); return [3, len(maps), *unit, *q[:s], *(c for m in maps for c in m), *q[s + len(weights):], *names]
def S(name, *l, **more): add('series: ' + name, series(*l[:-1], **more), l[-1])
SW = [4, 4, 2, 1, 4, 5]; Y1, Y2 = [8, 10, 6, 8, M, 12], [10, M, 8, 8, 12, 6]; YEARS = '0 6 20 | 4 3 9 450000 5 1 5 250000 3 | 4 3 7 350000 4 1 4 200000 2 |'
# With the second map A has 4 times 10 and 2 times 30, so 100 / 6 = 16.67, and 6 of 7 are known. B has 4 times -3, 0 and 7, so -5 / 7.
S('each image names the other map', SW, [CROPS, [12]], [Y1, Y2], [A, B], [2, 1], YEARS + '17 0 2 6 857143 | 40 0 1 4 1000000 | -1 0 2 5 555556 | - 3 0 0 0', unit=(1, 2))
S('each image names its map', SW, [CROPS, [12]], [Y1, Y2], [A, B], [1, 2], YEARS + '15 0 2 8 888889 | - 3 0 0 0 | -1 0 3 7 1000000 | 5 0 1 4 1000000', unit=(1, 2))
S('both name one map', SW, [CROPS, [12]], [Y1, Y2], [A, B], [2, 2], YEARS + '17 0 2 6 857143 | 40 0 1 4 1000000 | -1 0 3 7 1000000 | 5 0 1 4 1000000', unit=(1, 2))
S('no image', SW, [CROPS, [12]], [Y1, Y2], [], [], YEARS, unit=(1, 2)); S('a map that no image names', SW, [CROPS, [12]], [Y1, Y2], [B], [1], YEARS + '-1 0 2 5 555556 | - 3 0 0 0', unit=(1, 2))
S('limits, least and scale hold in each image', SW, [CROPS], [Y1, Y2], [A, B], [2, 1], '0 6 20 | 4 3 9 450000 9 | 4 3 7 350000 7 | - 4 1 4 571429 | - 4 1 1 111111', lo=1, hi=10, least=600_000, a=2)
S('no pixel', [], [None], [[], []], [[]], [2], '0 0 0 | 0 0 0 - 0 | 0 0 0 - 0 | - 1 0 0 -'); S('no pixel and no image', [], [[3]], [[]], [], [], '0 0 0 | 0 0 0 - 0')
S('1,000 maps', [1], [[7]], [[7]] * 999 + [[M]], [[5], [5]], [1000, 999], '0 1 1 |' + '0 1 1 1000000 1 |' * 999 + '1 0 0 0 0 | - 2 0 0 - | 5 0 1 1 1000000')
# 0.001 ha are 100,000 cm2. A half goes up, and it is the sum that is rounded: 30,000 cm2 twice are 0.6.
HA = (1, 100_000)
for w, want in ((49_999, 0), (50_000, 1), (149_999, 1), (150_000, 2), (10 ** 12, 10 ** 7)): S(f'{w} cm2 in 0.001 ha', [w], [None], [[1]], [], [], f'0 1 {w} | 0 1 {w} 1000000 {want}', unit=HA)
S('the sum is rounded and not each weight', [30_000] * 2, [[1]], [[1, 1], [1, 2]], [], [], '0 2 60000 | 0 2 60000 1000000 1 | 0 1 30000 500000 0', unit=HA)
for a_, b_, want in ((1, 1, 7), (10 ** 9, 1, 7 * 10 ** 9), (10 ** 9 - 1, 1, 7 * 10 ** 9 - 7), (1, 10 ** 12, 0), (10 ** 9, 10 ** 9, 7), (2, 3, 5), (1, 14, 1), (1, 15, 0)): S(f"a' = {a_} and b' = {b_}", [7], [None], [[1]], [], [], f'0 1 7 | 0 1 7 1000000 {want}', unit=(a_, b_))
S("a' and b' at their ends", [10 ** 12], [None], [[1]], [], [], f'0 1 {10 ** 12} | 0 1 {10 ** 12} 1000000 {10 ** 9}', unit=(10 ** 9, 10 ** 12)); S("b' = 10^12 - 1", [10 ** 12 - 1], [None], [[1]], [], [], f'0 1 {10 ** 12 - 1} | 0 1 {10 ** 12 - 1} 1000000 1', unit=(1, 10 ** 12 - 1))
for where, (w, c, i) in {'no pixel': ([], [], [[]]), 'no pixel and no image': ([], [], []), 'no image': ([1], [1], []), 'no class': ([1], [M], [[0]]), 'no value': ([1], [1], [[M]])}.items():
    y = [1] * len(i)
    for k in (0, -1, 1001, M): add(f'series: C = {k}, {where}', changed(series(w, [None], [c], i, y), (1, k)), '11')
    for u in ((0, 1), (-1, 1), (10 ** 9 + 1, 1), (M, 1), (1, 0), (1, -1), (1, 10 ** 12 + 1), (1, M)): S(f"a' and b' are {u}, {where}", w, [None], [c], i, y, '19', unit=u)
    for v in (0, 2, -1, M):
        if i: S(f'an image names the map {v}, {where}', w, [None], [c], i, [v], '18'); S(f'the last image names the map {v + (v == 2)} of 2, {where}', w, [[1]], [c, c], i * 2, [2, v + (v == 2)], '18')
    for name, more, want in (('lo', dict(lo=M), 14), ('hi', dict(hi=T + 1), 14), ('least', dict(least=-1), 16), ('a', dict(a=0), 17), ('b', dict(b=0), 17)): S(f'{name}, {where}', w, [None], [c, c], i, y, str(want), **more)
    for g in (0, 301): S(f'{g} groups, {where}', w, [None] * g, [c], i, y, '11')
    for c_ in (-1, 256, M): S(f'the class {c_} in a list, {where}', w, [[1, c_]], [c, c], i, y, '13')
    if w:
        for k in (0, 10 ** 12 + 1, M): S(f'the weight {k}, {where}', [k], [None], [c, c], i, y, '12')
        for c_ in (-1, 256): S(f'the class {c_} in the first map, {where}', w, [None], [[c_], c], i, y, '13'); S(f'the class {c_} in the last map, which no image names, {where}', w, [None], [c, [c_]], i, y, '13')
        for v in (-T - 1, T + 1):
            if i: S(f'the value {v}, {where}', w, [None], [c, c], [[v]], y, '15')
long_series = lambda n, t, c: [3, c, 1, 1, *head(n, 1, t), -1]
for name, l, want in (('C n = 10^9 + 1', long_series(7_518_797, 0, 133), '11'), ('C n = 10^9 + 1 with 247 maps', long_series(4_048_583, 1, 247), '11'), ('C n = 10^9 without its maps', long_series(10 ** 6, 0, 1000), '2'), ('C n = 10^9 with the largest n', long_series(10 ** 7, 0, 100), '2'), ('C n above 10^9 with the largest n', long_series(10 ** 7, 0, 101), '11'), ('n T = 10^9 + 1', long_series(7_518_797, 133, 1), '11'),
    ('n = -1', long_series(-1, 0, 1), '11'), ('n = 10,000,001', long_series(10 ** 7 + 1, 0, 1), '11'), ('T = 1,001', long_series(0, 1001, 1), '11'), ('T = -1', long_series(0, -1, 1), '11'), ('twelve numbers', [3, 1, 1, 1, *head(0, 1, 0)][:12], '1'), ('thirteen numbers', [3, 1, 1, 1, *head(0, 1, 0)], '2'), ('rings behind it', [3, 1, 1, 1, *rings([])], '1')): add('series: ' + name, l, want)
for g in (299, 300): S(f'{g} groups', [1], [[7]] * g, [[7]], [], [], '0 1 1 | 0' + ' | 1 1 1000000 1' * g)
for t in (999, 1000): S(f'{t} images', [1], [None], [[7]], [[k] for k in range(t)], [1] * t, '0 1 1 | 0 1 1 1000000 1' + ''.join(f' | {k} 0 1 1 1000000' for k in range(t)))
for k in (255, 256): S(f'a list of {k}', [1], [[8] * (k - 1) + [7]], [[7], [6]], [], [], '0 1 1 | 0 1 1 1000000 1 | 0 0 0 0 0')
add('series: n T = 10^9 without its images', long_series(10 ** 6, 1000, 1), '2')
nice = series([1], [[1]], [[1]], [[5]], [1]); add('series: a good question', nice, '0 1 1 | 0 1 1 1000000 1 | 5 0 1 1 1000000')  # 4 to 12 the first nine of question 1, 13 a length, 14 a class of the list, 15 the weight, 16 the class, 17 the value, 18 the map
order = [((1, 0), 11), ((15, 0), 12), ((16, 256), 13), ((8, T + 1), 14), ((17, T + 1), 15), ((10, -1), 16), ((11, 0), 17), ((18, 0), 18), ((2, 0), 19)]
for (p, c), (q, d) in zip(order, order[1:]): add(f'series: {c} and {d}', changed(nice, p, q), str(c)); add(f'series: {c} alone', changed(nice, p), str(c))
add('series: 19 alone', changed(nice, (2, 0)), '19'); add('series: 12 and a class of a list', changed(nice, (15, 0), (14, 256)), '12'); add('series: a class of a list and 14', changed(nice, (14, 256), (8, T + 1)), '13')
for v in (0, 4, 5): add(f'series: the question is {v}', changed(nice, (0, v)), '1')
add('series: a number less', nice[:-1], '2'); add('series: a number more', nice + [1], '2'); add('series: a number less and a wrong weight', changed(nice, (15, 0))[:-1], '2'); add('series: C and the length', changed(nice, (1, 0))[:-1], '11'); add('series: a length and the length of the file', changed(nice, (13, 257))[:-1], '11'); add('series: two maps are said, and one is there', changed(nice, (1, 2)), '2')

# {1 Rings with their groups}  The numbers of question 2, then those of question 1 without its classes: the answer is that of question 1 with the codes as classes.
def both(spots, weights, lists, images, ring={}, **more):
    q = groups([(w, 0) for w in weights], lists, images, **more); s = len(q) - len(weights) * len(images); return [4, *rings(spots, **ring), *q[:s - len(weights)], *q[s:]]
def D(name, *l, **more): add('both: ' + name, both(*l[:-1], **more), l[-1])
first, none, third, open_ = (10 ** 6, 0, 8, 999), (0, 0, 8, 0), (2 * 10 ** 6, 0, 8, 999), (10 ** 6, 0, 8, M); FIVE = [first, first, none, open_, third]
D('24', FIVE, [1] * 5, [[1], [2], [3]], [[100, 300, 5, 7, M]], '0 5 5 1 | 2 2 400000 | 0 0 0 | 1 1 200000 | 200 0 2 2 1000000 | - 2 0 0 - | - 3 0 0 0')
D('24 without an image', FIVE, [1] * 5, [[1], [2], [3]], [], '0 5 5 1 | 2 2 400000 | 0 0 0 | 1 1 200000'); D('the pixels in no ring, and all', FIVE, [1, 2, 3, 4, 5], [[0], None, [1, 3]], [[1, 1, 7, 7, 1]], '0 5 15 4 | 1 3 200000 | 5 15 1000000 | 3 8 533333 | 7 0 1 3 1000000 | 4 0 5 15 1000000 | 1 0 3 8 1000000')
D('h is missing', [first, none], [1, 2], [[1], [0]], [[5, 6]], '0 2 3 1 | 0 0 0 | 1 2 666667 | - 2 0 0 - | 6 0 1 2 1000000', ring=dict(h=M)); D('no pixel', [], [], [None, [1]], [[]], '0 0 0 0 | 0 0 - | 0 0 - | - 1 0 0 - | - 1 0 0 -')
D('ring 255', [(256 * 10 ** 8, 0, 8, 0), (255 * 10 ** 8, 0, 8, 0)], [1, 1], [[255], [254]], [[3, 4]], '0 2 2 0 | 1 1 500000 | 1 1 500000 | 3 0 1 1 1000000 | 4 0 1 1 1000000', ring=dict(inner=10 ** 7, step=10 ** 7, R=255)); D('a group of a ring that is not there', [first], [1], [[4], [256 - 1]], [], '0 1 1 0 | 0 0 0 | 0 0 0')
D('limits, least and scale', [first, first], [1, 3], [[1]], [[10, 20], [30, 31]], '0 2 4 0 | 2 4 1000000 | - 4 1 1 250000 | - 3 0 0 0', lo=5, hi=10, least=500_000, a=3); D('a scale', [first, first], [1, 3], [[1]], [[10, 20]], '0 2 4 0 | 2 4 1000000 | 26 0 2 4 1000000', a=3, b=2)
for where, l_ in spots.items():
    n = len(l_); w = [1] * n; i = [[0] * n]
    for k, v, want in (('R', 0, 21), ('R', 256, 21), ('px', M, 22), ('py', 6 * 10 ** 10 + 1, 22), ('kx', 0, 23), ('ky', 112_000_001, 23), ('inner', -1, 24), ('step', 0, 24), ('wanted', (8, 256), 26), ('wanted', (), 21), ('h', -100_001, 27), ('h', 10 ** 6 + 1, 27)): D(f'{k} is {v}: {where}', l_, w, [None], i, str(want), ring={k: v})
    for name, more, want in (('lo', dict(lo=M), 14), ('hi', dict(hi=T + 1), 14), ('least', dict(least=10 ** 6 + 1), 16), ('a', dict(a=0), 17), ('b', dict(b=10 ** 12 + 1), 17)): D(f'{name}: {where}', l_, w, [[1]], i, str(want), **more); D(f'{name} and no image: {where}', l_, w, [None], [], str(want), **more)
    for g in (0, 301): D(f'{g} groups: {where}', l_, w, [None] * g, i, '11')
    for c_ in (-1, 256, M): D(f'the class {c_} in a list: {where}', l_, w, [None, [1, c_]], i, '13')
    if n: D(f'a wrong weight: {where}', l_, [0], [None], i, '12'); D(f'a wrong value: {where}', l_, w, [None], [[T + 1]], '15'); D(f'a wrong height: {where}', [changed(l_[0], (3, -100_001))], w, [None], i, '27')
for g in (299, 300): D(f'{g} groups', [first], [1], [[1]] * g, [], '0 1 1 0' + ' | 1 1 1000000' * g)
for t in (999, 1000): D(f'{t} images', [first], [1], [None], [[k] for k in range(t)], '0 1 1 0 | 1 1 1000000' + ''.join(f' | {k} 0 1 1 1000000' for k in range(t)))
for k in (255, 256): D(f'{k} wanted, and a list of {k}', [first], [1], [[0] * (k - 1) + [1]], [], '0 1 1 0 | 1 1 1000000', ring=dict(wanted=[9] * (k - 1) + [8]))
D('257 are wanted', [first], [1], [None], [], '21', ring=dict(wanted=[8] * 257)); D('a list of 257', [first], [1], [[1] * 257], [], '11'); D('1,001 images', [first], [1], [None], [[0]] * 1001, '11')
for n, want in ((-1, 21), (M, 21), (10 ** 7, 2), (10 ** 7 + 1, 21)): add(f'both: n = {n} without its pixels', [4, *changed(rings([]), (1, n)), *head(0, 1, 0), -1], str(want))
nice = both([first], [1], [[1]], [[5]], ring=dict(wanted=[8])); add('both: a good question', nice, '0 1 1 0 | 1 1 1000000 | 5 0 1 1 1000000')  # 1 to 16 question 2, 17 to 25 the first nine of question 1, 26 the length, 27 the class of the list, 28 the weight, 29 the value
order = [((3, 0), 21), ((5, M), 22), ((8, 0), 23), ((10, -1), 24), ((13, M), 25), ((15, 256), 26), ((16, 10 ** 6 + 1), 27), ((19, 0), 11), ((28, 0), 12), ((27, 256), 13), ((21, T + 1), 14), ((29, T + 1), 15), ((23, -1), 16), ((24, 0), 17)]
for (p, c), (q, d) in zip(order, order[1:]): add(f'both: {c} and {d}', changed(nice, p, q), str(c)); add(f'both: {c} alone', changed(nice, p), str(c))
add('both: 17 alone', changed(nice, (24, 0)), '17'); add('both: question 1 has another n', changed(nice, (18, 2)), '2'); add('both: question 1 has no pixel', changed(nice, (18, 0)), '2'); add('both: question 1 has an n that is no size', changed(nice, (18, -1)), '11'); add('both: question 1 does not begin with 1', changed(nice, (17, 2)), '2'); add('both: a wrong point, and question 1 does not begin with 1', changed(nice, (17, 2), (5, M)), '2')
add('both: eight numbers of question 1, and no group', changed(nice, (19, 0))[:25], '2'); add('both: nine numbers of question 1, and no group', changed(nice, (19, 0))[:26], '11'); add('both: a number less', nice[:-1], '2'); add('both: a number more', nice + [0], '2'); add('both: a number less and a wrong point', changed(nice, (5, M))[:-1], '22'); add('both: a size and nothing behind', changed(nice, (3, 0))[:17], '21'); add('both: nothing behind', nice[:17], '2'); add('both: a wrong length', changed(nice, (26, 0)), '11'); add('both: a wrong length and a number less', changed(nice, (26, 0))[:-1], '11')
for k, v in ((3, 256), (3, -1), (4, 0), (4, 257), (2, 10 ** 7 + 1)): add(f'both: number {k} is {v} and nothing behind', changed(nice, (k, v))[:17], '21')
for v in (0, 5): add(f'both: the question is {v}', changed(nice, (0, v)), '1')
D('one ring', [first, third], [1, 1], [[1], [0]], [], '0 2 2 0 | 1 1 500000 | 1 1 500000', ring=dict(R=1)); add('both: question 1 has n = 10,000,001', changed(nice, (18, 10 ** 7 + 1)), '11'); add('both: 301 groups are said, and there is one', changed(nice, (19, 301)), '11')
add('both: groups first', [4, 1, *nice[2:]], '1'); add('both: eleven numbers', nice[:11], '1'); add('both: twelve numbers', nice[:12], '2'); add('both: n T = 10^9 + 1 in question 1', changed(nice, (18, 7_518_797), (20, 133)), '11'); add('both: more room is said for the lists than there is', changed(nice, (19, 9)), '2')

def told(out): return ' '.join(out.decode().split('\n')[:-1]) if out.endswith(b'\n') else 'no line'
def packed(l): return struct.pack(f'<{len(l)}q', *l)
if __name__ == '__main__':
    bad = 0
    with tempfile.TemporaryDirectory(prefix='image_areas-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
        for name, numbers, want in E:
            a.write_bytes(packed(numbers)); b.unlink(missing_ok=True); r = subprocess.run([sys.argv[1], a, b], capture_output=True); got = told(b.read_bytes()) if r.returncode == 0 and b.exists() else f'exit {r.returncode}'
            if got != want: bad += 1; print('WRONG', name, got[:300], 'and not', want[:300])
    print(f'{len(E) - bad} of {len(E)} examples as worked out'); sys.exit(bad > 0 or len({n for n, _, _ in E}) != len(E))
