"""Every worked example of rule_1.md, section 10, and rule_2.md, section 8, the numbers for
checks inside the text, and checks of the bounds. Prints which agree. Ends with 1 if one
differs."""
import math
import sys
from fractions import Fraction

import rule_1 as one
import rule_2 as two

good = bad = 0


def same(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name
          + ('' if ok else f': program {got}, rule {expected}'))


def reason(f, *a, **k):
    try:
        f(*a, **k)
    except (one.Refused, two.Refused) as e:
        return e.reason
    return 'not refused'


def flat(v, H, W):
    return [[v] * W for _ in range(H)]


D = one.DEGREE
F = Fraction

# ---- the bounds themselves, on values that are known in another way
holds = lambda b, v: b.low() <= v <= b.high()
PI = F('3.14159265358979323846264338327950288419716939937510')
same('bounds: pi', one.pi(40).low() <= PI <= one.pi(40).high(), True)
for d, s in ((0, 0), (30, F(1, 2)), (90, 1), (-30, F(-1, 2))):
    same(f'bounds: sine of {d}', holds(one.sine(F(d), 40), s), True)
for d, t in ((30, F(1, 3)), (45, F(1)), (60, F(3))):
    same(f'bounds: tangent of {d}', holds(one.tangent2(2000 * d), t), True)
# artanh(1/3) = ln 2 / 2
LN2 = F('0.69314718055994530941723212145817656807550013436025525412068')
same('bounds: artanh', holds(one.artanh(one.Bounds.of(F(1, 3), 40)), LN2 / 2), True)
widest = max(one.north(p * D).high() - one.north(p * D).low() for p in range(-60, 61))
widest = max(widest, *(v.high() - v.low() for v in (one.width_of(360 * D),)))
same('bounds: at most 0.000001 mm apart', widest <= F(1, 10**6), True)

# ---- section 3, the numbers for checks: to the hundredth of a mm
near_to = lambda b, v: max(abs(b.low() - F(v)), abs(b.high() - F(v)))
same('degree of longitude', near_to(one.width_of(D), '96486280.25') <= F(1, 200), True)
for lat, mm in ((F(0), '0'), (F(8), '1017361343.85'), (F(27, 2), '1706763259.51'),
                (F(60), '6351419997.33')):
    same(f'north at {float(lat)}', near_to(one.north(int(lat * D)), mm) <= F(1, 200), True)
# The rule has 3,658,789,324.85 at 30 degrees. The bounds here give .855007..., which is
# .86 to the nearest hundredth. README.md has this under the contradictions.
same('north at 30.0, to 0.0051 mm', near_to(one.north(30 * D), '3658789324.85')
     <= F(51, 10_000), True)
# The same place by another way: north = a (1 - e^2) / k times the sum of
# (n + 1) e^(2n) S^(2n + 1) / (2n + 1), with S = sin 30 = 1/2, without a logarithm. What is
# left out after 30 terms is below 10^-60.
total = sum((n + 1) * one.E2**n * F(1, 2)**(2 * n + 1) / (2 * n + 1) for n in range(30))
other = one.Bounds.of(one.A_MM * (1 - one.E2) * total, 40) / one.fixed(40)[0]
same('north at 30.0 by a series', max(abs(other.low() - one.north(30 * D).low()),
                                      abs(other.high() - one.north(30 * D).high())) < F(1, 10**20), True)
same('north is negative in the south', one.north(-D).high() < 0, True)


# ---- moving
def move(kind, H, W, dx, dy, y0=0):
    return one.new_grid(kind, H, W, y0, dx, dy)


third = 3 * D // 10_000
same('1', move('metres', 2, 6, 30_000, 30_000), ([0, 1, -1], [0, 1, 2, 2, 3, 4, 5, -1], True))
same('2', move('metres', 1, 2, 37_500, 37_500), ([0, -1], [0, 1, 1], True))
same('3', move('metres', 5, 5, 10_000, 10_000), ([1, 3], [1, 3], True))
same('4', move('degrees', 4, 4, third, third, 27 * D // 2), ([0, 1, 1, 2, 3, 3], [0, 1, 2, 3, 3], True))
same('5', move('degrees', 4, 4, third, third, 34 * D), ([0, 1, 1, 2, 3, -1], [0, 1, 2, 3, 3], True))


def run(kind='metres', H=1, W=1, x0=0, y0=0, dx=25_000, dy=25_000, inside=None, division=None,
        s1=None, s2=None, s3=None, regrown=0, border=1, blank=0, share=500):
    full = lambda m, v: flat(v, H, W) if m is None else m
    return one.maps(kind, H, W, x0, y0, dx, dy, full(inside, 1), full(division, 0), full(s1, 1),
                    full(s2, 1), full(s3, 1), regrown, border, blank, share)


same('6 dx', reason(run, dx=0), 'A2 dx')
same('6 y0', reason(run, 'degrees', y0=60 * D + 1), 'A3')


# ---- distances, through the whole program on pixels of 25 m
def far(state, inside=None, **a):
    return run(H=len(state), W=len(state[0]), s1=state, inside=inside, **a)['distances'][0]


same('7', far([[1, 1, 1, 0]]), [[75, 50, 25, 0]])
same('8', far([[0, 1, 1], [1, 1, 1], [1, 1, 1]]), [[0, 25, 50], [25, 35, 55], [50, 55, 70]])
same('9 border 1', far([[1, 1, 1, 0]], [[0, 1, 1, 1]]), [[0, 25, 25, 0]])
same('9 border 0', far([[1, 1, 1, 0]], [[0, 1, 1, 1]], border=0), [[75, 50, 25, 0]])
same('10 blank 0', far([[1, -1, 1, 1, 0]]), [[100, -1, 50, 25, 0]])
same('10 blank 1', far([[1, -1, 1, 1, 0]], blank=1), [[25, 0, 25, 25, 0]])
same('11', far([[1, 1]]), [[-1, -1]])
small = sorted({d for r in far([[0] + [1] * 4] + [[1] * 5] * 4) for d in r if d})[:7]
same('the smallest distances', small, [25, 35, 50, 55, 70, 75, 79])


# ---- states and changes
def three(states, regrown):
    r = run(s1=[[states[0]]], s2=[[states[1]]], s3=[[states[2]]], regrown=regrown)
    return tuple(m[0][0] for m in r['states'])


for given, regrown, expected in (((1, 0, 1), 0, (1, 0, 0)), ((0, 1, 1), 0, (0, 0, 0)),
                                 ((1, -1, 1), 0, (1, -1, -1)), ((1, -1, 0), 0, (1, -1, 0)),
                                 ((1, 0, 1), 1, (1, 0, 1))):
    same(f'12 {given} regrown {regrown}', three(given, regrown), expected)
a, b = [[1, 0, 1, 0, 1, -1]], [[0, 1, 1, 0, -1, 0]]
got = run(W=6, s1=a, s2=b, s3=b)['changes given'][0]
same('13', got['change'], [[1, -1, 0, 0, 2, 2]])
same('13 loss', got['loss'], [[1, 0, 0, 0, -1, -1]])
same('13 gain', got['gain'], [[0, 1, 0, 0, -1, -1]])

# ---- threshold
for name, lost, share, expected in (
        ('14', [25, 25, 50, 50], 500, 37), ('14 five', [25, 25, 50, 50, 50], 500, 62),
        ('15', [40, 40, 40], 500, 52), ('15 median', [25, 50, 50], 500, 62),
        ('15 empty bins', [25, 100, 100], 500, 112), ('15 all', [25, 25, 50, 50], 1000, 62),
        ('15 none', [], 500, 'no loss')):
    same(name, one.threshold(lost, share), expected)
line = run(W=5, s1=[[0, 1, 1, 1, 1]], s2=flat(0, 1, 5), s3=flat(0, 1, 5))
same('threshold of a whole run', line['threshold'], 62)
same('no edge', run(s3=[[0]])['threshold'], 'no edge')

# ---- classes
same('16', one.classes([0, 500, 900, 999, 1000, -1, 7], [1] * 6 + [0], 30, 1000),
     ([1, 13, 26, 30, 30, -1, 0], 1000))
same('17', one.classes([0, 585, 586, 1000], [1] * 4, 2, 1000)[0], [1, 1, 2, 2])
same('17 n 1', one.classes([0, 585, 586, 1000], [1] * 4, 1, 1000)[0], [1] * 4)
same('18', one.classes([0, 500, 1000], [1, 1, 0], 2, 0), ([1, 2, 0], 500))
same('19 all 0', reason(one.classes, [0, 0], [1, 1], 2, 0), 'B8')
same('19 above', reason(one.classes, [11], [1], 2, 10), 'B7')
same('19 none', one.classes([-1, 5], [1, 0], 2, 0), ([-1, 0], 0))


# ---- slope
def steep(rows, east=30_000, south=30_000):
    s, sure = one.slope(len(rows), len(rows[0]), rows, [east] * len(rows), [south] * len(rows))
    assert all(v for r in sure for v in r)
    return s


N = one.MISSING
same('20', steep([[0, 300, 600]] * 3), [[5711] * 3] * 3)
same('21', steep([[0, 3000]] * 2), [[45_000] * 2] * 2)
same('22', steep([[0, 100, 600]] * 2), [[1909, 5711, 9462]] * 2)
same('23', steep([[0, 300, N, 900], [0, 300, 600, 900]])[0], [5711, 5711, N, N])
same('24', steep([[0, 300]]), [[N, N]])
same('25', steep([[0, 300], [200, 500]], south=20_000), [[8049] * 2] * 2)
same('26', steep([[0, 1_000_000]] * 2, 1000, 1000), [[89_994] * 2] * 2)

# ================================================================ rule 2
P, M = two.P, two.M
same('R', [two.rounded(*v) for v in ((1, 2), (-1, 2), (-3, 2))], [1, 0, -1])
same('2.1', [two.side(h) for h in (1, 10_000, 100_000)], [4, 400, 1264])
same('2.1 area in ha', 1264**2 * P // 10**10, 99_856)
same('2.2 even', [two.point_of(r, 4) for r in range(8)], [0, 0, 1, 1, 1, 1, 2, 2])
same('2.2 odd', [two.point_of(r, 3) for r in range(6)], [0, 1, 1, 1, 2, 2])


def compare(H, W, period=2, hectares=1, whole=0, **maps):
    full = {n: maps.get(n, flat(1 if n == 'inside' else 0, H, W)) for n in two.NAMES}
    return two.compare(H, W, **full, period=period, hectares=hectares, whole=whole)


def but(H, W, r, c, v=0, rest=1):
    m = flat(rest, H, W)
    m[r][c] = v
    return m


for name, H, W, inside, found, any_, full in (
        ('2.3', 8, 8, flat(1, 8, 8), 9, [(1, 1, 1, 16)], [(1, 1, 1, 16)]),
        ('2.4', 8, 8, but(8, 8, 3, 3), 9, [(1, 1, 1, 15)], []),
        ('2.5', 8, 12, but(8, 12, 3, 3), 12, [(1, 1, 2, 16)], [(1, 1, 2, 16)]),
        ('2.6', 6, 4, flat(1, 6, 4), 4, [(1, 1, 0, 8), (2, 1, 1, 8)], []),
        ('2.6 outside', 1, 1, [[0]], 0, [], [])):
    for whole, kept in enumerate((any_, full)):
        r = compare(H, W, inside=inside, whole=whole)
        same(f'{name} whole {whole}', (r['found'], r['kept']), (found, kept))
same('2.5 size of (1, 1)', two.cells(but(8, 12, 3, 3), 4, 0)[0] and
     sum(but(8, 12, 3, 3)[r][c] for r in range(2, 6) for c in range(2, 6)), 15)

loss, density = flat(0, 8, 8), flat(0, 8, 8)
for r, c, v in ((0, 0, 1), (2, 2, 1), (2, 3, 1), (4, 4, 1), (4, 5, -1)):
    loss[r][c] = v
for r, c, v in ((2, 2, P), (3, 3, 100), (4, 4, -2), (4, 5, 7)):
    density[r][c] = v
for period, name in ((1, 'early'), (2, 'late')):
    r = compare(8, 8, period, density=density, **{name: loss})
    same(f'2.7 period {period}', r['residuals'], [(14, 1_250_000_000, 625_000_100, -624_999_900)])
    same(f'2.7 row 2, period {period}', r['numbers'][2], [0, 0, 1, 1, 1, 1, 0, 0])

table = {(1, 0, 0): 1, (0, 0, 0): 0, (1, 1, 0): 2, (1, 0, 1): 3, (1, 1, 1): 3, (0, 0, 1): 3,
         (1, 1, -1): -1, (1, -1, 0): -1, (1, -1, 1): 3}
first, early, late = ([list(v)] for v in zip(*table))
same('2.8', compare(1, 9, first=first, early=early, late=late)['codes'], [list(table.values())])

r = compare(1, 7, inside=[[1] * 6 + [0]], start=[[1] * 5 + [0, 1]], late=[[1, 0, 0, 0, -1, 0, 1]],
            density=[[312_500_000, 156_250_000, 0, -2, 5, 0, P]])
same('2.9', r['district'], {
    'unjudged': 2, 'eligible': 1_875_000_000, 'observed': 625_000_000, 'predicted': 468_750_000,
    'difference': -156_250_000, 'error': -250_000, 'observed_share': 333_333,
    'predicted_share': 250_000})
d = compare(1, 1, start=[[1]], density=[[100]])['district']
same('2.10', (d['difference'], d['error'], d['observed_share'], d['predicted_share']),
     (100, M, 0, 0))
same('2.11', compare(1, 1)['district'], {
    'unjudged': 0, 'eligible': 0, 'observed': 0, 'predicted': 0, 'difference': 0, 'error': M,
    'observed_share': M, 'predicted_share': M})
same('2.12 hectares', reason(compare, 1, 1, hectares=0), '2 hectares')
same('2.12 density', reason(compare, 1, 1, inside=[[0]], density=[[P + 1]]), '4 density')

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
