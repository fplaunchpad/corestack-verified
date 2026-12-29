"""The examples of the rule and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of
model.py. examples.py PROGRAM [COUNT SEED] runs them all, with COUNT made by chance, and with COUNT 0 only
those whose answers model.py has no part in. Each stands as [case(name, question, answer)]; M is missing."""
import pathlib, random, subprocess, sys, tempfile
from decimal import Decimal, localcontext
from fractions import Fraction
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
asked = []; group = ''; M = None; G, T = 10 ** 9, 10 ** 12
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def case(name, question, *answer): asked.append((group, name, text(question), text(answer)))
def flat(l): return [v for x in l for v in x]

# {1 The formats, one function for each question}
def test(v, mask, *allowed): return [v, mask, len(allowed or (0,)), *(allowed or (0,))]
def forth(m, c, d): return [0, m, c, d]
def back(m, c, d): return [1, m, c, d]
def band(x, *lines, lim=None): return [x, len(lines), *flat(lines), *([0] if lim is None else [1, *lim])]
def clear(*tests): return [1, len(tests), *flat(tests)]
def value(b, a=10 ** 6, under=1): return [2, a, under, *b]
DIFFERENCE, SOIL, MODIFIED, KERNEL = 1, 2, 3, 4
def index(kind, p, q, *tests, use=0, zero=0, a=10 ** 6, b=1): return [3, kind, use, zero, a, b, len(tests), *flat(tests), *(v for x in (p, q) for v in (x if isinstance(x, list) else band(x)))]
def total(bands, *tests, use=0, a=10 ** 6, b=1, plus=0, over=1): return [4, use, a, b, plus, over, len(tests), *flat(tests), len(bands), *(v for w, x in bands for v in (w, *(x if isinstance(x, list) else band(x))))]
NOTHING, SIZE, TEST, VALUE, LINE, LIMITS, WEIGHT, SCALE = 2, *range(11, 18)
UNIT4 = forth(1, 0, 10_000); UNIT6 = forth(1, 0, 10 ** 6); REFLECT = forth(275, -2 * 10 ** 6, 10 ** 7); HEAT = forth(341_802, 14_900_000_000, 10 ** 8); HUNDREDTHS = forth(1, 0, 100); HALVES = forth(1, 0, 2); ONE = (0, 1, 1)
OLI = {'red': (101_991, -210, 100_000), 'near': (114_061, -1_630, 100_000)}; MSI = {'red': (105_681, -240, 100_000), 'near': (100_450, -760, 100_000)}
def L(x, *more, lim=None): return band(x, REFLECT, *more, lim=lim)

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'
    for v, w in ((8, (0, 0)), (16, (2, 16)), (24, (2, 16))): case(f'1 mask 16, {v}', clear(test(v, 16)), 0, *w)
    for v, w in ((8, (2, 8)), (16, (2, 16)), (24, (2, 24)), (7, (0, 0)), (32, (0, 0))): case(f'1 mask 24, {v}', clear(test(v, 24)), 0, *w)
    for v, w in ((64, (0, 0)), (128, (0, 0)), (32, (2, 32))): case(f'2 mask 63, {v}', clear(test(v, 63)), 0, *w)
    for v in (0, 1, 65_535): case(f'2 mask 0, {v}', clear(test(v, 0)), 0, 0, 0)
    case('2 mask 0, missing', clear(test(M, 0)), 0, 1, M)
    for allowed in ((0, 3), (3, 0, 3)):
        for v, w in ((0, (0, 0)), (3, (0, 3)), (8, (0, 0)), (1, (2, 1)), (2, (2, 2)), (4, (2, 4)), (1024, (2, 1024)), (1027, (2, 1027)), (65_535, (2, 1031))): case(f'3 {v}', clear(test(v, 1031, *allowed)), 0, *w)
    case('4', clear(test(M, 24), test(8, 24)), 0, 1, M, 8); case('4 other order', clear(test(8, 24), test(M, 24)), 0, 1, 8, M); case('4 no test', clear(), 0, 0)
    for x, w in ((9000, 47_500), (20_000, 350_000), (0, -200_000)): case(f'5 {x}', value(L(x)), 0, w, 0)
    for x, w in ((7272, (M, 4)), (7273, (8, 0)), (43_636, (999_990, 0)), (43_637, (M, 4))): case(f'6 {x}', value(L(x, lim=ONE)), 0, *w)
    for x, w in ((0, (0, 0)), (1, (10 ** 6, 0)), (2, (M, 4)), (-1, (M, 4))): case(f'7 {x}', value(band(x, lim=ONE)), 0, *w)
    o, n = OLI['red'], OLI['near']; case('8', value(band(1, forth(*o))), 0, 1_017_810, 0); case('8 and back', value(band(1, forth(*o), back(*o))), 0, 10 ** 6, 0)
    case('9 forth', value(L(20_000, forth(*n))), 0, 382_914, 0); case('9 back', value(L(20_000, back(*n))), 0, 321_144, 0); case('10', value(band(44_000, HEAT), 1000), 0, 299_393, 0); case('11', value(band(M)), 0, M, 3); case('11 limits', value(L(M, lim=ONE)), 0, M, 3)
    for p, q, w in ((3, 1, 500_000), (1, 3, -500_000), (0, 5, -10 ** 6), (2, 1, 333_333)): case(f'12 {p} {q}', index(1, p, q), 0, w, 0)
    case('13 zero', index(1, 0, 0, zero=1), 0, 0, 6); case('13 none', index(1, 0, 0), 0, M, 6); case('13 below', index(1, 3, -1), 0, M, 5); case('13 use', index(1, 3, -1, use=1), 0, 2 * 10 ** 6, 0); case('13 under it 0', index(1, 1, -1, use=1), 0, M, 6); case('13 missing', index(1, M, -1), 0, M, 3)
    case('14 stored', index(1, 20_000, 9000), 0, 379_310, 0); case('14', index(1, L(20_000), L(9000)), 0, 761_006, 0)
    case('15 forth', index(1, L(20_000, forth(*n)), L(9000, forth(*o))), 0, 784_066, 0); case('15 back', index(1, L(20_000, back(*n)), L(9000, back(*o))), 0, 736_966, 0)
    for p, q, w, u in ((400, 500, -85_969, -22_651), (3000, 500, 726_493, 721_290)): r, i = MSI['red'], MSI['near']; case(f'16 {p}', index(1, band(p, back(*i)), band(q, back(*r))), 0, w, 0); case(f'16 {p} unit4', index(1, band(p, UNIT4, back(*i)), band(q, UNIT4, back(*r))), 0, u, 0)
    for p, q, w in ((3, 1, 1), (1, 3, 0), (299, 101, 0), (2_999_999, 1_000_001, 0)): case(f'17 {p}', index(1, p, q, a=1), 0, w, 0)
    case('18', index(2, L(20_000), L(9000)), 0, 505_571, 0); case('18 stored', index(2, 20_000, 9000), 0, 568_956, 0); case('18 zero', index(2, band(1, HALVES), band(-2, HALVES), use=1), 0, M, 6)
    for p, q, w in ((1, 0, 10 ** 6), (2, 1, 438_447), (0, 3, -2 * 10 ** 6), (20_000, 9000, 549_994)): case(f'19 {p} {q}', index(3, p, q), 0, w, 0)
    case('19', index(3, L(20_000), L(9000)), 0, 507_217, 0)
    case('20', index(3, band(1, HALVES), 0), 0, 10 ** 6, 0); case('20 use', index(3, band(1, HALVES), -1, use=1), 0, M, 7); case('20 none', index(3, band(1, HALVES), -1), 0, M, 5)
    for p, q, w in ((75, 25, 1), (75, 26, 0), (25, 75, 0), (25, 76, -1)): case(f'21 {p} {q}', index(3, band(p, HUNDREDTHS), band(q, HUNDREDTHS), a=1), 0, w, 0)
    for p, q, w in ((3, 1, 244_919), (1, 3, 244_919), (1, 0, 761_594), (5, 5, 0)): case(f'22 {p} {q}', index(4, p, q), 0, w, 0)
    case('22 zero', index(4, 0, 0, zero=1), 0, 0, 6)
    case('23', index(4, L(20_000), L(9000)), 0, 522_033, 0); case('23 forth', index(4, L(20_000, forth(*n)), L(9000, forth(*o))), 0, 547_469, 0); case('23 back', index(4, L(20_000, back(*n)), L(9000, back(*o))), 0, 495_346, 0)
    for p, q in ((1, 0), (3, -1), (11, -9)): case(f'24 {p} {q}', index(4, p, q, use=1, a=1, b=2), 0, 0, 0)       # The rule allows reason 8 for the last too.
    x = (9000, 9500, 10_000, 9000, 20_000); w = (356, 130, 373, 85, 72); case('25', total([(k, L(v)) for k, v in zip(w, x)], use=1, plus=-18, over=1016), 0, 63_076, 0); case('25 stored', total(list(zip(w, x)), use=1, plus=-18, over=1016, a=1), 0, 10_211, 0)
    case('26', total([(-2, 5)], plus=1, over=2, a=1), 0, -4, 0); case('26 missing', total([(0, M)]), 0, M, 3)
    case('27', total([(1, M), (1, band(-1, lim=ONE))]), 0, M, 3); case('27 limits', total([(1, -1), (1, band(2, lim=ONE))]), 0, M, 4)
    zero = test(0, 1); case('28 five tests', clear(*[zero] * 5), SIZE); case('28 none allowed', [1, 1, 0, 1, 0], SIZE); case('28 17 allowed', clear(test(0, 1, *[0] * 17)), SIZE); case('28 16 allowed', clear(test(0, 1, *[0] * 16)), 0, 0, 0); case('28 v', clear(test(65_536, 1)), TEST); case('28 mask', clear(test(0, -1)), TEST)
    k = forth(1, 0, 1); case('29 four lines', value(band(1, k, k, k, k)), SIZE); case('29 three', value(band(1, k, k, k)), 0, 10 ** 6, 0); case('29 m', value(band(1, forth(0, 0, 1))), LINE); case('29 limits', value(band(1, lim=(1, 0, 1))), LIMITS); case('29 one limit', value(band(1, lim=(1, 1, 1))), 0, 10 ** 6, 0)
    case('29 x', value(band(G + 1)), VALUE); case('29 no band', total([]), SIZE); case('29 nine', total([(1, 1)] * 9), SIZE); case('29 over', total([(1, 1)], over=0), WEIGHT); case('29 a', value(band(1), 0), SCALE)
    b = back(1, 0, G); case('29 large', value(band(G, b, b, b), 1), 0, 10 ** 36, 0); case('29 with a', value(band(G, b, b, b), G), 0, 10 ** 45, 0); b = back(1, -1, G); case('29 larger', value(band(G, b, b, b), 1), 0, 10 ** 36 + 10 ** 18 + 10 ** 9 + 1, 0)
    case('30 size', index(1, 1, 2, *[test(65_536, 1)] * 5), SIZE); case('30 size of lines', index(1, band(1, *[k] * 5), 2, test(65_536, 1)), SIZE); case('30 value', value(band(G + 1, forth(0, 0, 1))), VALUE); case('30 not clear', index(1, band(1, forth(0, 0, 1)), 2, test(1, 1)), LINE)

# Questions and answers as the program reads and gives them, both worked out by hand from one sentence of the rule each. No other program had a part in them, so
# they hold also when model.py and both statements have one and the same mistake. The first are those of the review of 29 December 2026.
LINES = """
## of the first review
1 1 2048 2048 1 0 | 0 2 2048
1 1 32768 32768 1 0 | 0 2 32768
3 1 1 0 1 1 0 0 0 0 -1 0 0 | 0 -1 0
3 2 1 1 1 1 0 0 0 0 -1 1 0 1 0 2 0 | 0 0 6
2 1 3 1 0 0 | 0 0 0
4 1 1 3 0 1 0 1 1 1 0 0 | 0 0 0
3 1 1 0 1 3 0 1 0 0 0 0 0 | 0 0 0
1 1 5 7 16 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 | 0 0 5
3 4 1 0 1000000000 1 0 2 0 0 -1 0 0 | 0 999999970 0
3 3 1 0 1 1 0 -1 0 0 1 0 0 | 0 -3 0
2 1 1 M 0 1 1 0 1 | 15
2 1 1 M 1 0 0 0 1 0 | 14
1 1 M 0 1 -1 | 12
1 1 M -1 1 0 | 12
4 1 1 1 0 1 0 1 1000000001 M 0 0 | 16
2 1 2 -1 0 0 | 0 0 0
3 4 1 0 3 2 0 452 3 0 1000000000 32844992 1 0 1000000000 921741990 1 0 1000000000 771345243 1 0 117 3 0 1000000000 25402812 1 0 1000000000 388366491 1 0 1000000000 53700124 1 0 | 0 M 8
## 1, numbers
2 1 2 5 0 0 | 0 3 0
2 1 2 -5 0 0 | 0 -2 0
2 10 3 5 0 0 | 0 17 0
3 1 0 0 10 3 0 3 0 0 1 0 0 | 0 2 0
3 2 0 0 10 3 0 1 0 0 0 0 0 | 0 3 0
3 3 0 0 10 3 0 1 0 0 0 0 0 | 0 3 0
3 4 0 0 10 3 0 1 0 0 0 0 0 | 0 3 0
4 0 10 3 0 1 0 1 1 5 0 0 | 0 17 0
2 1000000000 1000000000 1 0 0 | 0 1 0
2 0 1 1 0 0 | 17
2 1000000001 1 1 0 0 | 17
2 1 0 1 0 0 | 17
2 1 1000000001 1 0 0 | 17
3 1 0 0 0 1 1 1 1 1 0 3 0 0 1 0 0 | 17
## 2, tests
1 2 1 1 1 1 2 2 1 0 | 0 2 1 2
1 2 1 1 1 0 2 2 1 2 | 0 2 1 2
1 4 1 1 1 1 2 2 1 2 4 4 1 4 8 8 1 8 | 0 0 1 2 4 8
1 1 65535 65535 1 65535 | 0 0 65535
1 1 65535 1 1 1 | 0 0 1
1 1 5 7 16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 5 | 0 0 5
1 1 -1 0 1 0 | 12
1 1 0 65536 1 0 | 12
1 1 0 0 1 65536 | 12
1 1 0 0 1 -1 | 12
1 1 0 0 2 0 65536 | 12
## 3, the value of a band
2 1 1 -1000000000 0 0 | 0 -1000000000 0
2 1 1 -1000000001 0 0 | 13
2 1 1 1000000000 1 0 1000000000 0 1 0 | 0 1000000000000000000 0
2 1 1 1000000000 1 0 1 0 1000000000 0 | 0 1 0
2 1 1 1 1 0 1000000001 0 1 0 | 14
2 1 1 1 1 0 1 0 0 0 | 14
2 1 1 1 1 0 1 0 1000000001 0 | 14
2 1 1 0 1 0 1 1000000000000 1 0 | 0 1000000000000 0
2 1 1 0 1 1 1 1000000000000 1 0 | 0 -1000000000000 0
2 1 1 0 1 0 1 -1000000000000 1 0 | 0 -1000000000000 0
2 1 1 0 1 0 1 1000000000001 1 0 | 14
2 1 1 0 1 0 1 -1000000000001 1 0 | 14
2 1 1 7 1 1 3 1 2 0 | 0 4 0
2 1 1 7 0 1 -1000000000000 1000000000000 1000000000 | 0 7 0
2 1 1 1000000000 1 0 1000 0 1 1 1000000000000 1000000000000 1 | 0 1000000000000 0
2 1 1 -1000000000 1 0 1000 0 1 1 -1000000000000 -1000000000000 1 | 0 -1000000000000 0
2 1 1 7 0 1 -1000000000001 1000000000000 1 | 15
2 1 1 7 0 1 -1000000000000 1000000000001 1 | 15
2 1 1 7 0 1 0 9 0 | 15
2 1 1 7 0 1 0 9 1000000001 | 15
2 2 1 1 1 0 1 0 2 1 1 1 2 | 0 1 0
2 2 1 2 1 0 1 0 2 1 1 1 2 | 0 M 4
2 2 1 0 1 0 1 0 2 1 1 1 2 | 0 M 4
2 1 1 -7 0 1 -8 9 1 | 0 -7 0
## 4, an index of two bands
3 1 1 0 1 1 0 -2 0 0 1 0 0 | 0 3 0
3 1 1 0 1 1 0 1 0 0 -2 0 0 | 0 -3 0
3 1 0 0 1 1 0 0 0 0 1 0 0 | 0 -1 0
3 1 0 0 1 1 0 M 0 0 7 0 1 0 1 1 | 0 M 3
3 1 0 1 1 1 0 7 0 1 0 1 1 -1 0 0 | 0 M 4
3 4 1 0 1 1 0 1 0 0 -1 0 0 | 0 M 6
3 4 1 1 1 1 0 1 0 0 -1 0 0 | 0 0 6
3 3 0 1 1 1 0 0 0 0 0 0 0 | 0 0 0
3 3 1 1 1 1 0 3 0 0 -4 0 0 | 0 M 7
3 3 1 0 1 1 0 3 0 0 -3 0 0 | 0 3 0
3 3 1 0 1 1 0 2 0 0 -1 0 0 | 0 2 0
3 3 1 0 1 1 0 -2 0 0 -3 0 0 | 0 -2 0
3 3 1 0 1 1 0 -2 0 0 -4 0 0 | 0 M 7
3 3 1 0 1 1 0 3 1 0 1 0 2 0 -1 1 0 1 0 2 0 | 0 2 0
3 3 0 0 1 2 0 1 1 0 1 0 2 0 0 0 0 | 0 1 0
## 4, close beside a half, by 60 digits of tanh from bc -l
3 4 0 0 1000000000 1 0 1 0 0 0 0 0 | 0 761594156 0
3 4 1 0 385796033 771074559 0 3 0 0 -1 0 0 | 0 1 0
3 4 1 0 198593929 396921464 0 3 0 0 -1 0 0 | 0 0 0
3 4 1 0 209985754 139896611 0 3 0 0 -1 0 0 | 0 1 0
3 4 1 0 385796033 257024853 0 3 0 0 -1 0 0 | 0 2 0
## 5, a weighted sum
4 1 1000000 1 -18 10000 0 5 3560 9000 1 0 275 -2000000 10000000 0 1300 9500 1 0 275 -2000000 10000000 0 3730 10000 1 0 275 -2000000 10000000 0 850 9000 1 0 275 -2000000 10000000 0 720 20000 1 0 275 -2000000 10000000 0 | 0 80285 0
4 0 1 1 0 1 0 8 1 1 0 0 2 1 0 0 3 1 0 0 4 1 0 0 5 1 0 0 6 1 0 0 7 1 0 0 8 1 0 0 | 0 36 0
4 1 1 1 0 1 0 1 -3 -2 0 0 | 0 6 0
4 0 1 1 6 2 0 2 1 4 0 0 0 9 0 0 | 0 5 0
4 1 1 1 0 1 0 2 1 4 0 0 0 7 0 1 0 1 1 | 0 M 4
4 0 1 1 0 1 0 2 1 4 0 0 0 -1 0 0 | 0 M 5
4 1 1 1 0 1 0 2 1 4 0 0 0 -1 0 0 | 0 4 0
4 0 1 1 0 1 0 2 1000000000 1 0 0 -1000000000 2 0 0 | 0 -1000000000 0
4 0 1 1 0 1 0 1 1000000001 1 0 0 | 16
4 0 1 1 0 1 0 1 -1000000001 1 0 0 | 16
4 0 1 1 1000000000000 1000000000 0 1 1 0 0 0 | 0 1000 0
4 0 1 1 -1000000000000 1000000000 0 1 1 0 0 0 | 0 -1000 0
4 0 1 1 1000000000001 1 0 1 1 0 0 0 | 16
4 0 1 1 -1000000000001 1 0 1 1 0 0 0 | 16
4 0 1 1 0 1000000001 0 1 1 0 0 0 | 16
4 1 1 1 0 0 1 1 1 1 0 1 1 5 0 0 | 16
4 1 1000000 1 0 1 1 24 16 1 0 1 1 -5 0 0 | 0 M 2
4 1 1000000 1 0 1 1 8 16 1 0 1 1 -5 0 0 | 0 -5000000 0
## 6, before or after
2 1 1 2 2 0 1 0 2 0 1 0 2 1 1 1 1 | 0 M 4
2 1 1 2 2 0 2 0 1 0 1 0 4 1 1 1 1 | 0 1 0
2 1000000 1 1000000000 1 0 1 0 1000000000 0 | 0 1000000 0
## 7, the tests of the code, and the fill value of MODIS as a number
1 2 64 63 1 0 2048 2072 1 0 | 0 2 0 2048
1 2 64 63 1 0 8 2072 1 0 | 0 2 0 8
1 2 64 63 1 0 16 2072 1 0 | 0 2 0 16
1 2 64 63 1 0 4 2072 1 0 | 0 0 0 0
1 1 1024 3072 1 0 | 0 2 1024
1 1 2048 3072 1 0 | 0 2 2048
1 1 1023 3072 1 0 | 0 0 0
1 2 32 31 1 0 0 65535 1 0 | 0 0 0 0
3 1 1 0 1000000 1 0 -28672 0 0 500 0 0 | 0 1035496 0
## of the second review
4 0 1 1 0 1 0 1 1 -1 1 0 1 0 2 0 | 0 M 5
3 2 0 0 1 1 0 1 0 0 -1 1 0 1 0 2 0 | 0 M 5
3 3 0 0 1 1 0 1 0 0 -1 1 0 1 0 2 0 | 0 M 5
3 4 0 0 1 1 0 1 0 0 -1 1 0 1 0 2 0 | 0 M 5
3 1 0 0 1 1 0 1 0 0 0 4 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 | 11
4 0 1 1 0 1 0 2 1 1 0 0 1 0 4 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 | 11
2 1 1 0 2 0 1 1000000000001 1 0 1 0 1 0 | 14
2 1 1 0 2 0 1 0 1 0 1 1000000000001 1 0 | 14
1 2 0 1 1 0 0 1 0 | 11
3 1 1 0 1 1 0 -3 0 0 -1 0 0 | 0 1 0
1 2 1 1 1 0 0 0 1 1 | 0 2 1 0
3 1 0 0 1 1 2 0 1 1 0 1 1 1 0 3 0 0 1 0 0 | 0 M 2
4 0 1 1 0 1 2 0 1 1 0 1 1 1 0 1 1 3 0 0 | 0 M 2
3 1 0 0 1 1 0 1 0 0 1000000001 0 0 | 13
3 3 0 0 4 1 0 1 1 0 1 0 2 0 1 1 0 1 0 32 0 | 0 3 0
4 0 1 1 0 1 0 2 1 1 1 0 1 0 2 0 6 1 1 0 1 0 4 0 | 0 2 0
## decimals of 32 bits, each said with two powers of 2: 0.3 and 0.1, 0.4 and 0.05, 0.25 and 0.125
3 1 0 1 1000000 1 1 0 16 1 0 5033165 3 0 1 0 16777216 0 1 0 1 1 114061 -1630 100000 0 13421773 3 0 1 0 134217728 0 1 0 1 1 101991 -210 100000 0 | 0 469513 0
3 1 0 1 1000000 1 1 0 16 1 0 13421773 3 0 1 0 33554432 0 1 0 1 1 114061 -1630 100000 0 13421773 3 0 1 0 268435456 0 1 0 1 1 101991 -210 100000 0 | 0 754446 0
3 1 0 1 1000000 1 1 0 16 1 0 1 3 0 1 0 4 0 1 0 1 1 114061 -1630 100000 0 1 3 0 1 0 8 0 1 0 1 1 101991 -210 100000 0 | 0 303981 0
2 1000000000 1 1 2 0 1 0 536870912 0 1 0 536870912 0 | 0 0 0
2 1000000000 1 288230376 2 0 1 0 536870912 0 1 0 536870912 0 | 0 1 0
2 1000000000 1 144115188 2 0 1 0 536870912 0 1 0 536870912 0 | 0 0 0
2 1000000000 1 144115189 2 0 1 0 536870912 0 1 0 536870912 0 | 0 1 0
"""
def sentences():
    global group; group = 'for one sentence each'
    for l in LINES.strip().split('\n'):
        if l.startswith('## '): part = l[3:]; continue
        q, w = l.split(' | '); asked.append((group, part, q, w))

def ends():
    """Both ends of each range, the next number outside, and the largest numbers."""
    global group; group = 'ends'; W = 65_535
    def range_(name, low, high, make, no, yes=True):
        for v, ok in ((low, 1), (high, 1), (low - 1, 0), (high + 1, 0)):
            q = make(v); case(f'{name} {v}', q, *(model.values(q) if ok else (no,)))
            if ok and model.values(q)[0]: raise SystemExit(f'{name} {v}')
    whole = lambda **k: {'x': 5, 'm': 3, 'c': 4, 'd': 7, 'lo': -T, 'hi': T, 'under': 9} | k
    def one(**k): k = whole(**k); return band(k['x'], back(k['m'], k['c'], k['d']), lim=(k['lo'], k['hi'], k['under']))
    PARTS = (('x', -G, G, VALUE), ('m', 1, G, LINE), ('c', -T, T, LINE), ('d', 1, G, LINE), ('lo', -T, T, LIMITS), ('hi', -T, T, LIMITS), ('under', 1, G, LIMITS))
    for name, low, high, no in PARTS:
        for what, make in (('value', lambda b: value(b)), ('first band', lambda b: index(1, b, 2, use=1)), ('second band', lambda b: index(3, 2, b, use=1)), ('last of 8 bands', lambda b: total([(1, 1)] * 7 + [(1, b)], use=1))): range_(f'{name} of a {what}', low, high, lambda v: make(one(**{name: v} | ({'hi': T} if name == 'lo' else {}))), no)
    for name in ('v', 'mask', 'allowed'):
        for i in range(4):
            def make(v, i=i): l = [test(0, 1)] * 4; l[i] = test(v, 1) if name == 'v' else test(1, v) if name == 'mask' else test(0, 1, 0, v); return l
            range_(f'{name} of test {i + 1}', 0, W, lambda v: clear(*make(v)), TEST); range_(f'{name} of test {i + 1}, index', 0, W, lambda v: index(1, 3, 1, *make(v)), TEST); range_(f'{name} of test {i + 1}, sum', 0, W, lambda v: total([(1, 3)], *make(v)), TEST)
    for name, low, high in (('w', -G, G), ('plus', -T, T), ('over', 1, G)): range_(name, low, high, lambda v: total([(1, 2), (v if name == 'w' else 3, 5)], **({} if name == 'w' else {name: v})), WEIGHT)
    for name in ('a', 'b'):
        range_(f'{name} of a value', 1, G, lambda v: value(band(5), **{'a' if name == 'a' else 'under': v}), SCALE); range_(f'{name} of a sum', 1, G, lambda v: total([(1, 5)], **{name: v}), SCALE)
        for kind in (1, 2, 3, 4): range_(f'{name} of kind {kind}', 1, G, lambda v: index(kind, 5, 3, **{name: v}), SCALE)
    # The largest: eight bands with three lines back, and each of the other numbers as large as it can be.
    x = band(G, *[back(1, -T, G)] * 3); y = G ** 4 + T * (G ** 2 + G + 1); case('the largest sum', total([(G, x)] * 8, plus=T, a=G), 0, (8 * G * y + T) * G, 0); case('the smallest sum', total([(-G, x)] * 8, plus=-T, a=G), 0, -(8 * G * y + T) * G, 0)
    case('the largest value', value(x, G), 0, y * G, 0); case('the smallest value', value(band(-G, *[back(1, T, G)] * 3), G), 0, -y * G, 0)
    for kind in (1, 2, 3, 4):
        for p, q in ((G, -G), (G, 1 - G), (G, 0), (0, G), (G, G), (-G, -G), (1, 0), (0, 1)):
            for a, b in ((1, 1), (G, 1), (1, G), (G, G)): i = index(kind, p, q, use=1, a=a, b=b); case(f'kind {kind} {p} {q} {a} {b}', i, *model.values(i))
        for l in ((G, G), (G, -G)):
            i = index(kind, *(band(v, *[back(1, -T, G)] * 3) for v in l), use=1, a=G); case(f'kind {kind}, large lines, {l}', i, *model.values(i)); i = index(kind, *(band(v, *[back(G, -T, 1)] * 3) for v in l), use=1, a=G); case(f'kind {kind}, small lines, {l}', i, *model.values(i))
    # Around the place where the program leaves the series: (p - q) / (p + q) of 4, and far behind it.
    for p, q in ((5, -3), (5_000_001, -3 * 10 ** 6), (4_999_999, -3 * 10 ** 6), (50_001, -49_999), (3, -2), (201, -199), (3999, -2400), (4001, -2400)):
        for a, b in ((G, 1), (10 ** 6, 1), (1, 2), (2, 1), (3, 2)): i = index(4, p, q, use=1, a=a, b=b); case(f'kernel {p} {q} {a} {b}', i, *model.values(i))
    # Scales a / b with which tanh lies very close to 1/2 or 3/2, down to 10^-19: the best fractions for (k + 1/2) / tanh(x), from 80 digits of its value.
    group = 'beside a half'
    for n, m in ((1, 100), (1, 7), (1, 3), (1, 2), (3, 5), (2, 3), (1, 1), (4, 3), (3, 2), (2, 1), (7, 3), (5, 2), (3, 1), (7, 2), (39, 10)):
        with localcontext() as c: c.prec = 80; e = (-2 * Decimal(n * n) / (m * m)).exp(); t = Fraction((1 - e) / (1 + e))
        for k in (1, 3):
            r = Fraction(k, 2) / t; h0, h1, k0, k1 = 0, 1, 1, 0
            while r:
                w = r.numerator // r.denominator; h0, h1, k0, k1 = h1, w * h1 + h0, k1, w * k1 + k0
                if max(h1, k1) > G: break
                if h1 and max(h1, k1) > 10 ** 6: i = index(4, m + n, m - n, use=1, a=h1, b=k1); case(f'tanh of ({n}/{m})^2, {h1}, {k1}', i, *model.values(i))
                r = 1 / (r - w)
    group = 'small'
    for v in (M, *range(8)):
        for m in range(8):
            for allowed in ((0,), (1, 6)): c = clear(test(v, m, *allowed)); case(f'bits {v} {m} {allowed}', c, *model.values(c))
    for kind in (1, 2, 3, 4):
        for p in (M, *range(-4, 7)):
            for q in (M, *range(-4, 7)):
                for how in range(4): i = index(kind, band(p, HALVES), band(q, HALVES), use=how % 2, zero=how // 2, a=1 + how); case(f'kind {kind} {p} {q} {how}', i, *model.values(i))

def order():
    """Two reasons at once: each pair of refusals, each pair of reasons, and both places of each."""
    global group; group = 'two reasons'; k = forth(1, 0, 1)
    def all_wrong(fault):
        """A sum in which the parts of [fault] are wrong."""
        b = band(G + 1 if VALUE in fault else 1, forth(0, 0, 1) if LINE in fault else k, lim=(1, 0, 1) if LIMITS in fault else ONE); t = test(-1 if TEST in fault else 0, 1)
        return total([(G + 1 if WEIGHT in fault else 1, b)] * (9 if SIZE in fault else 2), t, a=0 if SCALE in fault else 1)
    for i in range(SIZE, SCALE + 1):
        for j in range(i, SCALE + 1): case(f'{i} and {j}', all_wrong((i, j)), i)
        case(f'{i} and all behind it', all_wrong(range(i, SCALE + 1)), i)
    # Of a pixel: 1 unknown, 2 not allowed, 3 missing, 4 outside, 5 below 0, 6 under it 0.
    bad = {3: M, 4: band(7, lim=ONE), 5: -1}
    for i in (1, 2, 3, 4, 5):
        for j in (3, 4, 5):
            t = [test(M, 1)] if i == 1 else [test(1, 1)] if i == 2 else []; p = bad[i] if i > 2 else 0; q = bad[j]; w = min(i, j)
            for kind in (1, 2, 3, 4): case(f'reasons {i} {j}, kind {kind}', index(kind, p, q, *t), 0, M, w); case(f'reasons {j} {i}, kind {kind}', index(kind, q, p, *t, zero=1), 0, M, w)
            case(f'reasons {i} {j}, sum', total([(0, p), (1, q)], *t), 0, M, w); case(f'reasons {j} {i}, sum', total([(1, q), (0, 1), (5, p)], *t), 0, M, w)
    case('1 behind 2', clear(test(1, 1), test(M, 1)), 0, 1, 1, M); case('below 0 and the sum 0', index(1, 1, -1), 0, M, 5); case('unknown, sum', total([(1, 2)], test(1, 1), test(M, 0)), 0, M, 1)
    group = 'no question'
    for q in ([], [0], [5], [M], [1], [1, M], [1, -1], [1, 1], [1, 1, 5, 1], [1, 1, 5, 1, 2, 0], [1, 1, 5, 1, -1], [1, 0, 0], [1, 1, 5, M, 1, 0], [1, 1, 5, 1, 1, M], [2, 1, 1], [2, 1, 1, 5], [2, 1, 1, 5, 0], [2, 1, 1, 5, 0, 2], [2, 1, 1, 5, 0, 0, 0], [2, 1, 1, 5, -1, 0], [2, 1, 1, 5, 1, 2, 1, 1, 1, 0], [2, 1, 1, 5, 1, -1, 1, 1, 1, 0],
              [2, 1, 1, 5, 1, 0, 1, 1, 0], [2, 1, 1, 5, 0, 1, 0, 1], [2, 1, 1, 5, 0, 1, 0, 1, M], [2, M, 1, 5, 0, 0], [3, 0, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0], [3, 5, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0], [3, 1, 2, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0], [3, 1, 0, 2, 1, 1, 0, 1, 0, 0, 2, 0, 0], [3, 1, 0, -1, 1, 1, 0, 1, 0, 0, 2, 0, 0],
              [3, 1, 0, 0, 1, 1, 0, 1, 0, 0], [3, 1, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0, 0], [4, 0, 1, 1, 0, 1, 0, 2, 1, 5, 0, 0], [4, 0, 1, 1, 0, 1, 0, -1], [4, 2, 1, 1, 0, 1, 0, 1, 1, 5, 0, 0], [4, 0, 1, 1, 0, 1, 0, 1, M, 5, 0, 0], [4, 0, 1, 1, 0, 1, 0, 1, 1, 5, 0, 0, 7], [6, 1, 3, 4], [1, 10 ** 30], [2, 1, 1, 5, 10 ** 30, 0]): case(text(q), q, NOTHING)

def places():
    """A fault or a reason at each place of the longest questions, one at a time: each of 4 tests with 16 allowed numbers, and each of 8 bands with 3 lines and limits. The answers are written down here."""
    global group; group = 'at each place'
    def tests(i=None, j=None, v=None):
        """Four tests of 0 with the mask 1, of which test i has v as number j: 0 the quality number, 1 the mask, then the allowed ones."""
        l = [[0, 1, *[9] * 15, 0] for _ in range(4)]
        if i is not None: l[i][j] = v
        return [test(x[0], x[1], *x[2:]) for x in l]
    def bands(n, i=None, **k):
        """n bands of 3, each with three lines and limits. Band i has other numbers. Every value is 0."""
        l = [dict(w=1, x=0, m=1, c=0, d=1, lo=0, hi=0, under=1, line=0, more=0) for _ in range(n)]
        if i is not None: l[i] |= k
        return [(b['w'], band(b['x'], *[forth(b['m'], b['c'], b['d']) if j == b['line'] else forth(1, 0, 1) for j in range(3 + b['more'])], lim=(b['lo'], b['hi'], b['under']))) for b in l]
    def ask(kind, t, i=None, **k):
        """The question of this kind, with its number of bands."""
        if kind == 1: return clear(*t)
        if kind == 2: return value(bands(1, i, **k)[0][1])
        if kind == 4: return total(bands(8, i, **k), *t)
        p, q = bands(2, i, **k); return index(kind % 10, p[1], q[1], *t, zero=1)
    ALL_, INDEX = (1, 11, 12, 13, 14, 4), (11, 12, 13, 14); MANY = {2: 1, 4: 8} | {k: 2 for k in INDEX}
    good = {1: (0, 0, 0, 0, 0, 0), 2: (0, 0, 0), 4: (0, 0, 0), 11: (0, 0, 6), 12: (0, 0, 0), 13: (0, 0, 0), 14: (0, 0, 6)}
    for kind in good: case(f'the longest question {kind}', ask(kind, tests()), *good[kind])
    for kind in ALL_:
        for i in range(4):
            for v, no in ((M, 1), (1, 2)):
                parts = [0] * 4; parts[i] = v; case(f'test {i + 1} is {v}, {kind}', ask(kind, tests(i, 0, v)), 0, *((no, *parts) if kind == 1 else (M, no)))
            for j in range(18):
                for v in (-1, 65_536): case(f'number {j} of test {i + 1} is {v}, {kind}', ask(kind, tests(i, j, v)), TEST)
            for n in (0, 17): l = tests(); l[i] = [0, 1, n, *[0] * n]; case(f'{n} allowed numbers in test {i + 1}, {kind}', ask(kind, l), SIZE)
        case(f'five tests, {kind}', ask(kind, tests() + [test(0, 1)]), SIZE)
        for v in range(16): case(f'the {v + 1}th allowed number, {kind}', ask(kind, [test(0, 0, *[9] * v, 0, *[9] * (15 - v))] * 4), *good[kind])
    for kind, n in MANY.items():
        for i in range(n):
            for v, no in ((M, 3), (1, 4), (-1, 4)): case(f'band {i + 1} is {v}, {kind}', ask(kind, [], i, x=v), 0, M, no)
            if kind != 2: case(f'band {i + 1} is below 0, {kind}', ask(kind, [], i, x=-1, lo=-1), 0, M, 5)
            for v in (-G - 1, G + 1): case(f'x of band {i + 1} is {v}, {kind}', ask(kind, [], i, x=v), VALUE)
            for j in range(3):
                for name, v in (('m', 0), ('m', G + 1), ('c', -T - 1), ('c', T + 1), ('d', 0), ('d', G + 1)): case(f'{name} of line {j + 1} of band {i + 1} is {v}, {kind}', ask(kind, [], i, line=j, **{name: v}), LINE)
                case(f'line {j + 1} of band {i + 1} adds 1, {kind}', ask(kind, [], i, line=j, c=1), 0, M, 4)
            for k in (dict(lo=-T - 1), dict(hi=T + 1), dict(under=0), dict(under=G + 1), dict(lo=1)): case(f'limits of band {i + 1}, {k}, {kind}', ask(kind, [], i, **k), LIMITS)
            case(f'four lines in band {i + 1}, {kind}', ask(kind, [], i, more=1), SIZE)
            if kind == 4:
                for v in (-G - 1, G + 1): case(f'weight {i + 1} is {v}', ask(kind, [], i, w=v), WEIGHT)
                case(f'weight {i + 1} counts', total([(5 if k == i else 0, 7) for k in range(8)], a=1), 0, 35, 0)
    # The ends of each range themselves, where the figure is plain to see.
    group = 'at the ends'
    for a, b, x, w in ((G, 1, G, G * G), (G, 1, -G, -G * G), (1, G, G, 1), (1, G, -G, -1), (G, G, G, G), (G - 1, 1, 1, G - 1), (1, G - 1, G - 1, 1)): case(f'x {x}, a {a}, b {b}', value(band(x), a, b), 0, w, 0)
    for l, x, w in ((forth(G, 0, G), 5, 5), (back(G, 0, G), 5, 5), (forth(1, T, 1), 5, T + 5), (forth(1, -T, 1), 5, 5 - T), (back(1, T, 1), 5, 5 - T), (back(1, -T, 1), 5, T + 5), (forth(G, 0, 1), 1, G), (forth(1, 0, G), G, 1), (back(G, 0, 1), G, 1), (back(1, 0, G), 1, G)):
        case(f'the line {l}', value(band(x, l), 1), 0, w, 0)
        for i in range(3): k = [forth(1, 0, 1)] * 3; k[i] = l; case(f'the line {l} at place {i + 1}', value(band(x, *k), 1), 0, w, 0)
    for x in (-3, -2, 2, 3): case(f'{x} between -2 and 2', value(band(x, lim=(-2, 2, 1)), 1), 0, *((x, 0) if abs(x) == 2 else (M, 4))); case(f'{x} between -2 / 2 and 2 / 2', value(band(x, HALVES, lim=(-2, 2, 2)), 2), 0, *((x, 0) if abs(x) == 2 else (M, 4)))
    for lo, hi, x, ok in ((T, T, G, 0), (-T, -T, -G, 0), (-T, T, G, 1), (-T, T, -G, 1)): case(f'{x} between {lo} and {hi}', value(band(x, lim=(lo, hi, 1)), 1), 0, *((x, 0) if ok else (M, 4)))
    case('limits under 10^9', value(band(1, lim=(-1, G, G)), 1), 0, 1, 0); case('limits under 10^9, one above', value(band(1, lim=(-1, G - 1, G)), 1), 0, M, 4)
    for w, plus, over, want in ((G, 0, 1, 2 * G), (-G, 0, 1, -2 * G), (0, T, 1, T), (0, -T, 1, -T), (0, G, G, 1), (0, -G, G, -1)): case(f'weight {w}, plus {plus}, over {over}', total([(w, 2)], a=1, plus=plus, over=over), 0, want, 0)
    for k in (1, 8): case(f'{k} bands', total([(1, 1)] * k, a=1), 0, k, 0)
    for v, mask, w in ((65_535, 65_535, 65_535), (65_534, 65_535, 65_534), (65_535, 32_768, 32_768), (65_535, 1, 1), (32_767, 32_768, 0)): case(f'{v} and {mask}', clear(test(v, mask)), 0, 2 if w else 0, w); case(f'{v} and {mask}, allowed', clear(test(v, mask, w)), 0, 0, w)
    for k in range(16):
        case(f'bit {k}', clear(test(2 ** k, 65_535)), 0, 2, 2 ** k); case(f'the mask of bit {k}', clear(test(65_535, 2 ** k)), 0, 2, 2 ** k); case(f'all but bit {k}', clear(test(65_535 - 2 ** k, 2 ** k)), 0, 0, 0)

def halves():
    """Figures that lie on a half or beside it, with all signs. Here the figure is the fraction top * a / (low * b) with small whole numbers, and the nearest is the largest k with 2 k - 1 at most twice that."""
    global group; group = 'on and beside a half'; mark = [test(3, 4)] * 2
    def up(top, low, a, b):
        n, d = top * a, low * b; n, d = (n, d) if d > 0 else (-n, -d); k = -200
        while (2 * k + 1) * d <= 2 * n: k += 1
        return k
    SCALES = (1, 1), (3, 1), (1, 2), (3, 2), (5, 4)
    WAYS = ((0, ()), (1, (forth(1, 0, 1),)), (2, (back(1, 0, 1), forth(1, 0, 1), back(1, 0, 1))))
    for a, b in SCALES:
        for x in range(-7, 8):
            for d in (1, 2, 4):
                for lim in (None, (-9, 9, 1)): case(f'{x}/{d} times {a}/{b}, {lim}', value(band(x, forth(1, 0, d), lim=lim), a, b), 0, up(x, d, a, b), 0); case(f'{x}/{d} times {a}/{b}, back, {lim}', value(band(x, back(d, 0, 1), lim=lim), a, b), 0, up(x, d, a, b), 0)
                for t in ((), mark):
                    case(f'{x} over {d} times {a}/{b}, {len(t)}', total([(1, x)], *t, use=1, a=a, b=b, over=d), 0, up(x, d, a, b), 0); case(f'-1 times {x} over {d} times {a}/{b}, {len(t)}', total([(-1, x)], *t, use=1, a=a, b=b, over=d), 0, up(-x, d, a, b), 0)
                    case(f'plus {x} over {d} times {a}/{b}, {len(t)}', total([(1, 2), (-1, 2)], *t, a=a, b=b, plus=x, over=d), 0, up(x, d, a, b), 0)
        for p in range(-5, 6):
            for q in range(-5, 6):
                for n, l in WAYS:
                    if n and (p - q) % 2 == 0 and b == 1: continue
                    t = mark if n == 1 else (); x, y = band(p, *l), band(q, *l)
                    if p + q: case(f'difference {p} {q} {a}/{b}, {n}', index(1, x, y, *t, use=1, a=a, b=b), 0, up(p - q, p + q, a, b), 0)
                    case(f'soil {p} {q} {a}/{b}, {n}', index(2, x, y, *t, use=1, a=a, b=b), 0, up(3 * (p - q), 2 * (p + q) + 1, a, b), 0)
                    if min(p, q) >= 0:
                        if p + q: case(f'difference {p} {q} {a}/{b}, none, {n}', index(1, x, y, *t, a=a, b=b), 0, up(p - q, p + q, a, b), 0)
                        case(f'soil {p} {q} {a}/{b}, none, {n}', index(2, x, y, *t, a=a, b=b), 0, up(3 * (p - q), 2 * (p + q) + 1, a, b), 0)
                # modified: (2 p + 1 - r) / 2, where (2 p + 1)^2 - 8 (p - q) is the square of r
                r = [r for r in range(30) if r * r == (2 * p + 1) ** 2 - 8 * (p - q)]
                if r: case(f'modified {p} {q} {a}/{b}', index(3, p, q, use=1, a=a, b=b), 0, up(2 * p + 1 - r[0], 2, a, b), 0)
    # soil on a half: 3 (p - q) / (2 (p + q) + 1) is 3/2 or 1/2 for values in halves
    for p, q in ((1, 0), (0, 1), (3, 1), (1, 3), (-1, 0), (0, -1), (-3, 1), (-3, 2), (5, 2), (-2, -1), (-1, -2)):
        for a, b in SCALES:
            if p + q + 1: case(f'soil {p}/2 {q}/2 {a}/{b}', index(2, band(p, HALVES), band(q, HALVES), use=1, a=a, b=b), 0, up(3 * (p - q), 2 * (p + q + 1), a, b), 0)

def chance(n, seed):
    """Questions made by chance, small enough that ties and reasons are common, some of the size of real pixels, and some with one word changed. The answers are those of model.py."""
    global group; r = random.Random(seed); few = lambda *l: r.choice(l)
    def number(m=6): return few(r.randint(-m, m), r.randint(-m, m), r.randint(0, 50_000), r.randint(-G, G))
    def tests(): return [test(M if r.random() < .06 else few(0, r.randint(0, 40), r.randint(0, 65_535)), few(0, 8, 16, 24, 63, 2072, r.randint(0, 65_535)), *few((), (), (0, 3), tuple(r.randint(0, 9) for _ in range(r.randint(1, 16))))) for _ in range(few(0, 0, 0, 1, 1, 2, 3, 4))]
    def line(): return [r.randint(0, 1), *few((1, 0, few(1, 2, 3, 4, 10_000)), (275, -2 * 10 ** 6, 10 ** 7), OLI['red'], MSI['near'], (r.randint(1, 5), r.randint(-9, 9), r.randint(1, 5)), (r.randint(1, G), r.randint(-T, T), r.randint(1, G)))]
    def some_band(m=6):
        lines = [line() for _ in range(few(0, 0, 1, 1, 2, 3))]
        if lines and len(lines) < 3 and r.random() < .2: k = few(*lines); lines.append([1 - k[0], *k[1:]])
        low = r.randint(-8, 3); return band(M if r.random() < .04 else number(m), *lines, lim=few(None, None, None, None, ONE, (low, low + r.randint(0, 12), r.randint(1, 3))))
    def scale(): return few((1, 1), (1, 1), (2, 1), (1, 2), (10 ** 6, 1), (10 ** 6, 1), (r.randint(1, G), r.randint(1, G)))
    for i in range(n):
        kind = few(1, 2, 3, 3, 3, 3, 4, 4); group = 'by chance'; a, b = scale(); use = few(0, 1, 1)
        if kind == 1: q = clear(*tests())
        elif kind == 2: q = value(some_band(), a, b)
        elif kind == 3:
            p, s = some_band(), some_band()
            if r.random() < .35: d = few(1, 2, 4, 10); p, s = (band(r.randint(-12, 12), forth(1, 0, d)) for _ in 'pq')              # halves, roots without a remainder and a sum of 0
            q = index(few(1, 2, 3, 4), p, s, *tests(), use=use, zero=few(0, 1), a=a, b=b)
        else: q = total([(few(0, 1, -1, number()), some_band()) for _ in range(few(1, 1, 2, 3, 5, 8))], *tests(), use=use, a=a, b=b, plus=few(0, number(), r.randint(-T, T)), over=few(1, 2, 1016, r.randint(1, G)))
        if r.random() < .12: j = r.randrange(len(q)); q[j] = few(M, 0, 1, 2, -1, 17, 65_536, G + 1, -G - 1, T + 1, -T - 1, (q[j] or 0) + 1, (q[j] or 0) - 1); group = 'one word changed'
        case(f'{seed}/{i}', q, *model.values(q))

def everything(n=60_000, seed=1):
    asked.clear(); words(); sentences(); order(); places(); halves()
    if n: ends(); chance(n, seed)
    return asked
def check(run, n=60_000, seed=1):
    every = everything(n, seed)
    with tempfile.TemporaryDirectory(prefix='values-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, _, q, _ in every)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[3] != g]; mine = sum(text(model.values([None if v == 'M' else int(v) for v in q.split()])) != w for g, _, q, w in every if g not in ('by chance', 'one word changed') and w != '0 M 8'); count = {}  # reason 8 is allowed close to a half, and model.py never gives it
    for x in every: count[x[0]] = count.get(x[0], 0) + 1
    for (g, name, q, w), v in bad[:10]: print(f'WRONG {g}, {name}: {q[:200]}\n  {v[:200]}\n  and not {w[:200]}')
    print('examples: ' + ', '.join(f'{v} {k}' for k, v in count.items()) + f'; {len(bad)} wrong, {mine} wrong in model.py'); return len(bad) + mine
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
