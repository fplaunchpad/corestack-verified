"""The examples of the rule and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of
model.py. examples.py PROGRAM [COUNT SEED] runs them all, with COUNT made by chance, and with COUNT 0 only those whose answers model.py has no part in.
Each stands as [case(name, question, answer)]; M is missing."""
import itertools, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
asked = []; group = ''; M = None; G, P, BAND, DAY = 10 ** 9, 10 ** 15, 10 ** 40, 86_400_000; T = 10 ** 13
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def case(name, question, *answer): asked.append((group, name, text(question), text(answer)))
def flat(l): return [v for x in l for v in x]
NOTHING, DATES, SIZE, TIME, VALUE, QUALITY, LEAST, SCALE, THRESHOLD, DEGREE, RINGS, AREA = 2, *range(11, 22)

# {1 The formats, one function for each question}
def series(own=(), modis=(), A=0, B=32, S=16, L=16, cut=0, before=8, after=8, worst=0, fit=3, least=2, zero=0, a=10 ** 6, b=1): return [1, A, B, S, L, cut, before, after, worst, fit, least, zero, a, b, len(own), len(modis), *flat(own), *flat(modis)]
FIRST, THIRD, BEST = 0, 1, 2
def rings(l, threshold=1, degree=8, start=THIRD, inner=100, apart=50, a=1, b=1): return [2, threshold, degree, start, inner, apart, a, b, len(l), *l]
def cells(l, cell=100, least=3, ra=10_000, rb=1, aa=1, ab=1): return [3, cell, least, ra, rb, aa, ab, len(l), *flat(l)]
def at(day, *more, ms=0): return (day * DAY + ms, *more)
def figures(*l): return [v for x in l for v in ((M, int(x[1:])) if isinstance(x, str) else (x, 0))]
OWN = [at(0, 3, 1), at(32, 2, 2)]; MODIS = [at(0, 6000, 0), at(16, 4500, 0), at(32, 3000, 1)]
FULL, GONE, OPEN, ZERO = (500_000, 0, 10, 1), (M, 2, M, 0), (M, 3, M, 0), (0, 0, 10, 1)

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'
    def said(name, whole, dates, own=OWN, modis=MODIS, **more): case(name, series(own, modis, **more), 0, *whole, *flat(dates))
    line = (2, 0, 1, 10 ** 6); said('1', line, [FULL, (250_000, 1, 8, 0), ZERO]); day16 = lambda *l: [MODIS[0], *l, MODIS[2]]
    for g, mark in ((0, 8), (1, 5), (2, 2), (3, 2), (M, 2)): said(f'2 quality {g}', line, [FULL, (250_000, 1, mark, 0), ZERO], modis=day16(at(16, 4500, g)))
    for g, w, mark in ((1, 0, 10), (1, 1, 5), (3, 0, 10), (3, 1, 2)): said(f'3 quality {g}, worst {w}', line, [FULL, (250_000, 1, mark, 0), ZERO], modis=day16(at(10, 4000, 0), at(20, 5000, g)), worst=w)
    said('4 day 8', line, [FULL, (250_000, 1, 8, 0), ZERO], modis=day16(at(8, 4500, 0))); said('4 day 24', line, [FULL, GONE, ZERO], modis=day16(at(24, 3000, 1)))
    said('4 a millisecond before', (3, 0, 1, 750_000), [FULL, ZERO, ZERO], own=[*OWN, at(32, 1, 1, ms=-1)]); said('4 at day 32', line, [FULL, (250_000, 1, 8, 0), (0, 0, 10, 2)], own=[*OWN, at(32, 2, 2)])
    said('5', (2, 2, M, M), [(0, 0, 10, 2), OPEN, ZERO], own=[*OWN, at(1, 1, 3)], modis=[at(0, 6000, 0), at(16, 4500, 0), at(32, 6000, 0)]); said('5 the same two', (2, 0, 0, M), [(0, 0, 10, 2), (0, 1, 8, 0), ZERO], own=[*OWN, at(1, 1, 3)])
    said('5 three', line, [(500_000, 0, 10, 3), (250_000, 1, 8, 0), ZERO], own=[*OWN, at(1, 1, 3), at(15, 9, 1)]); said('6', (1, 1, M, M), [FULL, OPEN, OPEN], own=OWN[:1])
    said('7', (2, 2, M, M), [FULL, OPEN, ZERO], modis=[at(d, 6000, 0) for d in (0, 16, 32)]); said('8', (2, 0, 0, M), [FULL, (500_000, 1, 8, 0), FULL], own=[OWN[0], at(32, 3, 1)])
    said('9', (1, 1, M, M), [FULL, GONE, GONE], own=OWN[:1], modis=MODIS[:1]); said('9 missing', line, [FULL, GONE, ZERO], modis=day16(at(16, M, 0)))
    said('10', (2, 0, -1, 10 ** 6), [ZERO, (250_000, 1, 8, 0), FULL], own=[at(0, 2, 2), at(32, 3, 1)]); said('10 outside', line, [FULL, (1_500_000, 1, 8, 0), ZERO], modis=day16(at(16, 12_000, 0)))
    said('11', line, [FULL, (250_000, 1, 8, 0), ZERO], own=[*OWN, at(16, 0, 0)]); said('11 zero', (3, 0, 1, 750_000), [FULL, ZERO, ZERO], own=[*OWN, at(16, 0, 0)], zero=1)
    for z in (0, 1): said(f'11 below 0, {z}', line, [FULL, (250_000, 1, 8, 0), ZERO], own=[*OWN, at(16, 5, -1)], zero=z)
    said('12', (1, 1, M, M), [FULL, OPEN, OPEN], cut=1); said('13 fit to', (1, 1, M, M), [FULL, OPEN, ZERO], fit=0); said('13 least', (2, 1, M, M), [FULL, OPEN, ZERO], least=3)
    for fit, g, taken in ((0, (0, 1), 0), (1, (1, 2), 0), (1, (0, 2), 1), (2, (2, 3), 0), (2, (1, 2), 1)):    # a median that is no whole number, or that is FIT TO
        said(f'33 qualities {g}, fit to {fit}', line if taken else (1, 1, M, M), [FULL, (250_000, 1, 8, 0) if taken else OPEN, ZERO], modis=[*MODIS[:2], *(at(32, 3000, v) for v in g)], fit=fit)
    said('14', (3, 0, 1, 107_143), [(100_000, 0, 10, 1), (300_000, 0, 10, 1), (214_286, 1, 8, 0), (200_000, 0, 10, 1)], B=48, own=[at(0, 11, 9), at(16, 13, 7), at(48, 12, 8)], modis=[at(16 * i, i + 1, 0) for i in range(4)])
    said('15', (0, 1, M, M), [GONE] * 3, own=[], modis=[])
    fall = [100_000 - 1000 * i for i in range(29)]
    for t, w in ((3000, (1450, 0, 1, 7000)), (6000, (1450, 0, 1, 7000)), (6001, (1450, 0, 0, 7000)), (7000, (1450, 0, 0, 7000)), (7001, (M, 2, 0, M))): case(f'16 {t}', rings(fall, t), 0, *w)
    for s in (FIRST, BEST): case(f'16 start {s}', rings(fall, 7001, start=s), 0, 1450, 0, 0, 9000)
    for s in (FIRST, THIRD, BEST): case(f'16 rising {s}', rings(fall[::-1], start=s), 0, M, 2, 0, M)
    l = [60, 50, 40, 30, 30, 30, 30, 20, 10]; case('17', rings(l, 10, start=FIRST), 0, 400, 0, 1, 10); case('17 eleven', rings(l, 11, start=FIRST), 0, M, 2, 1, M); case('17 third', rings(l, 10), 0, M, 2, 1, M)
    l = [40] * 3 + [30] * 4; case('18', rings(l, 3, start=FIRST), 0, 250, 0, 0, 3); case('18 four', rings(l, 4, start=FIRST), 0, M, 2, 0, M)
    l = [0] * 6 + [-28]; case('19', rings(l, 3, 1, FIRST), 0, 250, 0, 0, 3); case('19 degree 8', rings(l, 3, 8, FIRST), 0, M, 2, 0, M); case('19 degree 0', rings(l, 1, 0, FIRST), 0, M, 2, 0, M)
    l = [30, 20, 10, 0, 20, 40, 60, 50, 40, 30, 30, 30, 30]; case('34 best', rings(l, 10, 12, BEST), 0, 250, 0, 0, 10); case('34 third', rings(l, 10, 12), 0, 550, 0, 0, 10)
    down = lambda n: [-i * i for i in range(n)]    # piece j has the slope -(6 j + 3)
    case('35 25 rings', rings(down(25), 180), 0, M, 2, 1, M); case('35 25 rings, 181', rings(down(25), 181), 0, M, 2, 0, M); case('35 26 rings', rings(down(26), 180), 0, 1300, 0, 1, 180); case('35 26 rings, 181', rings(down(26), 181), 0, M, 2, 0, M)
    one = lambda p, q, v: case('36', series([at(0, p, q)], B=0), 0, 0, 1, M, M, v, 0, 10, 1)
    one(10_120_012_560, 526_358_000, 901_120); one(100_397_030_317_560, 5_022_524_108_000, 904_714); one(432_983_095_695_210_240, 156_304_976_752_715_680, 469_513)
    case('20', rings([5, 4, 3, 2], start=BEST), 0, M, 2, 0, M); case('21', rings([*fall[:-1], M]), 0, M, 1, M, M); case('21 numbers', rings([-10 ** 6] * 29), 0, M, 2, 0, M)
    def got(name, l, *w, **more): case(name, cells(l, **more), 0, *figures(*w))
    got('22', [(1, 1), (2, 3), (4, 2)], 2143, 2, 1071, 3333, 1, 1, 250, cell=40); got('23', [(0, 0), (0, 4), (2, 2), (2, 8)], 15_000, 2, 2571, 15_000, 2, 2, 200)
    got('24', [(5, 1), (5, 2), (5, 4)], *['M2'] * 5, 3, 300); got('24 equal y', [(1, 3), (2, 3), (4, 3)], 0, 3, 'M3', 0, 3, 1, 100); got('24 all equal', [(5, 3)] * 3, *['M2'] * 5, 2, 200)
    got('25', [(1, 2), (2, 4)], *['M1'] * 5, 2, 150); got('25 least 2', [(1, 2), (2, 4)], 20_000, 0, 10_000, 20_000, 0, 2, 150, least=2); got('25 one', [(5, 6)], *['M1'] * 5, 1, 100)
    got('26', [(1, 1), (2, 2), (3, 3), (4, 4), (5, 50)], 100_000, -18, 5525, 10_000, 0, 0, 0); got('27', [(10, 20), (20, 40), (30, 60)], 20_000, 0, 10_000, 20_000, 0, 20, 2000)
    group = 'refusals of the rule'
    case('28 B below A', series(A=5, B=4), DATES); case('28 S', series(modis=[(-1, 1, 4)], S=0), DATES); case('28 401 dates', series(A=0, B=400, S=1), SIZE); case('28 400 dates', series(A=0, B=399, S=1), 0, 0, 1, M, M, *GONE * 400)
    case('29 MODIS', series(modis=[(0, M, M)] * 10_001), SIZE); case('29 own', series([(0, M, M)] * 10_001), SIZE); case('29 own time', series([(-1, M, M)]), TIME); case('29 MODIS time', series(modis=[(T + 1, M, M)]), TIME)
    case('30 own', series([at(900, M, BAND + 1)]), VALUE); case('30 MODIS', series(modis=[at(900, G + 1, M)]), VALUE); case('30 quality', series(modis=[at(900, M, 4)]), QUALITY); case('30 accepted', series([at(0, M, BAND)]), 0, 0, 1, M, M, *GONE * 3)
    case('30 fit to', series(fit=4), QUALITY); case('30 least', series(least=1), LEAST); case('30 scale', series(b=0), SCALE); case('30 three at once', series([(-1, BAND + 1, 1)], [(0, 1, 4)]), TIME)
    case('31 three', rings([1, 2, 3]), SIZE); case('31 65', rings([M] * 65, 0), SIZE); case('31 value', rings([M, 1, 2, P + 1], 0), VALUE); case('31 threshold', rings([M] * 4, 0), THRESHOLD); case('31 degree', rings([M] * 4, degree=13), DEGREE)
    case('31 apart', rings([M] * 4, apart=0), RINGS); case('31 scale', rings([M] * 4, a=0), SCALE); case('32 none', cells([], cell=0), SIZE); case('32 1,001', cells([(0, 0)] * 1001), SIZE); case('32 value', cells([(0, P + 1)], cell=0), VALUE)
    case('32 cell', cells([(0, 0)], cell=0), AREA); case('32 least', cells([(0, 0)], least=1), LEAST); case('32 scale', cells([(0, 0)], aa=0), SCALE)

# Questions and answers as the program reads and gives them, both worked out by hand from one sentence of the rule each. No other program had a part in them, so
# they hold also when model.py and both statements have one and the same mistake.
LINES = """
## 1, a half goes up, also below 0
3 1 2 1 2 1 1 2 0 5 1 10 | 0 3 0 5 0 1 0 3 0 5 0 7 0 70000 0
3 1 2 1 2 1 1 2 0 -5 1 -10 | 0 -2 0 -5 0 1 0 -2 0 -5 0 8 0 80000 0
3 16 2 1 1 1 1 1 0 1 | 0 M 1 M 1 M 1 M 1 M 1 1 0 625 0
3 10000000 2 1 1 1 2 1 0 500 | 0 M 1 M 1 M 1 M 1 M 1 250 0 1 0
3 10000000 2 1 1 1 2 1 0 499 | 0 M 1 M 1 M 1 M 1 M 1 250 0 0 0
## 1, an image is in the days from the first moment on
1 1 1 1 1 0 0 1 0 3 2 0 1 1 1 0 86400000 5 0 | 0 0 1 M M 1 0 10 1
1 1 1 1 1 0 0 1 0 3 2 0 1 1 1 0 86399999 5 0 | 0 0 1 M M M 2 M 0
1 1 1 1 1 0 0 1 0 3 2 0 1 1 1 0 172799999 5 0 | 0 0 1 M M 1 0 10 1
1 1 1 1 1 0 0 1 0 3 2 0 1 1 1 0 172800000 5 0 | 0 0 1 M M M 2 M 0
1 1 1 1 1 0 0 1 0 3 2 0 1 1 0 1 86400000 5 0 | 0 0 1 M M M 3 M 0
1 1 1 1 1 0 0 1 0 3 2 0 1 1 0 1 86399999 5 0 | 0 0 1 M M M 2 M 0
1 1 1 1 1 0 0 1 0 3 2 0 1 1 0 1 172800000 5 0 | 0 0 1 M M M 2 M 0
1 1 1 1 1 0 0 0 0 3 2 0 1 1 0 1 86400000 5 0 | 0 0 1 M M M 2 M 0
1 1 1 1 1 0 1 0 0 3 2 0 1 1 0 1 0 5 0 | 0 0 1 M M M 3 M 0
1 1 1 1 1 0 1 0 0 3 2 0 1 1 0 1 86400000 5 0 | 0 0 1 M M M 2 M 0
## 3, the dates end at B, and with cut so do the images
1 0 5 3 9 0 0 0 0 3 2 0 1 1 1 0 518400000 1 0 | 0 0 1 M M 1 0 10 1 1 0 10 1
1 0 5 3 9 1 0 0 0 3 2 0 1 1 1 0 518400000 1 0 | 0 0 1 M M M 2 M 0 M 2 M 0
1 0 5 3 9 1 0 0 0 3 2 0 1 1 1 0 431999999 1 0 | 0 0 1 M M 1 0 10 1 1 0 10 1
1 0 5 3 9 1 0 0 0 3 2 0 1 1 1 0 432000000 1 0 | 0 0 1 M M M 2 M 0 M 2 M 0
1 0 6 3 1 1 0 0 0 3 2 0 1 1 1 0 0 1 0 | 0 0 1 M M 1 0 10 1 M 2 M 0 M 2 M 0
1 5 5 3 9 1 0 0 0 3 2 0 1 1 1 0 432000000 1 0 | 0 0 1 M M M 2 M 0
## 3, the value of an image
1 0 0 1 1 0 0 0 0 3 2 0 1 1 1 0 0 0 7 | 0 0 1 M M -1 0 10 1
1 0 0 1 1 0 0 0 0 3 2 1 1 1 1 0 0 0 0 | 0 0 1 M M 0 0 10 1
1 0 0 1 1 0 0 0 0 3 2 0 1 1 1 0 0 0 0 | 0 0 1 M M M 2 M 0
1 0 0 1 1 0 0 0 0 3 2 1 1 1 1 0 0 M 0 | 0 0 1 M M M 2 M 0
1 0 0 1 1 0 0 0 0 3 2 1 1 1 1 0 0 0 M | 0 0 1 M M M 2 M 0
1 0 0 1 1 0 0 0 0 3 2 1 1 1 1 0 0 -1 1 | 0 0 1 M M M 2 M 0
1 0 0 1 1 0 0 0 0 3 2 1 1 1 1 0 0 1 -1 | 0 0 1 M M M 2 M 0
1 0 0 1 1 0 0 0 0 3 2 0 9 2 1 0 0 2 1 | 0 0 1 M M 2 0 10 1
## 3, the median of two is the mean, and equal ones count
1 0 0 1 1 0 0 0 0 3 2 0 4 1 2 0 0 1 0 1 1 1 | 0 0 1 M M 2 0 10 2
1 0 0 1 1 0 0 0 0 3 2 0 4 1 3 0 0 1 0 1 1 1 2 1 1 | 0 0 1 M M 0 0 10 3
1 0 0 1 1 0 0 0 0 3 2 0 4 1 4 0 0 1 1 1 1 0 2 1 1 3 1 0 | 0 0 1 M M 2 0 10 4
## 3, a line of two dates one day apart, and a third that is filled: y = 1 at 10, 0 at 20
1 0 2 1 1 0 0 1 0 3 2 0 100 1 2 3 0 1 0 86400000 1 1 0 10 0 86400000 20 0 172800000 13 0 | 0 2 0 -1 1000000 100 0 10 1 0 0 10 1 70 1 8 0
1 0 2 1 1 0 0 1 0 3 2 0 100 1 2 4 0 1 0 86400000 1 1 0 10 0 86400000 20 0 172800000 13 1 172800001 M 2 | 0 2 0 -1 1000000 100 0 10 1 0 0 10 1 70 1 10 0
1 0 2 1 1 0 0 1 0 3 2 0 100 1 2 4 0 1 0 86400000 1 1 0 10 0 86400000 20 0 172800000 13 2 172800001 M 3 | 0 2 0 -1 1000000 100 0 10 1 0 0 10 1 70 1 2 0
1 0 2 1 1 0 0 1 0 3 2 0 100 1 2 4 0 1 0 86400000 1 1 0 10 0 86400000 20 0 172800000 13 M 172800001 M 1 | 0 2 0 -1 1000000 100 0 10 1 0 0 10 1 70 1 5 0
1 0 2 1 1 0 0 1 1 1 2 0 100 1 2 4 0 1 0 86400000 1 1 0 10 0 1 M 2 86400000 20 0 172800000 13 0 | 0 1 1 M M 100 0 10 1 0 0 10 1 M 3 M 0
1 0 2 1 1 0 0 1 0 1 2 0 100 1 2 4 0 1 0 86400000 1 1 0 10 0 1 M 2 86400000 20 0 172800000 13 0 | 0 2 0 -1 1000000 100 0 10 1 0 0 10 1 70 1 8 0
1 0 2 1 1 0 0 1 0 2 2 0 100 1 2 3 0 1 0 86400000 1 1 0 10 M 86400000 20 0 172800000 13 0 | 0 1 1 M M 100 0 10 1 0 0 10 1 M 3 M 0
1 0 2 1 1 0 0 1 0 3 2 0 100 1 2 3 0 1 0 86400000 1 1 0 10 M 86400000 20 0 172800000 25 0 | 0 2 0 -1 1000000 100 0 10 1 0 0 10 1 -50 1 8 0
1 0 2 1 1 0 0 1 0 3 2 0 100 3 2 3 0 1 0 86400000 1 1 0 10 0 86400000 20 0 172800000 13 0 | 0 2 0 -1 1000000 33 0 10 1 0 0 10 1 23 1 8 0
## 4, places, pieces and starts: a straight fall of 10 in each step
2 1 1 0 0 1 1 1 5 40 30 20 10 0 | 0 3 0 0 10
2 10 1 0 0 1 1 1 5 40 30 20 10 0 | 0 3 0 0 10
2 11 1 0 0 1 1 1 5 40 30 20 10 0 | 0 M 2 0 M
2 1 1 1 0 1 1 1 8 70 60 50 40 30 20 10 0 | 0 M 2 1 M
2 1 1 2 0 1 1 1 8 70 60 50 40 30 20 10 0 | 0 6 0 1 20
2 1 1 1 0 1 1 1 11 100 90 80 70 60 50 40 30 20 10 0 | 0 9 0 1 10
2 30 1 0 5 2 1 3 11 100 90 80 70 60 50 40 30 20 10 0 | 0 23 0 1 10
2 31 1 0 5 2 1 3 11 100 90 80 70 60 50 40 30 20 10 0 | 0 M 2 1 M
2 41 1 0 5 2 1 3 11 100 90 80 70 60 50 40 30 20 10 0 | 0 M 2 0 M
2 1 0 2 0 1 1 1 4 M 0 0 0 | 0 M 1 M M
2 1 8 2 0 1 1 1 4 0 0 0 M | 0 M 1 M M
## 4, the squares below 0: the slope of piece j is -(6 j + 3), so score(k, j) is 3 (j + 1)^2 - 3 k^2, and the flag looks at 108, 144 and 180
2 180 2 1 0 1 1 1 28 0 -1 -4 -9 -16 -25 -36 -49 -64 -81 -100 -121 -144 -169 -196 -225 -256 -289 -324 -361 -400 -441 -484 -529 -576 -625 -676 -729 | 0 24 0 1 180
2 181 2 1 0 1 1 1 28 0 -1 -4 -9 -16 -25 -36 -49 -64 -81 -100 -121 -144 -169 -196 -225 -256 -289 -324 -361 -400 -441 -484 -529 -576 -625 -676 -729 | 0 M 2 0 M
2 181 12 0 0 1 1 1 28 0 -1 -4 -9 -16 -25 -36 -49 -64 -81 -100 -121 -144 -169 -196 -225 -256 -289 -324 -361 -400 -441 -484 -529 -576 -625 -676 -729 | 0 24 0 0 192
## 4, best: a profile that rises first, -(i - 3)^2 with the slopes 3, -3, -9, -15, and -(i - 6)^2 with 9, 3, -3, -9
2 10 2 2 0 1 1 1 13 -9 -4 -1 0 -1 -4 -9 -16 -25 -36 -49 -64 -81 | 0 9 0 1 12
2 13 2 2 0 1 1 1 13 -9 -4 -1 0 -1 -4 -9 -16 -25 -36 -49 -64 -81 | 0 M 2 1 M
2 3 2 2 0 1 1 1 13 -36 -25 -16 -9 -4 -1 0 -1 -4 -9 -16 -25 -36 | 0 9 0 1 3
2 3 2 0 0 1 1 1 13 -36 -25 -16 -9 -4 -1 0 -1 -4 -9 -16 -25 -36 | 0 M 2 1 M
## 4, several pieces with one score: the smallest start, then the farthest
2 10 8 2 0 1 1 1 9 0 0 0 0 0 0 0 0 0 | 0 M 2 0 M
## 5, the middle slope and what has no slope
3 100 2 1 1 1 1 2 3 9 3 1 | 0 M 2 M 2 M 2 M 2 M 2 4 0 400 0
3 1 2 1 1 1 1 3 0 0 1 1 2 5 | 0 3 0 0 0 1 0 3 0 -1 0 0 0 0 0
3 1 2 10 1 10 1 3 0 0 0 4 1 1 | 0 -10 0 20 0 1 0 -10 0 10 0 0 0 0 0
## a value of MODIS below 0 is a value
1 0 16 16 16 0 8 8 0 3 2 0 1000000 1 1 1 0 1 1 1382400000 -1 0 | 0 0 1 M M 0 0 10 1 M 3 M 0
## a value of MODIS of 0 is a value
1 0 16 16 16 0 8 8 0 3 2 0 1000000 1 1 1 0 1 1 1382400000 0 0 | 0 0 1 M M 0 0 10 1 M 3 M 0
## the flag from piece 1 looks as far as piece 6: only the pieces 1 to 6 fall by 3 or more
2 3 12 0 0 1 1 1 20 0 0 0 0 -1 -2 -3 -3 -3 -3 -4 -4 -5 -5 -5 -5 -6 -7 -8 -9 | 0 M 2 1 M
## two equal cells are two among the slopes too
3 1 2 1 1 1 1 4 0 0 0 0 0 1 2 1 | 0 0 0 0 0 0 0 1 0 1 0 1 0 5000 0
## two cells with the same y give the slope 0
3 1 2 10000 1 1 1 3 0 0 1 0 2 1 | 0 5000 0 0 0 7500 0 5000 0 0 0 1 0 10000 0
## without a cut a filled value can be below -1
1 0 32 16 16 0 8 8 0 3 2 0 1 1 2 3 0 1 1 1382400000 0 1 0 2 0 1382400000 1 0 2764800000 0 0 | 0 2 0 1 1000000 0 0 10 1 -1 0 10 1 -2 1 8 0
## an image without a value is not in the number
1 0 0 16 16 0 8 8 0 3 2 0 1000000 1 2 0 0 1 1 0 M M | 0 0 1 M M 0 0 10 1
## two equal images of MODIS are two
1 0 32 16 16 0 8 8 0 3 2 0 1000000 1 2 5 0 1 1 1382400000 0 1 0 0 0 1382400000 4 0 2764800000 1 0 2764800000 1 0 2764800000 3 0 | 0 2 0 -1 1000000 0 0 10 1 -1000000 0 10 1 -250000 1 8 0
## the sign of a slope that is 0 in millionths
1 0 16 16 16 0 8 8 0 3 2 0 1000000 1 2 2 0 1 1 1382400000 0 1 0 10000000 0 1382400000 0 0 | 0 2 0 1 1000000 0 0 10 1 -1000000 0 10 1
## the median of MODIS can be a half
1 0 32 16 16 0 8 8 0 3 2 0 1000000 1 2 4 0 1 1 1382400000 0 1 0 2 0 1382400000 0 0 2764800000 0 0 2764800000 1 0 | 0 2 0 1 1000000 0 0 10 1 -1000000 0 10 1 -750000 1 8 0
## the line goes through the own values before they are rounded
1 0 32 16 16 0 8 8 0 3 2 0 1 1 2 3 0 3 1 1382400000 0 1 0 2 0 1382400000 0 0 2764800000 3 0 | 0 2 0 1 1000000 1 0 10 1 -1 0 10 1 1 1 8 0
## the worst quality can be the first of three
1 0 32 16 16 0 8 8 1 3 2 0 1000000 1 2 5 0 1 1 1382400000 0 1 0 2 0 1382400000 0 0 2764800000 1 2 2764800000 1 0 2764800000 1 1 | 0 2 0 1 1000000 0 0 10 1 -1000000 0 10 1 -500000 1 2 0
"""
def sentences():
    global group
    for l in LINES.strip().split('\n'):
        if l.startswith('## '): group = 'by hand'; name = l[3:]
        else: q, w = l.split(' | '); asked.append((group, name, q, w))

def limits():
    """The two ends of each range and the two numbers beside them, with answers that need no working out: no images, rings of M, and one cell at 0."""
    global group; group = 'limits'
    def put(what, make, code, ends, beside, good):
        for v in ends: case(f'{what} {v}', make(v), *good)
        for v in beside: case(f'{what} {v}', make(v), code)
    none = lambda dates: (0, 0, 1, M, M, *GONE * dates); one = none(1); lost = (0, M, 1, M, M); empty = (0, *figures(*['M1'] * 5, 0, 0))
    def dates(**more): return series(**dict(A=0, B=0) | more)
    put('A and B', lambda v: dates(A=v, B=v), DATES, (0, 84_005), (-1, 84_006), one)
    for k in 'SL': put(k, lambda v: dates(**{k: v}), DATES, (1, 366), (0, 367), one)
    for k in ('before', 'after'): put(k, lambda v: dates(**{k: v}), DATES, (0, 366), (-1, 367), one)
    put('fit to', lambda v: dates(fit=v), QUALITY, (0, 3), (-1, 4), one); put('least', lambda v: dates(least=v), LEAST, (2, 400), (1, 401), one)
    for k in 'ab': put(k, lambda v: dates(**{k: v}), SCALE, (1, G), (0, G + 1), one); put(k, lambda v: rings([M] * 4, **{k: v}), SCALE, (1, G), (0, G + 1), lost)
    far = lambda d, *l: (d * DAY, *l)
    put('time', lambda v: dates(own=[(v, M, M)], A=9, B=9), TIME, (0, T), (-1, T + 1), one); put('time of MODIS', lambda v: dates(modis=[(v, M, M)], A=9, B=9, before=0), TIME, (0, T), (-1, T + 1), one)
    for i in (0, 1): put('band', lambda v: dates(own=[far(50, *([v, M], [M, v])[i])]), VALUE, (-BAND, BAND), (-BAND - 1, BAND + 1), one)
    put('value of MODIS', lambda v: dates(modis=[far(50, v, M)]), VALUE, (-G, G), (-G - 1, G + 1), one); put('quality', lambda v: dates(modis=[far(50, M, v)]), QUALITY, (0, 3), (-1, 4), one)
    put('own images', lambda v: dates(own=[far(50, M, M)] * v), SIZE, (0, 10_000), (10_001,), one); put('images of MODIS', lambda v: dates(modis=[far(50, M, M)] * v), SIZE, (0, 10_000), (10_001,), one)
    put('dates', lambda v: dates(B=3 * v - 1, S=3), SIZE, (400,), (401,), none(400)); put('dates', lambda v: dates(B=3 * v - 3, S=3), SIZE, (400,), (401,), none(400))
    put('rings', lambda v: rings([M] * v), SIZE, (4, 64), (3, 65), lost); put('ring', lambda v: rings([M, M, M, v]), VALUE, (-P, P), (-P - 1, P + 1), lost); put('threshold', lambda v: rings([M] * 4, v), THRESHOLD, (1, P), (0, P + 1), lost); put('degree', lambda v: rings([M] * 4, degree=v), DEGREE, (0, 12), (-1, 13), lost)
    put('inner', lambda v: rings([M] * 4, inner=v), RINGS, (0, 10 ** 6), (-1, 10 ** 6 + 1), lost); put('apart', lambda v: rings([M] * 4, apart=v), RINGS, (1, 10 ** 6), (0, 10 ** 6 + 1), lost)
    put('cells', lambda v: cells([(0, 0)] * v, least=1000), SIZE, (1, 999), (0, 1001), empty); put('cell', lambda v: cells([(0, 0)], v), AREA, (1, 10 ** 18), (0, 10 ** 18 + 1), empty); put('least of cells', lambda v: cells([(0, 0)], least=v), LEAST, (2, 1000), (1, 1001), empty)
    case('1,000 cells', cells([(0, 0)] * 1000, least=1000), 0, *figures(*['M2'] * 5, 0, 0))
    for k in ('ra', 'rb', 'aa', 'ab'): put(k, lambda v: cells([(0, 0)], **{k: v}), SCALE, (1, G), (0, G + 1), empty)
    put('x', lambda v: cells([(v, v)]), VALUE, (-P, P), (-P - 1, P + 1), empty); put('x beside 0', lambda v: cells([(v, 0)], cell=10 ** 18, aa=1, ab=G), VALUE, (-P, P), (-P - 1, P + 1), (0, *figures(*['M1'] * 5, 10 ** 6, 10))); put('y beside 0', lambda v: cells([(0, v)], cell=10 ** 18, aa=1, ab=G), VALUE, (-P, P), (-P - 1, P + 1), (0, *figures(*['M1'] * 5, 10 ** 6, 10)))

def refusals():
    """Each part of each question at both ends of its range and beside them, with each choice of the other arguments: usual ones, empty lists, missing parts, and
    images outside all windows. A refusal gets its name whatever stands behind it in the order, and an end of a range is answered."""
    global group; group = 'ends of the ranges'
    far = at(900); lists = {'usual': (OWN, MODIS), 'empty': ((), ()), 'no own': ((), MODIS), 'no MODIS': (OWN, ()), 'missing': ([at(0, M, M)], [at(0, M, M)]), 'far': ([(*far, 3, 1)], [(*far, 5, 0)]), 'below 0': ([at(0, -1, -1)] * 2, [at(0, -5, 3)] * 2)}
    choices = [dict(cut=c, worst=w, zero=z) for c in (0, 1) for w in (0, 1) for z in (0, 1)]
    def answered(name, q): w = model.values(q); assert w[0] == 0, name; case(name, q, *w)
    def series_end(what, code, good, wrong):
        """[good] and [wrong] are sets of arguments: the first are answered and the others refused, whatever the lists and the flags are."""
        for kind, (own, modis) in lists.items():
            for c in choices:
                for g in good: answered(f'{what} {g} with {kind}', series(own, modis, **(c | g)))
                for g in wrong: case(f'{what} {g} with {kind}', series(own, modis, **(c | g)), code)
    series_end('dates', DATES, [dict(A=0, B=0), dict(A=84_005, B=84_005), dict(A=7, B=7)], [dict(A=-1, B=0), dict(A=-1, B=-1), dict(A=84_006, B=84_006), dict(A=84_005, B=84_006), dict(A=1, B=0), dict(A=8, B=7), dict(A=84_005, B=0)])
    for k in ('S', 'L'): series_end(k, DATES, [{k: 1}, {k: 366}], [{k: 0}, {k: 367}, {k: -1}])
    for k in ('before', 'after'): series_end(k, DATES, [{k: 0}, {k: 366}], [{k: -1}, {k: 367}])
    # The number of dates is (B - A) / S + 1 without the rest: 400 and 401 with several steps.
    for s in (1, 2, 16, 200): series_end(f'dates of {s} days', SIZE, [dict(A=3, B=3 + 400 * s - 1, S=s)] if s > 1 else [dict(A=3, B=402, S=1)], [dict(A=3, B=3 + 400 * s, S=s), dict(A=0, B=84_005, S=s)])
    series_end('fit to', QUALITY, [dict(fit=0), dict(fit=3)], [dict(fit=-1), dict(fit=4)]); series_end('least', LEAST, [dict(least=2), dict(least=400)], [dict(least=1), dict(least=401), dict(least=0), dict(least=-2)])
    for k in 'ab': series_end(k, SCALE, [{k: 1}, {k: G}], [{k: 0}, {k: G + 1}, {k: -1}])
    # One image that is wrong: alone, before and behind others, in both lists, and beside parts that are missing.
    def image(what, code, own_good, own_wrong, modis_good, modis_wrong):
        for front, behind in itertools.product((0, 1, 3), (0, 1)):
            for other in ((), 'usual'):
                a, m = [OWN[0]] * front, [OWN[1]] * behind; b, n = [MODIS[0]] * front, [MODIS[2]] * behind; o, p = ((OWN, MODIS) if other else ((), ()))
                for x in own_good: answered(f'{what} own {x}', series([*a, x, *m], p))
                for x in own_wrong: case(f'{what} own {x}', series([*a, x, *m], p), code)
                for x in modis_good: answered(f'{what} MODIS {x}', series(o, [*b, x, *n]))
                for x in modis_wrong: case(f'{what} MODIS {x}', series(o, [*b, x, *n]), code)
    vs = (0, 5, M); image('time', TIME, [(t, p, q) for t in (0, T) for p in vs for q in vs], [(t, p, q) for t in (-1, T + 1) for p in vs for q in vs], [(t, v, g) for t in (0, T) for v in vs for g in (0, 3, M)], [(t, v, g) for t in (-1, T + 1) for v in vs for g in (0, 3, M)])
    for d in (0, 16, 900):
        image('band', VALUE, [at(d, *x) for v in (BAND, -BAND) for o in (0, 5, -1, M) for x in ((v, o), (o, v))], [at(d, *x) for v in (BAND + 1, -BAND - 1) for o in (0, 5, -1, M) for x in ((v, o), (o, v))], [at(d, v, g) for v in (G, -G) for g in (0, 3, M)], [at(d, v, g) for v in (G + 1, -G - 1) for g in (0, 3, M)])
        image('quality', QUALITY, [], [], [at(d, v, g) for v in (0, 5, -5, M) for g in (0, 1, 2, 3, M)], [at(d, v, g) for v in (0, 5, -5, M) for g in (-1, 4)])
    for own, modis in itertools.product(*[(0, 1, 9999, 10_000, 10_001)] * 2):
        if max(own, modis) > 1:
            for wrong in (False, True): q = series([at(0, M, 5)] * own, [at(0, M, M)] * modis, fit=9 if wrong and max(own, modis) > 10_000 else 3); case(f'{own} and {modis} images', q, *((SIZE,) if max(own, modis) > 10_000 else (0, 0, 1, M, M, *GONE * 3)))
    # Rings.
    profiles = {'four': [5, 4, 3, 2], 'missing': [M] * 4, 'one missing': [1, 2, M, 4, 5], 'fall': [100 - i for i in range(29)], 'flat': [0] * 64, 'last missing': [*range(10), M]}
    def rings_end(what, code, good, wrong):
        for (kind, l), s in itertools.product(profiles.items(), (FIRST, THIRD, BEST)):
            for g in good: answered(f'{what} {g} with {kind}', rings(l, **({'start': s} | g)))
            for g in wrong: case(f'{what} {g} with {kind}', rings(l, **({'start': s} | g)), code)
    rings_end('threshold', THRESHOLD, [dict(threshold=1), dict(threshold=P)], [dict(threshold=0), dict(threshold=P + 1), dict(threshold=-1)]); rings_end('degree', DEGREE, [dict(degree=0), dict(degree=12)], [dict(degree=-1), dict(degree=13)])
    rings_end('inner', RINGS, [dict(inner=0), dict(inner=10 ** 6)], [dict(inner=-1), dict(inner=10 ** 6 + 1)]); rings_end('apart', RINGS, [dict(apart=1), dict(apart=10 ** 6), dict(inner=10 ** 6, apart=10 ** 6)], [dict(apart=0), dict(apart=10 ** 6 + 1), dict(apart=-1)])
    for k in 'ab': rings_end(k, SCALE, [{k: 1}, {k: G}], [{k: 0}, {k: G + 1}, {k: -1}])
    for s in (FIRST, THIRD, BEST):
        for n in (0, 1, 2, 3, 65, 66):
            for v in (M, 0, 7, P + 1): case(f'{n} rings of {v}', rings([v] * n, start=s), SIZE)
        for n in (4, 5, 6, 7, 8, 63, 64):
            for v in (M, 0, P, -P): answered(f'{n} rings of {v}', rings([v] * n, start=s))
            for i in {0, 1, n // 2, n - 2, n - 1}:
                for o in (0, M):
                    for v in (P, -P): answered(f'{n} rings, {v} at {i}', rings([*[o] * i, v, *[o] * (n - 1 - i)], start=s))
                    for v in (P + 1, -P - 1): case(f'{n} rings, {v} at {i}', rings([*[o] * i, v, *[o] * (n - 1 - i)], start=s), VALUE)
    # Cells.
    pairs = {'one': [(1, 2)], 'equal x': [(3, 1), (3, 2)], 'equal y': [(1, 3), (2, 3)], 'usual': [(1, 1), (2, 3), (4, 2)], 'nothing': [(0, 0)] * 5}
    def cells_end(what, code, good, wrong):
        for kind, l in pairs.items():
            for least in (2, 3):
                for g in good: answered(f'{what} {g} with {kind}', cells(l, **({'least': least} | g)))
                for g in wrong: case(f'{what} {g} with {kind}', cells(l, **({'least': least} | g)), code)
    cells_end('cell', AREA, [dict(cell=1), dict(cell=10 ** 18)], [dict(cell=0), dict(cell=10 ** 18 + 1), dict(cell=-1)]); cells_end('least', LEAST, [dict(least=2), dict(least=1000)], [dict(least=1), dict(least=1001), dict(least=0)])
    for k in ('ra', 'rb', 'aa', 'ab'): cells_end(k, SCALE, [{k: 1}, {k: G}], [{k: 0}, {k: G + 1}, {k: -1}])
    for n in (0, 1001, 1002): case(f'{n} cells', cells([(1, 1)] * n), SIZE)
    for n in (1, 2, 999, 1000): answered(f'{n} cells', cells([(i % 7, i % 5) for i in range(n)]))
    for n in (1, 2, 3, 5):
        for i in range(n):
            for v, o in itertools.product((P, -P), (0, 7)):
                for x in ((v, o), (o, v), (v, v), (v, -v)): answered(f'{n} cells, {x} at {i}', cells([*[(1, 2)] * i, x, *[(3, 5)] * (n - 1 - i)], least=2))
                w = v + 1 if v > 0 else v - 1
                for x in ((w, o), (o, w), (w, w)): case(f'{n} cells, {x} at {i}', cells([*[(1, 2)] * i, x, *[(3, 5)] * (n - 1 - i)], least=2), VALUE)

def order():
    """Two reasons at once: each pair of refusals, each one with all behind it, and each pair of ways of a date."""
    global group; group = 'two reasons'
    def bad_series(f): return series([(-1 if TIME in f else 0, BAND + 1 if VALUE in f else 1, 1)], [(0, 1, 4 if QUALITY in f else 0)], S=1, B=400 if SIZE in f else 3, L=0 if DATES in f else 1, least=1 if LEAST in f else 2, a=0 if SCALE in f else 1)
    def bad_rings(f): return rings([P + 1 if VALUE in f else 1] * (3 if SIZE in f else 5), 0 if THRESHOLD in f else 1, 13 if DEGREE in f else 2, apart=0 if RINGS in f else 1, b=0 if SCALE in f else 1)
    def bad_cells(f): return cells([(P + 1 if VALUE in f else 1, 2)] * (1001 if SIZE in f else 2), 0 if AREA in f else 1, 1 if LEAST in f else 2, ab=0 if SCALE in f else 1)
    for name, make, l in (('series', bad_series, (DATES, SIZE, TIME, VALUE, QUALITY, LEAST, SCALE)), ('rings', bad_rings, (SIZE, VALUE, THRESHOLD, DEGREE, RINGS, SCALE)), ('cells', bad_cells, (SIZE, VALUE, AREA, LEAST, SCALE))):
        for i, w in enumerate(l):
            for v in l[i:]: case(f'{name} {w} and {v}', make((w, v)), w)
            case(f'{name} {w} and all behind it', make(l[i:]), w)
    group = 'no question'
    s, p, c = series(OWN, MODIS), rings([5, 4, 3, 2]), cells([(1, 2), (3, 4)])
    for q in (s, p, c):
        for i in range(len(q)): case(f'{len(q) - i} words short', q[:i], NOTHING)
        for v in (0, 1, M): case('a word more', [*q, v], NOTHING)
        for v in (0, 4, -1, M, 10 ** 30): case(f'kind {v}', [v, *q[1:]], NOTHING)
    for q, places in ((s, (*range(1, 16), 16, 19, 22, 25, 28)), (p, range(1, 9)), (c, range(1, 12))):
        for i in places: case(f'M in place {i}', [*q[:i], M, *q[i + 1:]], NOTHING)
    for q, i, n in ((s, 5, 2), (s, 8, 2), (s, 11, 2), (p, 3, 3)):
        for v in (-1, n, n + 1, 2 ** 64, 2 ** 64 + 1): case(f'{v} in place {i} is no choice', [*q[:i], v, *q[i + 1:]], NOTHING)
    for q, i in ((s, 14), (s, 15), (p, 8), (c, 7)):
        for v in (-1, q[i] - 1, q[i] + 1, 10 ** 30, 2 ** 64 + q[i]): case(f'{v} is not the length', [*q[:i], v, *q[i + 1:]], NOTHING)

def ends():
    """Questions with answers of model.py: all small ones of some kinds, and the largest numbers."""
    global group; group = 'small'
    def put(name, q): case(name, q, *model.values(q))
    for n in (4, 5, 6, 7):
        for l in itertools.product((0, 1), repeat=n):
            for s in (FIRST, THIRD, BEST): put(f'{l} {s}', rings(l, degree=n % 4 + sum(l) % 3, start=s, a=1000))
    r = random.Random(11)
    for n in range(4, 65):
        for g in range(13): put(f'{n} rings, degree {g}', rings([r.randint(-50, 50) - 5 * i for i in range(n)], r.randint(1, 60), g, r.randrange(3), a=1000, b=7)); 
    for n in (10, 13, 29, 64):
        for g in range(13): put(f'{n} rings on a polynomial of degree {g}', rings([-(i - 3) ** g for i in range(n)] if (n + 3) ** g < P else [-(i % 9) for i in range(n)], 5, g, r.randrange(3)))
    # Steps down in each piece, with ties of score between starts and between ends.
    for l in itertools.product((-10, 0, 10), repeat=5):
        x = [100]
        for v in (*l, 0):
            for _ in range(3): x.append(x[-1] - v)
        for s in (FIRST, THIRD, BEST): put(f'steps {l} {s}', rings(x, 10, 12 if s else 5, s))
        put(f'steps {l}, level by level', rings(x, 10 if l[0] else 20, 0 if not any(l) else 1, BEST))
    for l in itertools.product((-1, 0, 2), repeat=4): put(f'cells {l}', cells([(l[0], l[1]), (l[2], l[3]), (0, 1)], cell=3, least=2, ra=7, rb=2, aa=3, ab=2)); put(f'two cells {l}', cells([(l[0], l[1]), (l[2], l[3])], cell=3, least=2, ra=1, rb=2, aa=1, ab=2))
    for q, x in itertools.product((0, 1, 2, 3, M), (5, M)):
        for g in (0, 1, 2, 3, M):
            for w in (0, 1):
                for f in range(4): put(f'qualities {q} {g} {w} {f}', series(OWN, [at(0, 6000, 0), at(32, 3000, q), at(33, x, g), at(16, 1, q), at(17, M, g), at(18, M, 1)], worst=w, fit=f))
    group = 'large'
    near = lambda v: v - r.randint(0, 99) if v > 0 else v + r.randint(0, 99)
    for i in range(60):
        put('large rings', rings([near(r.choice((P, -P))) for _ in range(r.randint(4, 64))], near(P) if i % 2 else r.randint(1, 100), r.randint(0, 12), r.randrange(3), near(10 ** 6), near(10 ** 6), near(G), r.choice((1, near(G)))))
        put('large cells', cells([(near(r.choice((P, -P))), near(r.choice((P, -P)))) for _ in range(r.randint(2, 20))], near(10 ** 18) if i % 2 else 1, 2, near(G), 1, near(G), r.choice((1, near(G)))))
        put('large series', series([at(16 * d, near(BAND), near(BAND) if d % 2 else d, ms=r.randint(0, 99)) for d in range(8) if d != 3], [at(16 * d, near(r.choice((G, -G))), r.randint(0, 3)) for d in range(9)], B=130, a=near(G), least=r.randint(2, 7)))
    b = 84_005; put('the last day', series([at(b, 3, 1), at(b - 1, 1, 1)], [at(b, 5, 0), at(b - 1, 6, 0)], A=b - 2, B=b, S=1, L=366, before=366, after=366)); put('400 dates', series([at(210 * d, d % 7, d % 5 + 1) for d in range(0, 400, 3)], [at(210 * d, d * d % 1000, d % 4) for d in range(400)], A=0, B=b, S=210))

def chance(n, seed):
    """Questions made by chance, small enough that ties and reasons are common, some of the size of real ones, and some with one word changed. The answers are those of model.py."""
    global group; r = random.Random(seed); few = lambda *l: r.choice(l)
    def scale(): return few((1, 1), (1, 1), (2, 1), (1, 2), (10 ** 6, 1), (10_000, 1), (r.randint(1, G), r.randint(1, G)))
    for i in range(n):
        kind = few(1, 1, 2, 2, 3); group = 'by chance'; a, b = scale()
        if kind == 1:
            A = few(0, 0, r.randint(0, 5), r.randint(0, 84_005)); S = few(1, 2, 3, 16, 16, r.randint(1, 366)); B = A + S * few(0, 1, 2, 3, 5, 8, 22) + r.randrange(S); L = few(1, S, S, S + 1, r.randint(1, 40)); e, f = few((0, 0), (1, 1), (8, 8), (S, S), (0, S), (r.randint(0, 40), r.randint(0, 40)))
            def time(): d = r.randint(A - 1, B + 1) if r.random() < .3 else A + S * r.randint(0, (B - A) // S) + few(0, 0, L, e and -e, f); return max(0, d * DAY + few(0, 0, 0, -1, 1, r.randint(0, DAY - 1)))
            m = few(2, 6, 50, 10_000); p = few(1, 5, 1000, G); band = lambda: M if r.random() < .05 else few(r.randint(-1, m), r.randint(0, m)); k = few(0, 2, 5, 12, 30)
            q = series([(time(), band(), band()) for _ in range(r.randint(0, k))], [(time(), M if r.random() < .07 else r.randint(-p, p), few(0, 0, 0, 1, 1, 2, 3, M)) for _ in range(few(0, k, k + 3, 2 * k))], A, B, S, L, few(0, 1), e, f, few(0, 1), few(0, 1, 2, 3, 3, 3), few(2, 2, 2, 3, 6), few(0, 1), a, b)
        elif kind == 2:
            k = few(4, 5, 7, 8, 10, 13, 16, 29, 29, r.randint(4, 64)); m = few(1, 3, 30, 10_000); f = few(0, 0, 1, 3, m); l = [r.randint(-m, m) - f * j for j in range(k)]
            if r.random() < .3: j = r.randrange(k); l = [v - 3 * m * (x >= j) for x, v in enumerate(l)]
            if r.random() < .05: l[r.randrange(k)] = M
            q = rings(l, max(1, few(1, 2, m, 3 * m, few(1, 3) * f, 10 * f, r.randint(1, 5 * m))), few(0, 1, 1, 2, 3, 8, 8, r.randint(0, 12)), r.randrange(3), few(0, 100, r.randint(0, 10 ** 6)), few(1, 50, r.randint(1, 10 ** 6)), a, b)
        else: m = few(1, 2, 5, 50, G); d = few(1, 1, 3); c, e = scale(); q = cells([(d * r.randint(-few(0, m), m), r.randint(-m, m)) for _ in range(few(1, 2, 2, 3, 4, 5, 9, 25))], few(1, 3, 100, r.randint(1, 10 ** 18)), few(2, 2, 3, 5), a, b, c, e)
        if r.random() < .12: j = r.randrange(len(q)); q[j] = few(M, 0, 1, 2, -1, 4, 13, 367, G + 1, P + 1, -P - 1, BAND + 1, -BAND - 1, T + 1, (q[j] or 0) + 1, (q[j] or 0) - 1); group = 'one word changed'
        case(f'{seed}/{i}', q, *model.values(q))

def everything(n=10_000, seed=1):
    asked.clear(); words(); sentences(); limits(); order()
    if n: refusals(); ends(); chance(n, seed)
    return asked
def check(run, n=10_000, seed=1):
    every = everything(n, seed)
    with tempfile.TemporaryDirectory(prefix='fits-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, _, q, _ in every)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[3] != g]; count = {}
    wrong = [(g, name, q, w, m) for g, name, q, w in every if g not in ('by chance', 'one word changed', 'small', 'large') and (m := text(model.values([None if v == 'M' else int(v) for v in q.split()]))) != w]
    for x in every: count[x[0]] = count.get(x[0], 0) + 1
    for (g, name, q, w), v in bad[:10]: print(f'WRONG {g}, {name}: {q[:200]}\n  {v[:200]}\n  and not {w[:200]}')
    for g, name, q, w, m in wrong[:10]: print(f'WRONG IN model.py {g}, {name}: {q[:200]}\n  {m[:200]}\n  and not {w[:200]}')
    print('examples: ' + ', '.join(f'{v} {k}' for k, v in count.items()) + f'; {len(bad)} wrong, {len(wrong)} wrong in model.py'); return len(bad) + len(wrong)
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
