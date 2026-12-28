"""The examples of the rule, and others for both sides of each limit and for each reason: examples.py PROGRAM. They are run and not proved.
Each is a question and the answer that is expected, worked out by hand from the words of the rule. model.py has to agree with each."""
import itertools, pathlib, struct, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import model, model_maps
M = -10 ** 18; E = []; MAPS = []
say = lambda l: ' '.join(map(str, l))
put = lambda name, q, want: E.append((name, q if isinstance(q, str) else say(q), want if isinstance(want, str) else say(want)))
maps = lambda name, q, want: MAPS.append((name, q if isinstance(q, bytes) else b''.join(struct.pack('<q', v) for v in q), want))
def pairs(name, base, faults, line, add):
    """Each two faults with different reasons, when neither undoes the other: the smaller reason is given."""
    for (n, f, a), (m, g, b) in itertools.combinations(faults, 2):
        q = base(); f(q); g(q); p = base(); g(p); f(p)
        if a != b and p == q: add(f'{name}, {n} and {m}', line(q), min(a, b))
    for n, f, a in faults: q = base(); f(q); add(f'{name}, {n}', line(q), a)

# {1 Section 2}
low = -9_999_000_000
def rasters(mark, by, *m): return [mark, by, len(m), len(m[0]), len(m[0][0]), *[len(m[0]), len(m[0][0])] * len(m), *(v for x in m for b in x for v in b)]
one, two = ((low, 5, M, -1), (7, M, M, 8)), ((2, 3, M, 4), (6, 6, M, 6))
both = lambda *l: list(zip(l[0] + l[2], l[1] + l[3]))
maps('2, 1', rasters(0, 0, one, two), both([2, 5, M, -1], [2, 1, 0, 1], [7, 6, M, 8], [1, 2, 0, 1])); maps('2, 2', rasters(1, 0, one, two), both([2, 5, M, 4], [2, 1, 0, 2], [7, 6, M, 8], [1, 2, 0, 1]))
maps('2, 3', rasters(1, 1, one, two), both([M, 5, M, M], [0, 1, 0, 0], [7, M, M, 8], [1, 0, 0, 1])); maps('2, 4 mark and pixel', rasters(0, 1, one, two), both([M, 5, M, -1], [0, 1, 0, 1], [7, M, M, 8], [1, 0, 0, 1]))
for by in (0, 1): maps(f'2, 5 by {by}', rasters(1, by, one, ((2, 3, M, 4), (6, 6, M, 2 * 10 ** 12))), 23)
for v, m, z in ((low - 1, 0, 0), (low, 0, 0), (low + 1, 1, 0), (-1, 1, 0), (0, 1, 1), (1, 1, 1), (-10 ** 12, 0, 0), (10 ** 12, 1, 1), (M, 0, 0)):
    for by in (0, 1):
        for mark, there in ((0, m), (1, z)): maps(f'a value of {v}, {mark}, {by}', rasters(mark, by, ((v,),)), [(v, 1) if there else (M, 0)])
for v in (10 ** 12 + 1, -10 ** 12 - 1, M + 1, M - 1, 2 ** 63 - 1, -2 ** 63, 2 ** 62, -2 ** 62, 2 ** 32 * 10 ** 6): maps(f'no value: {v}', rasters(0, 0, ((5, 5), (5, 5)), ((v, 5), (5, 5))), 23); maps(f'no value at the end: {v}', rasters(0, 0, ((5, 5), (5, 5)), ((5, 5), (5, v))), 23)
maps('the third map', rasters(1, 0, ((M,),), ((-1,),), ((3,),), ((4,),)), [(3, 3)]); maps('the last band settles the map', rasters(1, 1, ((M,), (M,), (0,)), ((1,), (2,), (3,))), [(M, 0), (M, 0), (0, 1)]); maps('the pixel beside it does not', rasters(1, 1, ((M, 5), (M, 5)), ((1, 1), (M, 2))), [(1, 2), (5, 1), (M, 0), (5, 1)])
# Bands and pixels are not exchanged: 3 bands of 2 pixels and 2 bands of 3, with each value another.
for b, p in ((3, 2), (2, 3)):
    v = [[[100 * k + 10 * j + q for q in range(p)] for j in range(b)] for k in (1, 2)]; v[0][1][1] = M; want = [(x if x != M else 211, 1 if x != M else 2) for j in v[0] for x in j]; maps(f'{b} bands of {p}, band', rasters(1, 0, *v), want); maps(f'{b} bands of {p}, pixel', rasters(1, 1, *v), [(x, int(x != M)) for x, _ in ((x, 0) for j in v[0] for x in j)])
maps('100 maps of 100 bands', rasters(1, 0, *[[[M]] * 100] * 99, [[7]] * 100), [(7, 100)] * 100); maps('100 maps of 100 bands, pixel', rasters(1, 1, *[[[M]] * 100] * 99, [[M]] * 99 + [[7]]), [(M, 0)] * 99 + [(7, 100)])
def grid(): return {'low': 0, 'by': 0, 'k': 2, 'b': 2, 'p': 2, 'shape': [2, 2, 2, 2], 'v': [1] * 8}
flat = lambda g: [g['low'], g['by'], g['k'], g['b'], g['p'], *g['shape'], *g['v']]
def change(**new): return lambda g: g.update(new)
def at(i, v, key='v'):
    def f(g): g[key] = [v if j == i else w for j, w in enumerate(g[key])]
    return f
faults = [('low 2', change(low=2), 1), ('low -1', change(low=-1), 1), ('by 2', change(by=2), 1), ('by -1', change(by=-1), 1), *((f'{n} {v}', change(**{n: v}), 21) for n, l in (('k', (0, -1, 101, 2 ** 62)), ('b', (0, 101, -2)), ('p', (0, 10 ** 8 + 1, -2, 2 ** 62))) for v in l)]
inner = [*((f'shape {i} {v}', at(i, v, 'shape'), 22) for i in range(4) for v in (1, 3)), ('a value more', lambda g: g.update(v=g['v'] + [1]), 22), ('a value less', lambda g: g.update(v=g['v'][:-1]), 22), ('a value too large', at(0, 10 ** 12 + 1), 23), ('a value too small', at(6, -10 ** 12 - 1), 23)]
pairs('maps', grid, faults + inner, flat, maps)
whole = b''.join(struct.pack('<q', v) for v in flat(grid()))
for n, w in ((0, 1), (39, 1), (40, 22), (71, 22), (len(whole) - 1, 22)): maps(f'{n} bytes', whole[:n], w)
maps('a byte more', whole + b'\0', 22); maps('two maps of 1 and 3 bands', [0, 0, 2, 2, 1, 1, 1, 3, 1, 5, 5, 5, 5], 22); maps('bands and pixels exchanged in a map', [0, 0, 1, 2, 3, 3, 2] + [1] * 6, 22); maps('three maps are said, and two are there', [0, 0, 3, 1, 1, 1, 1, 1, 1, 5, 5], 22); maps('B and P are not taken from the first map', [0, 0, 2, 2, 1, 1, 2, 1, 2, 5, 5, 5, 5], 22)

# {1 Section 3}
KM = (10_980_030_316, 9_559_640_127, 7_319_421_837, 4_859_640_127, 2_839_391_521, 1_800_000_000, 2_019_969_684, 3_440_359_873, 5_680_578_163, 8_140_359_873, 10_160_608_479, 11_200_000_000)  # from July
T = 10 ** 10; X = M
def correct(gaps, y, x, *aet): return [3, gaps, y, x, *aet]
def alone(i, v): return [v if j == i else X for j in range(1, 13)]
def fixed(units, year, n, exact, over=M, under=1): return [0, *units, year, n, *exact, over, under]
days = lambda y, leap: (31, 31, 30, 31, 30, 31, 31, 29 if leap else 28, 31, 30, 31, 30)
whole_year = [10 ** 14 + 10 ** 4 * k for k in KM]; total = 366 * 10 ** 14 + 10 ** 4 * sum(d * k for d, k in zip(days(2019, True), KM))
rounded = (20980, 19560, 17319, 14860, 12839, 11800, 12020, 13440, 15681, 18140, 20161, 21200)
for g in (0, 1): put(f'3, 1 gaps {g}', correct(g, 2019, 10000, *[10000] * 12), fixed(rounded, 6_041_620, 12, whole_year, total))
put('3, 1 scale', correct(2, 2019, 10000, *[10000] * 12), fixed(rounded, 6_041_620, 12, whole_year, total * 366, 366))
dec = 118 * 10 ** 12
put('3, 2 skip', correct(0, 2019, 10000, *alone(6, 10000)), fixed(alone(6, 11800), 365_800, 1, alone(6, dec), 31 * dec)); put('3, 2 empty', correct(1, 2019, 10000, *alone(6, 10000)), fixed(alone(6, 11800), M, 1, alone(6, dec))); put('3, 2 scale', correct(2, 2019, 10000, *alone(6, 10000)), fixed(alone(6, 11800), 4_318_800, 1, alone(6, dec), 366 * 31 * dec, 31))
put('3, 3', correct(1, 2019, 25, *alone(6, 0)), fixed(alone(6, 5), M, 1, alone(6, 45 * 10 ** 9))); put('4.32 in December', correct(1, 2019, 24, *alone(6, 0)), fixed(alone(6, 4), M, 1, alone(6, 24 * 18 * 10 ** 8)))
put('3, 4 no intensity', correct(0, 2019, 0, *range(1, 13)), fixed(range(1, 13), sum(d * v for d, v in zip(days(2019, True), range(1, 13))), 12, [v * T for v in range(1, 13)], T * sum(d * v for d, v in zip(days(2019, True), range(1, 13)))))
for g in (0, 1, 2): put(f'3, 4 intensity missing, {g}', correct(g, 2019, M, *[5] * 12), fixed([M] * 12, M, 0, [M] * 12)); put(f'no month, {g}', correct(g, 2019, 5, *[M] * 12), fixed([M] * 12, M, 0, [M] * 12))
half = [1, X, 0, *[X] * 9]; put('3, 5 a fraction', correct(2, 2018, 0, *half), fixed(half, 185, 2, [T, X, 0, *[X] * 9], 31 * T * 365, 61)); put('the same with skip', correct(0, 2018, 0, *half), fixed(half, 31, 2, [T, X, 0, *[X] * 9], 31 * T))
put('eleven months, empty', correct(1, 2019, 0, *[1] * 11, X), fixed([1] * 11 + [X], M, 11, [T] * 11 + [X])); put('twelve months, empty', correct(1, 2018, 0, *[1] * 12), fixed([1] * 12, 365, 12, [T] * 12, 365 * T))
# Each month alone: its days, and its rate with the intensity 1.
for y, leap in ((2018, False), (2019, True), (1900, False), (1999, True), (1903, True), (2098, False), (2095, True)):
    for i, d in enumerate(days(y, leap), 1):
        put(f'month {i} of {y}', correct(0, y, 0, *alone(i, 1)), fixed(alone(i, 1), d, 1, alone(i, T), d * T)); put(f'month {i} of {y}, scale', correct(2, y, 0, *alone(i, 1)), fixed(alone(i, 1), 366 if leap else 365, 1, alone(i, T), d * T * (366 if leap else 365), d))
for i, (k, v) in enumerate(zip(KM, (1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1)), 1): put(f'the rate of month {i}', correct(1, 2019, 1, *alone(i, 0)), fixed(alone(i, v), M, 1, alone(i, k)))
def farm(): return {'gaps': 0, 'y': 2019, 'x': 0, 'aet': [5] * 12}
put('the ends of the ranges', correct(0, 2018, 30000, *[10 ** 6] * 12), fixed([10 ** 6 + n for n in (32940, 28679, 21958, 14579, 8518, 5400, 6060, 10321, 17042, 24421, 30482, 33600)], None, 12, [10 ** 16 + 30000 * k for k in KM], sum(d * (10 ** 16 + 30000 * k) for d, k in zip(days(2018, False), KM))))
w = E.pop(); put(w[0], w[1], w[2].replace('None', str((2 * sum(d * (10 ** 16 + 30000 * k) for d, k in zip(days(2018, False), KM)) + T) // (2 * T))))
pairs('section 3', farm, [('1899', change(y=1899), 31), ('2099', change(y=2099), 31), ('a missing year', change(y=M), 31), ('11 months', lambda f: f.update(aet=f['aet'][:-1]), 32), ('13 months', lambda f: f.update(aet=f['aet'] + [5]), 32), *((f'AET {v} at {i}', at(i, v, 'aet'), 33) for i in (0, 10) for v in (-1, 10 ** 6 + 1, M + 1, M - 1)), *((f'intensity {v}', change(x=v), 34) for v in (-1, 30001, M - 1))], lambda f: correct(f['gaps'], f['y'], f['x'], *f['aet']), lambda n, q, w: put(n, q, str(w)))
put('no month at all', correct(0, 2019, 5), '32'); put('gaps 3', correct(3, 2019, 5, *[5] * 12), '2'); put('gaps -1', correct(-1, 2019, 5, *[5] * 12), '2'); put('gaps 3 and a wrong year', correct(3, 1, 5, *[5] * 12), '2'); put('no intensity in the line', [3, 0, 2019], '2')

# {1 Section 4}
MONTH = (X, X, X)
def adequacy(months, water=1, decide=0, annual=0, aet=X, pet=X, over=X, under=1): return [4, water, decide, annual, aet, pet, over, under, *(v for i in range(1, 13) for v in months.get(i, MONTH))]
def indices(months, season=X, year=X, cut=0): return [0, *(v for i in range(1, 13) for v in months.get(i, (X, X))), season, year, cut]
for a, m, e, r in ((20000, 5000, 1, 1), (20001, 5000, 0, 1), (20002, 5001, 0, 0), (10000, 2500, 2, 2), (10001, 2500, 1, 2), (50000, 10000, 0, 0), (0, 0, 2, 2), (10002, 2501, 1, 1), (9999, 2500, 2, 2), (19999, 5000, 1, 1), (40000, 10000, 0, 0), (39999, 10000, 0, 0), (39998, 10000, 0, 0), (39997, 9999, 0, 0), (40001, 10000, 0, 0), (2, 1, 2, 2), (1, 0, 2, 2)):
    for d, c in ((0, e), (1, r)):
        for w in (0, 1, 2): put(f'4, 1 to 7: AET {a}, decide {d}, water {w}', adequacy({6: (a, 40000, a * T)}, w, d), indices({6: (m, c)}, cut=int(a > 40000)))
put('just above a quarter', adequacy({1: (X, 40000, 10000 * T + 1)}), indices({1: (2500, 1)}, 2500)); put('just above a half', adequacy({1: (X, 40000, 20000 * T + 1)}), indices({1: (5000, 0)}, 5000)); put('just above 1', adequacy({12: (X, 40000, 40000 * T + 1)}), indices({12: (10000, 0)}, cut=1))
for p in (0, X): put(f'4, 8: PET {p}', adequacy({1: (20000, p, 20000 * T)}), indices({}))
w9 = 20000 * T + 10000 * KM[0]; put('4, 9', adequacy({1: (20000, 40000, w9)}), indices({1: (7745, 0)}, 7745)); put('4, 9 raw', adequacy({1: (20000, 40000, w9)}, 0), indices({1: (5000, 1)}, 5000)); put('4, 9 mixed', adequacy({1: (20000, 40000, w9)}, 2), indices({1: (7745, 0)}, 7745))
put('4, 10 mixed', adequacy({1: (20000, 40000, X)}, 2), indices({1: (5000, 1)}, 5000)); put('4, 10 only', adequacy({1: (20000, 40000, X)}, 1), indices({})); put('4, 10 raw', adequacy({1: (20000, 40000, X)}, 0), indices({1: (5000, 1)}, 5000))
put('4, 11', adequacy({1: (20000, 40000, X), 2: (20002, 40000, X)}, 0), indices({1: (5000, 1), 2: (5001, 0)}, 5001))
put('a season of three', adequacy({i: (a, 10000, X) for i, a in ((2, 1), (3, 1), (4, 2), (5, 9000), (12, 9000))}, 0), indices({2: (1, 2), 3: (1, 2), 4: (2, 2), 5: (9000, 0), 12: (9000, 0)}, 1)); put('5 / 3 in a season', adequacy({i: (a, 10000, X) for i, a in ((1, 1), (3, 2), (4, 2))}, 0), indices({1: (1, 2), 3: (2, 2), 4: (2, 2)}, 2)); put('no month of the season', adequacy({5: (5000, 10000, X)}, 0), indices({5: (5000, 1)}))
def year(annual, aet, pet, over, under=1): return adequacy({}, 1, 0, annual, aet, pet, over, under)
put('4, 12 band', year(0, 6 * 10 ** 6, 8 * 10 ** 6, 9 * 10 ** 16), indices({}, year=7500)); put('4, 12 corrected', year(1, 6 * 10 ** 6, 8 * 10 ** 6, 9 * 10 ** 16), indices({}, year=10000))
put('4, 13 band', year(0, 4 * 10 ** 6, 8 * 10 ** 6, 6 * 10 ** 16), indices({}, year=5000)); put('4, 13 corrected, the factor', year(1, 4 * 10 ** 6, 8 * 10 ** 6, 6 * 10 ** 16), indices({}, year=7500))
put('4, 14 the fraction', year(1, X, 371, 11315 * T, 61), indices({}, year=5000)); put('4, 14 the year rounded first', year(1, X, 371, 185 * T), indices({}, year=4987)); put('4, 14 as section 3 gives it', year(1, X, 371, 31 * T * 365, 61), indices({}, year=5000)); put('a fraction not in lowest terms', year(1, X, 371, 11315 * T * 6, 366), indices({}, year=5000))
put('a corrected year below 1 unit', year(1, X, 1, T // 4), indices({}, year=2500)); put('a third of 10^-14 mm', year(1, X, 1, 1, 3), indices({}, year=0)); put('two thirds of a unit', year(1, X, 1, 2 * T, 3), indices({}, year=6667)); put('half of 10^-4 up', year(1, X, 10 ** 4, T // 2), indices({}, year=1)); put('and just below', year(1, X, 10 ** 4, T // 2 - 1), indices({}, year=0)); put('below by a third', year(1, X, 10 ** 4, 3 * (T // 2) - 1, 3), indices({}, year=0))
for a, p, w in ((X, 5, X), (5, X, X), (5, 0, X), (0, 5, 0), (5, 5, 10000), (6, 5, 10000), (1, 20000, 1), (1, 20001, 0), (10 ** 9, 10 ** 9, 10000)): put(f'year {a} over {p}', year(0, a, p, X), indices({}, year=w)); put(f'corrected year {a} over {p}', year(1, X, p, X if a == X else a * T), indices({}, year=w))
put('4, 15', adequacy({1: (50000, 40000, 50000 * T), 2: (40000, 40000, 40000 * T), 3: (30000, 40000, 30000 * T)}, 1), indices({1: (10000, 0), 2: (10000, 0), 3: (7500, 0)}, 9167, cut=1))
w15 = 30000 * T + 10000 * KM[0]; put('4, 15 mixed', adequacy({1: (30000, 40000, w15)}, 2), indices({1: (10000, 0)}, 10000, cut=1)); put('4, 15 raw', adequacy({1: (30000, 40000, w15)}, 0), indices({1: (7500, 0)}, 7500))
for w, r in ((1, (5000, 1)), (2, (5000, 1)), (0, (X, X))): put(f'4, 16 water {w}', adequacy({1: (X, 40000, 20000 * T)}, w), indices({1: r}, r[0]))
put('4, 17 band', year(0, 5, 5, -1), '44'); put('4, 17 corrected', year(1, -1, 5, 5), '44'); put('4, 17 raw', adequacy({1: (5, 5, -1)}, 0), '43'); put('no effect: AET with only', adequacy({1: (-1, 5, 5)}, 1), '42'); put('no effect: the year above 2 10^19', year(0, 5, 5, 2 * 10 ** 19 + 1), '44')
put('W and the year fit nothing', year(1, X, 10 ** 6, 5 * 10 ** 15), indices({}, year=5000)); put('all twelve cut', adequacy({i: (2, 1, X) for i in range(1, 13)}, 0), indices({i: (10000, 0) for i in range(1, 13)}, 10000, cut=12)); put('the year is cut and not counted', year(0, 9, 5, X), indices({}, year=10000))
for o, u, w in ((2 * 10 ** 19, 1, 10000), (2 * 10 ** 19 + 1, 1, 44), (6 * 10 ** 19, 3, 10000), (6 * 10 ** 19 + 1, 3, 44), (-1, 3, 44), (0, 3, 0), (M, 1, X), (M * 3, 3, X), (M, 3, 44), (M * 3 + 1, 3, 44), (M - 1, 1, 44), (M + 1, 1, 44)): put(f'corrected year {o} / {u}', year(1, X, 10 ** 9, o, u), indices({}, year=w) if w != 44 else '44')
def full(): return {'aet': X, 'pet': X, 'over': X, 'under': 1, 'm': [5, 5, 5] * 12}
put('the ends of the ranges, 4', [4, 1, 0, 0, 10 ** 9, 10 ** 9, X, 1] + [10 ** 6, 10 ** 6, 5 * 10 ** 16] * 12, indices({i: (10000, 0) for i in range(1, 13)}, 10000, 10000, 12))
bad4 = [('35 numbers', lambda f: f.update(m=f['m'][:-1]), 41), ('39 numbers', lambda f: f.update(m=f['m'] + [5] * 3), 41), *((f'{n} {v} in month {i + 1}', at(3 * i + j, v, 'm'), c) for j, n, high, c in ((0, 'AET', 10 ** 6, 42), (1, 'PET', 10 ** 6, 42), (2, 'W', 5 * 10 ** 16, 43)) for i in (0, 10) for v in (-1, high + 1, M - 1)),
    *((f'{n} {v}', change(**{n: v}), 44) for n in ('aet', 'pet') for v in (-1, 10 ** 9 + 1, M + 1)), ('the corrected year -1', change(over=-1), 44)]
pairs('section 4', full, bad4, lambda f: [4, 1, 0, 0, f['aet'], f['pet'], f['over'], f['under'], *f['m']], lambda n, q, w: put(n, q, str(w)))
for i, v in ((1, 3), (1, -1), (2, 2), (2, -1), (3, 2), (3, -1), (7, 0), (7, -1)): q = adequacy({}); q[i] = v; put(f'number {i} is {v}', q, '2')
put('no months', adequacy({})[:8], '41'); put('no denominator', adequacy({})[:7], '2')

# {1 Sections 5 and 6}
def one_year(*l): return [v for x in l for v in x]
a, b, c, d, e = one_year((3000, 1), (4000, 1), (8000, 0), (9000, 0)), one_year((2000, 2), (7000, 0), (7000, 0), (7000, 0)), one_year(*[(7000, 0)] * 4), [X] * 8, one_year((2000, 2), (3000, 1), (X, X), (X, X))
def often(need, dry, *y): return [5, need, dry, len(y), *(v for x in y for v in x)]
def types(need, kind, *y): return [6, need, kind, len(y), *(v for x in y for v in x)]
five = (a, b, c, d, e); none = lambda n: [1, n, 0, X, X]; nothing = [0, 0, 0, X, X]
put('5, 1', often(1, 1, *five), [0, 2, 4, 3, 133, 4750]); put('5, 2', often(3, 1, *five), [0, 2, 3, 2, 150, 5875]); put('5, 3', often(1, 2, *five), [0, 2, 4, 2, 200, 4250]); put('5, 4', often(1, 1, *[a] * 8, c), [0, 2, 9, 8, 113, 6000])
put('5, 5 only c', often(1, 1, c), [0, *none(1)]); put('5, 5 only d', often(1, 1, d), [0, *nothing]); put('5, 5 no year', often(1, 1), [0, *nothing]); put('5, 6', often(3, 1, [10001, 0] + [X] * 6), '55'); put('5, 6 the largest index', often(3, 1, [10000, 0] + [X] * 6), [0, *nothing])
for i, q in enumerate(itertools.permutations(five)): put(f'order {i}', often(1, 1, *q), [0, 2, 4, 3, 133, 4750]); put(f'order {i}, types', types(1, 0, *q), [0, 2, 4, 1, 400, 6000, 2, 4, 1, 400, 2500])
def dry(n, k, m=5000): return one_year(*[(m, 1)] * k, *[(m, 0)] * (n - k), *[(X, X)] * (4 - n))
for need in range(1, 5):
    for n in range(5):
        for k in range(n + 1):
            for t in range(1, 5): put(f'need {need}, dry {t}: {k} of {n}', often(need, t, dry(n, k)), [0, *(nothing if n < need else none(1) if k < t else [2, 1, 1, 100, 5000])])
# Both classes are dry, and each of the four months counts alike.
for i in range(4):
    for k in (1, 2):
        y = [X] * 8; y[2 * i:2 * i + 2] = 1234, k; put(f'only month {i}, class {k}', often(1, 1, y), [0, 2, 1, 1, 100, 1234]); put(f'only month {i}, class {k}, types', types(1, 1, y), [0, *([2, 1, 1, 100, 1234, *none(1)] if k == 1 else [*none(1), 2, 1, 1, 100, 1234])])
put('a mean of 1 / 2', often(1, 1, one_year((0, 1), (1, 1), (X, X), (X, X))), [0, 2, 1, 1, 100, 1]); put('a mean of 1 / 3', often(1, 1, one_year((0, 1), (1, 1), (0, 1), (X, X))), [0, 2, 1, 1, 100, 0]); put('a mean of 2 / 3', often(1, 1, one_year((1, 1), (1, 1), (0, 1), (X, X))), [0, 2, 1, 1, 100, 1]); put('a mean of 1 / 4', often(1, 1, one_year((0, 1), (1, 1), (0, 1), (0, 1))), [0, 2, 1, 1, 100, 0]); put('a mean of 2 / 4', often(1, 1, one_year((0, 1), (1, 1), (0, 1), (1, 1))), [0, 2, 1, 1, 100, 1])
# 1/4 and 1/3 are 7/24 in the mean, which is 0; 3/4 and 1/4 are 1/2, which is 1. The mean of all months would be the same for the second alone.
q14, q13, q34 = one_year((0, 1), (1, 1), (0, 1), (0, 1)), one_year((0, 1), (1, 1), (0, 1), (X, X)), one_year((1, 1), (1, 1), (0, 1), (1, 1)); put('1 / 4 and 1 / 3', often(1, 1, q14, q13), [0, 2, 2, 2, 100, 0]); put('3 / 4 and 1 / 4', often(1, 1, q34, q14), [0, 2, 2, 2, 100, 1]); put('a mean of means', often(1, 1, one_year((6000, 1), *[(X, X)] * 3), one_year(*[(1000, 1)] * 4)), [0, 2, 2, 2, 100, 3500])
for n, k, p in ((3, 2, 150), (7, 6, 117), (7, 3, 233), (9, 8, 113), (9, 7, 129), (9, 6, 150), (9, 1, 900), (8, 3, 267), (1000, 7, 14286), (1000, 1000, 100)): put(f'{n} years, {k} droughts', often(4, 1, *[a] * k, *[c] * (n - k)), [0, 2, n, k, p, 6000])
put('6, 1', types(1, 0, *five), [0, 2, 4, 1, 400, 6000, 2, 4, 1, 400, 2500]); put('6, 2', types(1, 1, *five), [0, 2, 4, 1, 400, 6000, 2, 4, 2, 200, 4125]); put('6, 3', types(3, 0, *five), [0, 2, 3, 1, 300, 6000, *none(3)]); put('6, 4', types(1, 0, one_year((2000, 2), (4000, 1), (8000, 0), (X, X))), [0, *none(1), 2, 1, 1, 100, 4667]); put('6, no year', types(1, 0), [0, *nothing, *nothing]); put('6, only d', types(1, 1, d), [0, *nothing, *nothing])
# All ways to share four months among the classes. The type is the one with the most, and of equals the more severe.
MODE = {(4, 0, 0): 0, (3, 1, 0): 0, (3, 0, 1): 0, (2, 2, 0): 1, (2, 1, 1): 0, (2, 0, 2): 2, (1, 3, 0): 1, (1, 2, 1): 1, (1, 1, 2): 2, (1, 0, 3): 2, (0, 4, 0): 1, (0, 3, 1): 1, (0, 2, 2): 2, (0, 1, 3): 2, (0, 0, 4): 2, (3, 0, 0): 0, (2, 1, 0): 0, (2, 0, 1): 0, (1, 2, 0): 1, (1, 1, 1): 2, (1, 0, 2): 2, (0, 3, 0): 1, (0, 2, 1): 1, (0, 1, 2): 2, (0, 0, 3): 2, (2, 0, 0): 0, (1, 1, 0): 1, (1, 0, 1): 2, (0, 2, 0): 1, (0, 1, 1): 2, (0, 0, 2): 2, (1, 0, 0): 0, (0, 1, 0): 1, (0, 0, 1): 2}
for n, t in MODE.items():
    y = [k for k in range(3) for _ in range(n[k])]; worst = 2 if n[2] else 1 if n[1] else 0; yes = [2, 1, 1, 100, 5000]
    for z in {tuple(y), tuple(reversed(y))}:
        for kind, k in ((0, t), (1, worst)): put(f'classes {z}, kind {kind}', types(1, kind, one_year(*[(5000, x) for x in z], *[(X, X)] * (4 - len(z)))), [0, *(yes if k == 1 else none(1)), *(yes if k == 2 else none(1))])
def record(): return {'need': 1, 'dry': 1, 'n': 2, 'v': [5, 1] * 8}
def many(f): f.update(n=1001)
def reasons(first, dry):
    codes = iter(range(first, 70)); need = next(codes); dry = next(codes) if dry else None; most, months, value, pair = (next(codes) for _ in range(4))
    yield from ((f'need {v}', change(need=v), need) for v in (0, 5, -1, X))
    if dry: yield from ((f'dry {v}', change(dry=v), dry) for v in (0, 5, -1, X))
    yield from ((f'{v} years', change(n=v), most) for v in (1001, 10 ** 20)); yield from ((f'{v} years are said', change(n=v), months) for v in (0, 1, 3, -1, X))
    yield from ((f'{t} numbers', lambda f, t=t: f.update(v=(f['v'] * 2)[:t]), months) for t in (15, 17, 14, 18))
    yield from ((f'index {v} at {i}', at(i, v), value) for i in (0, 14) for v in (-1, 10001, X - 1)); yield from ((f'class {v} at {i}', at(i, v), value) for i in (1, 13) for v in (-1, 3, X + 1))
    yield from ((f'missing at {i}', at(i, X), pair) for i in (2, 3, 10, 11))
pairs('section 5', record, list(reasons(51, True)), lambda f: [5, f['need'], f['dry'], f['n'], *f['v']], lambda n, q, w: put(n, q, str(w))); pairs('section 6', record, list(reasons(61, False)), lambda f: [6, f['need'], 1, f['n'], *f['v']], lambda n, q, w: put(n, q, str(w)))
put('1001 years, and as many numbers', often(1, 1, *[a] * 1001), '53'); put('kind 2', types(1, 2, a), '2'); put('kind -1', types(1, -1, a), '2'); put('need 4 and dry 4', often(4, 4, c), [0, *none(1)])

# {1 Each place of each loop, and the last limits}
# Maps. 10^8 pixels are a size that is taken, so the length is what is wrong.
for k, b, p, w in ((1, 1, 10 ** 8, 22), (1, 1, 10 ** 8 + 1, 21), (100, 1, 1, 22), (101, 1, 1, 21), (1, 100, 1, 22), (1, 101, 1, 21), (100, 100, 10 ** 8, 22)): maps(f'{k} maps, {b} bands, {p} pixels, and one value', [0, 0, k, b, p] + [b, p] * k + [5], w)
for i in range(200): maps(f'the shape of map {i // 2 + 1} of 100, {i % 2}', [0, 0, 100, 1, 1] + [2 if j == i else 1 for j in range(200)] + [5] * 100, 22)
for i in range(27): maps(f'value {i} of 27', [0, 0, 3, 3, 3] + [3, 3] * 3 + [10 ** 12 + 1 if j == i else 5 for j in range(27)], 23)
# Pixel p has its first good value in map p + 1 of 100, and none in the last pixel. Every map behind it has another value.
stairs = [[[1000 * k + p if p < k and p < 100 else M for p in range(101)]] for k in range(1, 101)]
for by in (0, 1): maps(f'each of 100 maps is the first once, {by}', rasters(1, by, *stairs), [(1000 * (p + 1) + p, p + 1) for p in range(100)] + [(M, 0)])
# Pixel p of the first map has a value in band p + 1 of 100 alone. The second map has one everywhere.
one_band = [[p if p == j else M for p in range(101)] for j in range(100)]; seven = [[7] * 101] * 100
maps('each of 100 bands settles the map once', rasters(1, 1, one_band, seven), [(p, 1) if p == j else (7, 2) if p == 100 else (M, 0) for j in range(100) for p in range(101)])
maps('each of 100 bands alone', rasters(1, 0, one_band, seven), [(p, 1) if p == j else (7, 2) for j in range(100) for p in range(101)])

# Section 3. The leap years from 1904 to 2096, 2000 with them. The year y has the February of y + 1.
for y in range(1900, 2099):
    leap = y + 1 in range(1904, 2097, 4); put(f'February of crop year {y}', correct(0, y, 0, *alone(8, 1)), fixed(alone(8, 1), 28 + leap, 1, alone(8, T), T * (28 + leap))); put(f'the days of crop year {y}', correct(2, y, 0, *alone(1, 1)), fixed(alone(1, 1), 365 + leap, 1, alone(1, T), T * 31 * (365 + leap), 31))
# December without AET has 0.18 x. With x 25 that is 4.5 units a day: in 31 days 139.5, and over 365 days 1,642.5. A half goes up. With x 24 it is 4.32 a day, and 133.92.
half45 = alone(6, 45 * 10 ** 9)
put('139.5 in the year', correct(0, 2018, 25, *alone(6, 0)), fixed(alone(6, 5), 140, 1, half45, 31 * 45 * 10 ** 9)); put('1,642.5 in the year', correct(2, 2018, 25, *alone(6, 0)), fixed(alone(6, 5), 1643, 1, half45, 31 * 45 * 10 ** 9 * 365, 31)); put('133.92 in the year', correct(0, 2018, 24, *alone(6, 0)), fixed(alone(6, 4), 134, 1, alone(6, 432 * 10 ** 8), 31 * 432 * 10 ** 8)); put('27.9 and 5.58 in the year', correct(0, 2018, 1, *alone(6, 0)), fixed(alone(6, 0), 6, 1, alone(6, 18 * 10 ** 8), 31 * 18 * 10 ** 8))
# AET 1 in September and 0 in November, of 30 days each: half a unit a day. Over 365 days that is 182.5, up to 183, and over 366 days 183.
put('182.5 with scale', correct(2, 2018, 0, X, X, 1, X, 0, *[X] * 7), fixed([X, X, 1, X, 0] + [X] * 7, 183, 2, [X, X, T, X, 0] + [X] * 7, 30 * T * 365, 60)); put('183 with scale', correct(2, 2019, 0, X, X, 1, X, 0, *[X] * 7), fixed([X, X, 1, X, 0] + [X] * 7, 183, 2, [X, X, T, X, 0] + [X] * 7, 30 * T * 366, 60))
for g in (0, 1, 2):
    put(f'water 0 is no missing year, {g}', correct(g, 2018, 0, *[0] * 12), fixed([0] * 12, 0, 12, [0] * 12, 0, 365 if g == 2 else 1))
    put(f'one month with 0, {g}', correct(g, 2018, 0, *alone(1, 0)), fixed(alone(1, 0), X if g == 1 else 0, 1, alone(1, 0), *((M, 1) if g == 1 else (0, 31 if g == 2 else 1))))
    for i in range(1, 13):
        d = days(2018, False); without = [X if j == i else 1 for j in range(1, 13)]; first = [1 if j <= i else X for j in range(1, 13)]
        for name, l in ((f'all but month {i}', without), (f'the first {i} months', first)):
            n = l.count(1); t = sum(v for v, a in zip(d, l) if a == 1); there = n == 12 or g != 1; put(f'{name}, {g}', correct(g, 2018, 0, *l), fixed(l, (365 if g == 2 else t) if there else M, n, [T if a == 1 else X for a in l], *((T * t * 365, t) if g == 2 else (T * t, 1) if there else (M, 1))))
for i in range(12): put(f'AET above in month {i + 1}', correct(0, 2018, 0, *[10 ** 6 + 1 if j == i else 5 for j in range(12)]), '33'); put(f'AET at its limit in month {i + 1}', correct(0, 2018, 0, *alone(i + 1, 10 ** 6)), fixed(alone(i + 1, 10 ** 6), 10 ** 6 * d[i], 1, alone(i + 1, 10 ** 16), 10 ** 16 * d[i]))

# Section 4, each month alone, for each choice of the water: a quarter, a half and 1, and just above each.
for i in range(1, 13):
    for a, m, e, rounded_, cut in ((10000, 2500, 2, 2, 0), (10001, 2500, 1, 2, 0), (20000, 5000, 1, 1, 0), (20001, 5000, 0, 1, 0), (40000, 10000, 0, 0, 0), (40001, 10000, 0, 0, 1)):
        for w in (0, 1, 2): put(f'month {i}, AET {a}, water {w}', adequacy({i: (a, 40000, a * T)}, w, i % 2), indices({i: (m, rounded_ if i % 2 else e)}, m if i < 5 else X, cut=cut))
    put(f'mixed with AET alone in month {i}', adequacy({i: (20000, 40000, X)}, 2), indices({i: (5000, 1)}, 5000 if i < 5 else X)); put(f'mixed with W alone in month {i}', adequacy({i: (X, 40000, 20000 * T)}, 2), indices({i: (5000, 1)}, 5000 if i < 5 else X)); put(f'PET 0 in month {i}', adequacy({i: (5, 0, 5)}, 0), indices({}))
    put(f'the first {i} months are cut', adequacy({j: (2, 1, X) for j in range(1, i + 1)}, 0), indices({j: (10000, 0) for j in range(1, i + 1)}, 10000, cut=i))
    for j, n, high, why in ((0, 'AET', 10 ** 6, 42), (1, 'PET', 10 ** 6, 42), (2, 'W', 5 * 10 ** 16, 43)):
        for v in (-1, high + 1): q = [5, 5, 5]; q[j] = v; put(f'{n} {v} in month {i}', adequacy({i: tuple(q)}), str(why))
# Each choice of the months that are there, with MAI 1, 2, 4 and 8: the sum over how many.
for there in itertools.product((0, 1), repeat=4):
    l = {i: 2 ** (i - 1) for i in range(1, 5) if there[i - 1]}; put(f'a season of {sorted(l)}', adequacy({i: (v, 10000, X) for i, v in l.items()}, 0), indices({i: (v, 2) for i, v in l.items()}, {0: X, 1: 1, 2: 2, 3: 2, 4: 4, 5: 3, 6: 3, 7: 2, 8: 8, 9: 5, 10: 5, 11: 4, 12: 6, 13: 4, 14: 5, 15: 4}[sum(l.values())]))
put('a half of four months', adequacy({i: (v, 10000, X) for i, v in ((1, 1), (2, 1), (3, 0), (4, 0))}, 0), indices({1: (1, 2), 2: (1, 2), 3: (0, 2), 4: (0, 2)}, 1))
put('a year of 0', year(1, X, 5, 0), indices({}, year=0)); put('a year just above 1', year(1, X, 5, 5 * T + 1), indices({}, year=10000)); put('a year just below 1', year(1, X, 5, 5 * T - 1), indices({}, year=10000)); put('PET of the year 0, corrected', year(1, 5, 0, 5), indices({}))

# Sections 5 and 6, with 1,000 years, and each place of a year.
a, b, c, d, e = five
put('1,000 years, type', types(1, 0, *[a] * 1000), [0, 2, 1000, 1000, 100, 6000, *none(1000)]); put('1,000 years, worst', types(4, 1, *[b] * 1000), [0, *none(1000), 2, 1000, 1000, 100, 5750]); put('1,001 years, type', types(1, 0, *[a] * 1001), '62')
for name, l in (('first', [a] + [c] * 999), ('last', [c] * 999 + [a])): put(f'the {name} of 1,000 years', often(1, 1, *l), [0, 2, 1000, 1, 100000, 6000]); put(f'the {name} of 1,000 years, type', types(1, 0, *l), [0, 2, 1000, 1, 100000, 6000, *none(1000)])
for sec in (5, 6):
    for y in range(3):
        for i in range(8):
            for v in ((-1, 10001) if i % 2 == 0 else (-1, 3)): l = [5, 1] * 12; l[8 * y + i] = v; put(f'section {sec}, year {y + 1}, place {i + 1} is {v}', [sec, 1, 1, 3, *l], str(sec * 10 + 5 - (sec == 6)))
            l = [5, 1] * 12; l[8 * y + i] = X; put(f'section {sec}, year {y + 1}, place {i + 1} alone is missing', [sec, 1, 1, 3, *l], str(sec * 10 + 6 - (sec == 6)))
for y in ([M] * 7 + [0], [M] * 7 + [2], [M] * 6 + [5, M]): put(f'the last month is half there {y[6:]}', often(1, 1, a, y), '56')
for v in (0, 10000): put(f'MAI {v}', often(1, 1, one_year(*[(v, 1)] * 4)), [0, 2, 1, 1, 100, v])
# Each class with each number of months, each need, and each figure at a half: 9 years with 8 have 112.5, and MAI 0 and 1 have 0.5.
nothing_twice = [0, *nothing, *nothing]
for k in (1, 2):
    side = lambda l, n: [0, *l, *none(n)] if k == 1 else [0, *none(n), *l]
    for kind in (0, 1):
        for n in range(1, 5):
            for need in range(1, 5): put(f'class {k}, kind {kind}, {n} months, need {need}', types(need, kind, one_year(*[(6000, k)] * n, *[(X, X)] * (4 - n))), side([2, 1, 1, 100, 6000], 1) if need <= n else nothing_twice)
        put(f'class {k}, kind {kind}, 8 of 9', types(1, kind, *[one_year(*[(5, k)] * 4)] * 8, c), side([2, 9, 8, 113, 5], 9)); put(f'class {k}, kind {kind}, a mean of 1 / 2', types(1, kind, one_year((0, k), (1, k), (X, X), (X, X))), side([2, 1, 1, 100, 1], 1))
        put(f'class {k}, kind {kind}, a mean of means', types(1, kind, one_year((6000, k), *[(X, X)] * 3), one_year(*[(1000, k)] * 4)), side([2, 2, 2, 100, 3500], 2))

# {1 One value never stands in for another}
six, eight, nine_ = 6 * 10 ** 6, 8 * 10 ** 6, 9 * 10 ** 16
for name, l, band, corrected in (('both years there', (six, eight, nine_), 7500, 10000), ('the corrected year missing', (six, eight, X), 7500, X), ('AET of the year missing', (X, eight, nine_), X, 10000), ('PET of the year missing', (six, X, nine_), X, X), ('PET of the year 0', (six, 0, nine_), X, X), ('AET of the year 0', (0, eight, nine_), 0, 10000), ('the corrected year 0', (six, eight, 0), 7500, 0), ('both years missing', (X, eight, X), X, X)):
    put(f'4, 12 {name}, band', year(0, *l), indices({}, year=band)); put(f'4, 12 {name}, corrected', year(1, *l), indices({}, year=corrected))
# AET 10,000 and W 30,000 units with PET 40,000: 2,500 and 7,500. 0 is a value and not missing.
low, high, zero = (2500, 2), (7500, 0), (0, 2); no = (X, X)
for name, m, want in (('AET and W', (10000, 40000, 30000 * T), (low, high, high)), ('AET alone', (10000, 40000, X), (low, no, low)), ('W alone', (X, 40000, 30000 * T), (no, high, high)), ('AET and W 0', (10000, 40000, 0), (low, zero, zero)), ('AET 0 and W', (0, 40000, 30000 * T), (zero, high, high)), ('AET 0 alone', (0, 40000, X), (zero, no, zero)), ('neither', (X, 40000, X), (no, no, no)), ('no PET', (10000, X, 30000 * T), (no, no, no))):
    for w in (0, 1, 2):
        for i in (1, 12): r = want[w]; put(f'{name} in month {i}, water {w}', adequacy({i: m}, w), indices({i: r}, r[0] if i == 1 else X))
# The year is not made of its months, nor a month or the season of the year or of another month.
put('months and no year', adequacy({i: (10000, 40000, 30000 * T) for i in range(1, 13)}, 0), indices({i: low for i in range(1, 13)}, 2500)); put('a year and no months', year(1, six, eight, nine_), indices({}, year=10000)); put('no August', adequacy({1: (10000, 40000, X), 3: (30000, 40000, X)}, 0), indices({1: low, 3: high}, 5000)); put('no PET in August, and one of the year', adequacy({1: (10000, 40000, X), 2: (30000, X, X)}, 0, pet=eight), indices({1: low}, 2500))
# Without an intensity nothing is corrected, also with AET there. An intensity of 0 is one.
put('no intensity and AET in July', correct(0, 2018, X, *alone(1, 5)), fixed([X] * 12, X, 0, [X] * 12)); put('intensity 0 and AET in July', correct(0, 2018, 0, *alone(1, 5)), fixed(alone(1, 5), 155, 1, alone(1, 5 * T), 155 * T)); put('AET missing is not 0', correct(0, 2018, 10000, *alone(1, 0)), fixed(alone(1, 10980), 340381, 1, alone(1, 10 ** 4 * KM[0]), 31 * 10 ** 4 * KM[0]))
# MAI without its class and a class without its MAI, in each month, with both sections, and with the three others there.
for i in range(4):
    for j in (0, 1):
        y = [3000, 1] * 4; y[2 * i + j] = X; put(f'half of month {i} of four, {j}', often(1, 1, y), '56'); put(f'half of month {i} of four, {j}, types', types(1, 0, y), '65')
# A value that is not there is not taken from another band, pixel or map, and one of 0 or -1 is not missing.
for low_, by, want in ((0, 0, [(0, 1), (-1, 1), (4, 2), (M, 0)]), (1, 0, [(0, 1), (3, 2), (4, 2), (M, 0)]), (0, 1, [(0, 1), (-1, 1), (M, 0), (M, 0)]), (1, 1, [(0, 1), (3, 2), (M, 0), (M, 0)])): maps(f'0 and -1 beside other values, {low_}, {by}', rasters(low_, by, ((0, -1), (M, M)), ((5, 3), (4, M))), want)

# {1 Lines}
for l, w in (('', '2'), (' ', '2'), ('3', '2'), ('5 1 1', '2'), ('6 1 1', '2'), ('5 1 1 0', '0 0 0 0 -1000000000000000000 -1000000000000000000'), ('7 1 1 0', '2'), ('2 1 1 0', '2'), ('0', '2'), ('-3 1 1 0', '2'), ('5 1 1 0 x', '1'), ('5 1 1.0 0', '1'), ('5 +1 1 0', '1'), ('5 1 1 -', '1'), ('5 1 1 --1', '1'), ('5 1 1 -0', '0 0 0 0 -1000000000000000000 -1000000000000000000'), ('05 01 001 00', '0 0 0 0 -1000000000000000000 -1000000000000000000'), ('  5\t1  1 0 \r', '0 0 0 0 -1000000000000000000 -1000000000000000000'), ('5 0 9 1001', '51'), ('5 1 9 1001', '52'), ('5 1 1 1001', '53'), ('5 5-1 1 0', '1')): put(f'line {l!r}', l, w)

def check(run):
    bad = 0
    def differ(kind, name, got, want):
        nonlocal bad
        if got != want: bad += 1; print(kind, name, str(got)[:300], 'and not', str(want)[:300])
    with tempfile.TemporaryDirectory(prefix='farm-water-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(''.join(l + '\n' for _, l, _ in E)); subprocess.run([run, i, o], check=True, capture_output=True); got = o.read_text().split('\n')
        differ('LINES', 'how many', len(got), len(E) + 1)
        for (n, l, w), g in zip(E, got): differ('WRONG', n, g, w); differ('MODEL', n, model(l), w)
        for n, q, w in MAPS:
            i.write_bytes(q); o.unlink(missing_ok=True); r = subprocess.run([run, 'maps', i, o], capture_output=True, text=True)
            differ('WRONG', n, int(r.stdout) if r.returncode == 2 and not o.exists() else (r.returncode, list(struct.iter_unpack('<qB', o.read_bytes())) if o.exists() else None), w if isinstance(w, int) else (0, w))
            if len(q) % 8 == 0: differ('MODEL', n, model_maps([v for v, in struct.iter_unpack('<q', q)]), w)
    print(f'examples: {len(E)} lines and {len(MAPS)} files of maps, {bad} wrong'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
