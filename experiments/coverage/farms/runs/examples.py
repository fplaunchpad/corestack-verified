"""The examples of rule_1.md and rule_2.md. The numbers were worked out by hand from the words; this checks them. python3 examples.py"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from fractions import Fraction as F
import rule
from rule import day, DAY
n = 0
def eq(name, got, want):
    global n; n += 1
    if got != want: print('DIFFERENT', name, 'program', got, 'by hand', want)
M = None; T = 10**10
def box(a, b, c, d): return [[(a, b), (c, b), (c, d), (a, d)]]
def ask(p, shapes, t=T): return rule.closed((int(p[0]*T), int(p[1]*T)), [[[[(int(x*T), int(y*T)) for x, y in r] for r in part] for part in s] for s in shapes], t)
A = [box(0, 0, 100, 100)]
two = [A, [box(102, 0, 200, 100)]]
for p, w in (((101, 50), 2), ((100, 50), 1), ((101, 100), 2), ((101, F(201, 2)), 0), ((50, 50), 1), ((300, 50), 0)): eq(('gap 2', p), ask(p, two), w)
eq('gap 2, t 0', ask((101, 50), two, 0), 0)
far = [A, [box(102 + F(1, T), 0, 200, 100)]]
eq('gap 2 and a unit', ask((101, 50), far), 0); eq('gap 3', ask((F(203, 2), 50), [A, [box(103, 0, 200, 100)]]), 0)
def slope(h): return [[[[(0, 0), (100, 0), (100, 100)]]], [[[(0, h), (100, 100 + h), (0, 100 + h)]]]]
eq('slope 4', ask((50, 52), slope(4)), 2); eq('slope 5', ask((50, F(105, 2)), slope(5)), 0)
V = [[[[(0, 0), (20, 0), (20, 15), (10, 5), (0, 15)]]]]
for y, w in ((5, 1), (F(11, 2), 2), (6, 2), (F(13, 2), 0)): eq(('notch', y), ask((10, y), V), w)
hole = lambda k: [[box(0, 0, 10, 10) + box(4, 4, 4 + k, 4 + k)]]
eq('hole 2', ask((5, 5), hole(2)), 2); eq('hole 3', ask((F(11, 2), F(11, 2)), hole(3)), 0); eq('hole 3, corner', ask((4 + F(1, 100), 4 + F(1, 100)), hole(3)), 0); eq('hole 3, edge', ask((4, 5), hole(3)), 1)

rec = [(5, 1, 100, 8, 50), (5, 1, 200, 6, 40), (5, 1, 200, 7, 30), (5, 1, 200, 7, 30), (5, 1, M, 9, 90), (6, 1, M, M, 10), (6, 1, M, 5, 1), (6, 0, 300, 9, 20), (0, 1, 1, 1, 1), (0, 1, 2, 1, 1)]
ones = lambda *k: [int(i + 1 in k) for i in range(10)]
eq('records', rule.records(rec, 1, 'drop'), (ones(3, 7), 2, 2)); eq('records 0', rule.records(rec, 0, 'drop'), (ones(3, 8), 2, 2)); eq('records one', rule.records(rec, 1, 'one'), (ones(3, 7, 10), 3, 0)); eq('no record', rule.records([]), ([], 0, 0))

j = lambda y: day(y, 7, 1)*DAY
eq('1 July', [day(y, 7, 1) for y in (1970, 2018, 2019, 2020, 2021)], [181, 17713, 18078, 18444, 18809]); eq('seconds', (j(2019), j(2020)), (1561939200, 1593561600))
Y = rule.year
eq('kharif', Y(day(2019, 7, 5)*DAY, day(2019, 11, 1)*DAY), (2019, 119*DAY)); eq('tie', Y(j(2020) - 30*DAY, j(2020) + 30*DAY), (2019, 2592000)); eq('one more', Y(j(2020) - 30*DAY, j(2020) + 30*DAY + 1), (2020, 2592001))
eq('three years', Y(j(2018), j(2021)), (2019, 366*DAY)); eq('empty', Y(5, 5), None); eq('before', Y(j(2019) - 1, j(2019)), (2018, 1)); eq('after', Y(j(2019), j(2019) + 1), (2019, 1))
eq('India', (Y(1561919400, 1561919401, 19800), Y(1561919400, 1561919401)), ((2019, 1), (2018, 1)))
c = 10**16; rice = (7, day(2019, 7, 5)*DAY, day(2019, 11, 1)*DAY, [1, 0, 0], [95*c, M, M]); nut = (7, day(2019, 12, 1)*DAY, day(2020, 4, 5)*DAY, [2, 1, 0], [40*c, 30*c, M])
eq('two crops', rule.crops([rice, nut]), [(7, 2019, 2, [2, 1, 0], [40*c, 30*c, M], 18231, 18357, 126*DAY, 2)]); eq('sure', rule.crops([rice, nut], first='sure'), [(7, 2019, 1, [1, 0, 0], [95*c, M, M], 18082, 18201, 119*DAY, 2)])
s0 = j(2019); mk = lambda s, l, q, crop=3, farm=7: (farm, s, s + l, [crop, 0, 0], [q, M, M])
eq('ties', [r[2] for r in rule.crops([mk(s0 + 50, 100, M), mk(s0 + 50, 100, 5), mk(s0 + 40, 100, 5), mk(s0 + 40, 100, 5), mk(s0, 99, 9)])], [3]); eq('confidence missing in all', [r[2] for r in rule.crops([mk(s0 + 50, 100, M), mk(s0 + 40, 100, M)])], [2])
eq('not usable', rule.crops([mk(s0, 100, 5, crop=0), mk(s0, 0, 5), mk(s0, 100, 5, farm=0)]), []); eq('order', [(r[0], r[1], r[2]) for r in rule.crops([mk(j(2020), 9, 5, farm=8), mk(j(2021), 9, 5), mk(j(2020), 9, 5)])], [(7, 2020, 3), (7, 2021, 2), (8, 2020, 1)])
S = day(2017, 7, 1); w, last, dates = rule.series(S, day(2026, 6, 30))
eq('series', (S, len(w), w[:2], last, len(dates), dates[-1] == last), (17348, 9, [(17348, 17712, 2017), (17712, 18076, 2018)], day(2026, 6, 20), 235, True)); eq('one window', rule.series(S, S + 364)[0], [(17348, 17712, 2017)]); eq('none', rule.series(S, S + 363), ([], S, []))

# rule 2
z1 = [[-9_999_000_000, 5, M, -1], [7, M, M, 8]]; z2 = [[2, 3, M, 4], [6, 6, M, 6]]
eq('zones', rule.mosaic([z1, z2]), ([[2, 5, M, -1], [7, 6, M, 8]], [[2, 1, 0, 1], [1, 2, 0, 1]])); eq('zones zero', rule.mosaic([z1, z2], low='zero'), ([[2, 5, M, 4], [7, 6, M, 8]], [[2, 1, 0, 2], [1, 2, 0, 1]]))
eq('zones pixel', rule.mosaic([z1, z2], low='zero', by='pixel'), ([[M, 5, M, M], [7, M, M, 8]], [[0, 1, 0, 0], [1, 0, 0, 1]]))
c, y, k = rule.correct(2019, [10000]*12, 10000); eq('corrected', [rule.out4(v) for v in c], [20980, 19560, 17319, 14860, 12839, 11800, 12020, 13440, 15681, 18140, 20161, 21200])
eq('year', (rule.out4(y), k), (6041620, 12))          # 366 mm and 238.162 mm from the table
c, y, k = rule.correct(2019, [M]*5 + [10000] + [M]*6, 10000); eq('December', (rule.out4(y), k), (365800, 1)); eq('scale', rule.out4(rule.correct(2019, [M]*5 + [10000] + [M]*6, 10000, 'scale')[1]), 4318800); eq('empty', rule.correct(2019, [M]*5 + [10000] + [M]*6, 10000, 'empty')[1], None)
eq('half', rule.out4(rule.correct(2019, [0]*12, 25)[0][5]), 5); eq('no crop', [rule.out4(v) for v in rule.correct(2019, [123]*12, 0)[0]], [123]*12); eq('no intensity', rule.correct(2019, [1]*12, M)[1:], (None, 0))
one = lambda a, p, x=0, **k: (lambda c: tuple(v[0] for v in rule.mai([a] + [M]*11, [p] + [M]*11, c, M, M, M, **k)[:2]))(rule.correct(2019, [a] + [M]*11, x)[0])
for a, m, e, r in ((20000, 5000, 1, 1), (20001, 5000, 0, 1), (20002, 5001, 0, 0), (10000, 2500, 2, 2), (10001, 2500, 1, 2), (50000, 10000, 0, 0), (0, 0, 2, 2)): eq(a, (one(a, 40000, decide='exact'), one(a, 40000)), ((m, e), (m, r)))
eq('no PET', (one(1, 0), one(1, M)), ((M, M), (M, M))); eq('no x', (one(20000, 40000, M), one(20000, 40000, M, water='only')), ((5000, 1), (M, M))); eq('raw', (one(20000, 40000, 10000), one(20000, 40000, 10000, water='raw')), ((7745, 0), (5000, 1)))
r = rule.mai([20000, 20004, M, M] + [M]*8, [40000]*12, [20000*10**10, 20004*10**10] + [M]*10, 6000000, 8000000, F(9000000*10**10)); eq('season', (r[2], r[3], r[4]), (7500, 5001, 0))
eq('annual corrected', rule.mai([M]*12, [M]*12, [M]*12, 6000000, 8000000, F(9000000*10**10), annual='corrected')[2], 10000)
ys = [([3000, 4000, 8000, 9000], [1, 1, 0, 0]), ([2000, 7000, 7000, 7000], [2, 0, 0, 0]), ([7000]*4, [0]*4), ([M]*4, [M]*4), ([2000, 3000, M, M], [2, 1, M, M])]
D = lambda *a: ('drought', *a)
eq('drought', rule.drought(ys), (D(4, 3, 133, 4750), D(4, 1, 400, 6000), D(4, 1, 400, 2500))); eq('worst', rule.drought(ys, kind='worst')[1:], (D(4, 1, 400, 6000), D(4, 2, 200, 4125)))
eq('need 3', rule.drought(ys, need=3), (D(3, 2, 150, 5875), D(3, 1, 300, 6000), ('none', 3, 0, None, None))); eq('dry 2', rule.drought(ys, dry=2)[0], D(4, 2, 200, 4250))
eq('9 of 8', rule.drought([ys[0]]*8 + [ys[2]])[0], D(9, 8, 113, 6000)); eq('no data', rule.drought([ys[3]]), (('no data', 0, 0, None, None),)*3); eq('none', rule.drought([ys[2]])[0], ('none', 1, 0, None, None))
eq('three equal', rule.drought([([2000, 4000, 8000, M], [2, 1, 0, M])])[2], D(1, 1, 100, 4667))

# examples for the readings that the second program settled. Refusals are not in rule.py and are not checked here.
ring = [(0, 0), (10, 0), (10, 10), (0, 10)]
eq('ring twice', (ask((5, 5), [[[ring, ring]]]), ask((0, 5), [[[ring, ring]]]), ask((5, 5), [[[ring], [ring]]])), (0, 1, 1))
e = 180*10**15//T; eq('end of the map', ask((e - F(1, 2), 50), [[box(e - 100, 0, e - 1, 100)]]), 0)
more = rec + [(0, 0, 5, 1, 1)]
eq('outside, no number', (rule.records(more, 1, 'drop')[1:], rule.records(more, 0, 'drop')[1:], rule.records(more, 1, 'drop')[0][10]), ((2, 2), (2, 3), 0)); eq('by area', rule.records([(8, 1, 50, 5, 3), (8, 1, 50, 5, 4)], 1, 'drop'), ([0, 1], 1, 0))
eq('1899', Y(-2208988800, -2208902400), (1899, 86400))
take = lambda ps, first: [r[2] for r in rule.crops(ps, first=first)]
eq('sure takes', take([mk(s0 + 50, 100, M), mk(s0 + 50, 100, 5), mk(s0 + 40, 100, 5), mk(s0 + 40, 100, 5), mk(s0, 99, 9)], 'sure'), [5])
eq('ties, sure', (take([mk(s0, 100, 5), mk(s0, 200, 5)], 'sure'), take([mk(s0 + 50, 100, 5), mk(s0 + 40, 100, 5), mk(s0 + 40, 100, 5)], 'sure')), ([2], [2]))
for f in ('long', 'sure'): eq('whole start', [(r[1], r[2], r[7]) for r in rule.crops([mk(s0, 200, 5), mk(s0 - 100, 300, 5)], first=f)], [(2019, 2, 200)])
w = rule.series(day(2018, 1, 1), 18260); eq('January', (w[0], w[1], len(w[2]), day(2018, 12, 31)), ([(17532, 17896, 2018), (17896, 18260, 2018)], 18260, 53, 17896))
eq('mark, pixel', rule.mosaic([z1, z2], by='pixel'), ([[M, 5, M, -1], [7, M, M, 8]], [[0, 1, 0, 1], [1, 0, 0, 1]]))
y = rule.correct(2018, [1, M, 0] + [M]*9, 0, 'scale')[1]; eq('fraction', (y, y.denominator, rule.out4(y)), (F(11315*10**10, 61), 61, 185))
yr = lambda a, p, c, how: rule.mai([M]*12, [M]*12, [M]*12, a, p, c, annual=how)[2]
eq('factor', (yr(4000000, 8000000, 6*10**16, 'band'), yr(4000000, 8000000, 6*10**16, 'corrected')), (5000, 7500)); eq('fraction, year', (yr(M, 371, y, 'corrected'), yr(M, 371, 185*10**10, 'corrected')), (5000, 4987))
a3 = [50000, 40000, 30000] + [M]*9; r = rule.mai(a3, [40000]*12, rule.correct(2019, a3, 0)[0], M, M, M); eq('above 1', (r[0][:3], r[4]), ([10000, 10000, 7500], 1))
a1 = [30000] + [M]*11; c1 = rule.correct(2019, a1, 10000)[0]; eq('above 1, water', [(lambda r: (r[0][0], r[4]))(rule.mai(a1, [40000]*12, c1, M, M, M, water=k)) for k in ('mixed', 'raw')], [(10000, 1), (7500, 0)])
eq('W alone', [rule.mai([M]*12, [40000]*12, [20000*10**10] + [M]*11, M, M, M, water=k)[0][0] for k in ('only', 'mixed', 'raw')], [5000, 5000, M])
print(n, 'examples checked')
