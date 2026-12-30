"""The worked examples of rule_2.md. The answers were worked out by hand from the words and are compared with rule_2.py.
The numbers K(1350), kx and ky at 13.5 degrees are those of the tables in the rules that are named."""
from math import floor
from rule_2 import *
n = bad = 0
def eq(name, got, want):
    global n, bad; n += 1
    if got != want: bad += 1; print(name, 'gives', got, 'and not', want)
def no(name, why, f, *a):
    try: eq(name, f(*a), why)
    except Refused as e: eq(name, str(e), why)
D = DEG; k = known; m = gone; at = lambda x, y: (int(Q(str(x)) * D), int(Q(str(y)) * D)); far = 5
def part(w, s, e, n): return [[at(w, s), at(e, s), at(e, n), at(w, n)]]
def box(*b): return [part(*b)]

# 2, entry 341. A strip of 0.01 degree from 13.5 on, 1 unit of width is 119.7746466 / 10^5 cm2
def wide(u): return [[[(78 * D, 13500 * D // 1000), (78 * D + u, 13500 * D // 1000), (78 * D + u, 13510 * D // 1000), (78 * D, 13510 * D // 1000)]]]
W = 33_396_049_277_093; HA400 = 4 * 10**10; two = wide(2 * W); H = 10**8
eq('2.1', remain([wide(W), wide(W + 1), two], [M] * 3, 'drawn', HA400)[:2], ([2, 3], [(4, HA400), (0, HA400), (0, 2 * HA400)]))
eq('2.1 exact', [floor(10**6 * (ground(wide(W + i)) - HA400)) for i in (0, 1)], [-5, 1193])
st = [401 * H, HA400, M]; eq('2.2 column', remain([wide(W), two, two], st, 'column', HA400)[:2], ([1], [(0, 401 * H), (4, HA400), (3, M)])); eq('2.2 each', remain([wide(W), two, two], st, 'each', HA400)[0], [1, 3]); eq('2.2 drawn', remain([wide(W), two, two], st, 'drawn', HA400)[0], [2, 3])
eq('2.3', remain([M, [], two], [900 * H, 900 * H, M], 'column', HA400)[:2], ([3], [(1, M), (2, M), (0, 2 * HA400)])); eq('2.4', remain([two, two], [M, M], 'column', HA400)[0], [1, 2]); eq('2.5', remain([], [], 'each', 0)[0], [])
eight = [[[at(78, 13.5), at(78.02, 13.51), at(78.02, 13.5), at(78, 13.51)]]]; eq('2.6', remain([eight], [M], 'drawn', HA400)[1], [(4, 11_977_464_660)])
eq('2.7', remain([two[0:1] + two], [M], 'drawn', 0)[1], [(0, 2 * HA400)])

# 3, entry 325
S = [(1, box(0, 0, 10, 10)), (2, box(10, 0, 20, 10)), (3, box(20, 0, 30, 10))]; ps = lambda *v: [p if p == M else at(*p) for p in v]; c = lambda x, y: k((round(x * 10**9), round(y * 10**9)))
r = plan(S, ps((5, 5), (25, 5), M, (50, 50)), ps((15, 5), (5, 5), (25, 1), M), 'largest', 'chosen')
eq('3.1', (r['settlements'], r['chosen'], r['centre'], r['wells']), ([(1, 1), (1, 3), (3, 0), (2, 0)], [(1, c(5, 5)), (3, c(25, 5))], c(15, 5), [(2, 0), (1, 1), (1, 3), (3, 0)]))
eq('3.1 all', plan(S, ps((5, 5), (25, 5)), ps((15, 5)), 'largest', 'all')['wells'], [(1, 2)])
side = [(10 * D, 5 * D), (10 * D - 1000, 5 * D), (30 * D, 5 * D)]; eq('3.2', plan(S, side, [], 'largest', 'all')['settlements'], [(1, 2), (1, 1), (2, 0)]); eq('3.2 first', plan(S, side, [], 'first', 'all')['settlements'], [(1, 1), (1, 1), (1, 3)]); eq('3.2 rounded', R(10 * D - 1000, 10**7) * 10**7, 10 * D)
o = [(1, box(0, 0, 10, 10)), (4, box(0, 0, 5, 10))]; r = plan(o, ps((8, 5)), [], 'largest', 'chosen'); eq('3.3', r['centre'], c(5, 5)); r = plan(o, ps((8, 5), (2, 5)), [], 'first', 'chosen'); eq('3.3 one', r['settlements'], [(1, 1), (1, 1)])
o = [(1, box(0, 0, 10, 10)), (4, box(5, 0, 11, 10))]; r = plan(o, ps((1, 5), (10.5, 5)), [], 'largest', 'chosen'); eq('3.4', r['centre'], k((6_125_000_000, 5 * 10**9)))
r = plan(S, ps(M, (50, 50)), ps((5, 5)), 'largest', 'chosen'); eq('3.5', (r['chosen'], r['centre'], r['wells']), ([], m(5), [(2, 0)]))
o = [(7, [[[at(40, 0), at(42, 0)]]]), (1, box(0, 0, 10, 10))]; r = plan(o, ps((41, 0), (5, 5)), ps((41, 0)), 'first', 'chosen'); eq('3.6', (r['settlements'], r['chosen'], r['centre'], r['wells']), ([(1, 7), (1, 1)], [(1, c(5, 5)), (7, m(5))], c(5, 5), [(1, 7)]))
o = [(1, box(0, 0, 10, 10)), (1, box(20, 0, 30, 20))]; r = plan(o, ps((5, 5)), [], 'largest', 'chosen'); eq('3.7', r['centre'], k((18_333_333_333, 8_333_333_333)))

# 4, entry 289
V = [(1, box(0, 0, 10, 10)), (2, box(10, 0, 20, 10)), (3, box(15, 0, 25, 10))]; pl, od = 'Plantation', 'Un Identified'
w = [(at(5, 5), '2019-07-05', pl), (at(10, 5), '05-Jul-19 12:04:33', 'PLANTATION '), (at(16, 5), '2020/1/1', 'Household Livelihood'), (at(5, 5), None, pl), (at(5, 5), 'soon', pl), (at(5, 5), '2018-12-31', pl), (at(5, 5), '2022-01-01', pl), (at(5, 5), '2021-1-1', od), (at(50, 5), '2019-1-1', pl), (M, '2019-1-1', None)]
def s4(unknown=2, shared=1, least=1): r = count(V, w, 2019, 2021, unknown, shared, least); return r['table'], r['total'], r['five'], r['lost']
t = {(1, 2019, 3): 1, (2, 2019, 3): 1, (2, 2020, 6): 1, (3, 2020, 6): 1}
eq('4.1', s4(), (t, [(1, 1, 0), (2, 2, 0), (3, 1, 0)], (2, 2, 2, 1, 3), 1)); u = {q: v for q, v in t.items() if q[0] != 3}; eq('4.2', s4(shared=0), (u, [(1, 1, 0), (2, 2, 0), (3, 0, 1)], (2, 2, 2, 1, 3), 1))
eq('4.3', s4(unknown=1), (t | {(1, 2021, 7): 1}, [(1, 2, 0), (2, 2, 0), (3, 1, 0)], (2, 2, 0, 2, 4), 1)); eq('4.3 own', s4(unknown=0)[0], t | {(1, 2021, 0): 1})
eq('4.4', [x[2] for x in s4(least=2)[1]], [1, 0, 1]); near = [((10 * D - 1000, 5 * D), '2019-1-1', pl)]; eq('4.5', count(V, near, 2019, 2019, 2, 1, 0)['total'], [(1, 1, 0), (2, 0, 0), (3, 0, 0)])
eq('4.6', count([(1, V[0][1]), (1, V[0][1])], w[:1], 2019, 2019, 2, 1, 0)['total'], [(1, 1, 0)]); eq('4.7', count([], w[:1], 2019, 2019, 2, 1, 0)['five'], (0, 0, 0, 1, 0)); eq('4.8', count(V, [], 2019, 2019, 2, 1, 100)['total'], [(1, 0, 1), (2, 0, 1), (3, 0, 1)])

# 5, entry 334. A grid of 0.0003 degree, three rows and two columns; its first column of centres is 0.00015 degree east of 78
KX, KY = 108_263_475, 110_634_813; g = (78 * D, 13_500_450 * D // 10**6, 3 * D // 10**4, 3 * D // 10**4)
A, B = (*g, [[1, 2], [3, 4], [5, 6]]), (*g, [[9, 9], [7, 9], [M, 9]])
body = box(78, '13.49965', '78.0001', '13.50035'); X = Q(7, 10**8) * KX * KY / 100
def s5(b=body, maps=[A, B], grow=15_000, small=9_000_000, take='centre'): r = stream(b, maps, grow, small, take); return r['figures'], r['area'], r['margin']
eq('5.1', s5(), ([(5, 3, 3), (9, 3, 2)], 8_384_397, 15_000)); eq('5.1 scales', (R(X), stream(body, [A], 0, 0, 'centre')['scales'], stream(body, [A], 0, 0, 'centre')['centre']), (8_384_397, (KX, KY), (78_000_050_000, 13_500_000_000)))
eq('5.2', [s5(grow=v, maps=[A])[0] for v in (5_413, 5_414)], [[(M, 0, 0)], [(5, 3, 3)]]); eq('5.3', [s5(small=v, maps=[A])[2] for v in (8_384_396, 8_384_397)], [0, 15_000])
eq('5.4', s5(take='touched')[0], [(5, 3, 3), (9, 3, 2)]); h = Q(8, 10**4); u = floor(9 * 10**8 * D / (KX * KY * h)); thin = lambda v: [[[(78 * D, 134_996 * D // 10**4), (78 * D + v, 134_996 * D // 10**4), (78 * D + v, 135_004 * D // 10**4), (78 * D, 135_004 * D // 10**4)]]]
eq('5.5', (u, [s5(thin(v), [A])[1:] for v in (u, u + 1)], [s5(thin(v), [A])[0] for v in (u, u + 1)]), (93_924_470_093, [(9_000_000, 15_000), (9_000_000, 0)], [[(5, 3, 3)], [(M, 0, 0)]]))
sq = box(77, 12.5, 79, 14.5); F = 4_330_539 * KY; eq('5.6', [s5(sq, [], small=F + i)[1:] for i in (0, 1)], [(F, 0), (F, 15_000)])
eq('5.7', s5(maps=[(*g, [[M, 1], [M, 1], [M, 1]]), (*g, [])])[0], [(M, 3, 0), (M, 0, 0)]); no('5.8', 'Centre', s5, [[[at(78, 13.5), at(78.01, 13.5)]]]); no('5.8 wide', 'Centre', s5, box(77, 12.5, '79.000001', 14.5)); no('5.8 eight', 'Centre', s5, eight)

# 6, entry 294. The watershed has its centre at 13.5 degrees; 0.04 degree to the east are 4,330,539 mm
O = box(78, 13.495, 78.01, 13.505); lv = lambda y, a=77.99, b=78.03: [[at(a, y), at(b, y)]]; up = lambda x: [[at(x, 13.49), at(x, 13.51)]]
r = waters(O, [('Asha Nadi', lv(13.5)), (None, lv(13.5)), ('asha-nadi', lv(13.501)), ('Asha Nadi', lv(13.499)), ('Kala', up(78)), ('Bela', up(78.01)), ('NA', lv(13.6))], [('Asha Nadi', box(78.005, 13.5, 78.015, 13.505)), (None, box(79, 13, 80, 14)), ('Kala', box(78.005, 13.5, 78.015, 13.505)), (None, [])])
eq('6.1', (r['rivers'], r['scales'], r['centre']), ([(1, 3_247_904), (6, 0), (5, 1_106_348), (2, 1_082_635)], (KX, KY), (78_005_000_000, 13_500_000_000))); eq('6.1 rounded', 3 * R(Q(4_330_539, 4)), 3_247_905)
eq('6.2', r['areas'], [2_994_366_165, 0, 2_994_366_165, 0]); eq('6.3', waters(O, [], [])['rivers'], []); eq('6.4', waters(O, [('Asha', [[at(78, 13.5)]]), ('Asha', [])], [])['rivers'], [(1, 0)])
eq('6.5', waters(O, [('Asha', [lv(13.5)[0], lv(13.5)[0]])], [])['rivers'], [(1, 2_165_270)]); no('6.6', 'Centre', waters, [], [], [])

# 7, what is refused
no('7.1', 'Argument', remain, [box(0, 0, 1, 60.001)], [M], 'each', -1); no('7.2', 'Range', remain, [box(0, 0, 1, 60.001)], [M], 'each', 0); no('7.3', 'Size', remain, [M], [], 'each', 0); no('7.4', 'Range', plan, [(0, [])], [], [], 'first', 'all')
no('7.5', 'Argument', count, [], [], 2020, 2019, 2, 1, 0); no('7.6', 'Argument', count, [], [], 1900, 2000, 2, 1, 0); no('7.7', 'Size', stream, body, [(*g, [[1], [1, 2]])], 0, 0, 'centre'); no('7.8', 'Range', stream, [], [(0, 0, 0, 1, [])], 0, 0, 'centre'); no('7.9', 'Size', count, [], [(M, 'x' * 1001, None)], 2019, 2019, 2, 1, 0)
print(n, 'checks,', bad, 'differ')
