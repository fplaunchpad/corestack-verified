"""The worked examples of rule_1.md. The answers were worked out by hand from the words and are compared with rule_1.py."""
from rule_1 import *
n = bad = 0
def eq(name, got, want):
    global n, bad; n += 1
    if got != want: bad += 1; print(name, 'gives', got, 'and not', want)
def no(name, why, f, *a):
    try: eq(name, f(*a), why)
    except Refused as e: eq(name, str(e), why)
k = known; m = gone; ks = lambda *v: [x if isinstance(x, tuple) else k(x) for x in v]; L, B = m(2), m(4)

# 2, entry 299
P1, P2 = [50_000, 0, 10_000, 200_000, 40_000, 100_000, 0], [90_000, 4_000, 30_000, 400_000, 80_000, 60_000, 20_000]
S1 = [100_000, 20_000, 400_000, 100_000, 50_000, 30_000, 0]; two = [S1 + P1, [L] * 7 + P2]
A = ('skip', 'zero', 'kharif')
r = land([1, 3], two, *A); eq('2.1', (r['means'], r['k'], r['farm']), (ks(25_000, 5_000, 100_000, 45_000, 80_000, 3_000, 25_000, 435_000), [2] * 8, [(k(180_000), k(300_000)), (k(0), k(480_000))]))
eq('2.2', land([1, 3], two, 'skip', 'zero', 'both')['means'][7], k(505_000))
r = land([1, 3], two, 'skip', 'missing', 'kharif'); eq('2.3', (r['means'][:4], r['k'][:4], r['farm'][1][0]), (ks(100_000, 20_000, 400_000, 180_000), [1] * 4, L))
eq('2.3 strict', land([1, 3], two, 'strict', 'missing', 'kharif')['means'], [L] * 4 + ks(80_000, 3_000, 25_000, 435_000))
b = [list(r) for r in two]; b[0][1] = B; b[0][12] = B
r = land([1, 3], b, *A); eq('2.4', (r['means'], r['k'], r['farm'][0]), (ks(25_000, 0, 100_000, 45_000, 80_000, 3_000, 25_000, 480_000), [2, 1, 2, 2, 2, 2, 2, 1], (k(180_000), B)))
eq('2.5', land([B, 3], two, *A)['means'], ks(0, 0, 0, 0, 90_000, 4_000, 30_000, 480_000)); eq('2.5 strict', land([B, 3], two, 'strict', 'zero', 'kharif')['means'], [B] * 8)
c = [0, 0, 0, 100_049, 100_049, 100_049, 0]; eq('2.6', land([7], [c + [0] * 7], *A)['means'][3], k(300_147)); eq('2.6 rounded', 3 * R(100_049, 100) * 100, 300_000)
eq('2.7', land([1, 1], [[1] + [0] * 13, [2] + [0] * 13], *A)['means'][0], k(2)); eq('2.8', land([0], [S1 + P1], *A)['means'], [m(5)] * 8)

# 3, entry 317
D = [[(3, 2, 2), (5, 0, 2), (0, 0, 2)], [(6, 0, 1), (6, 0, 1), (0, 0, 3)], [(0, 0, 4), (0, 0, 2), (6, 0, 0)], [(0, 0, 0)] * 3]; a = [1, 2, 3, 4]
def s3(areas=a, d=D, gaps='skip', unknown='fails', edge='at_least', later='at_least', among='one'): return drought(areas, d, gaps, unknown, 5, edge, later, 2, 2, among)
f = lambda r: (r['area'], r['share'], r['years'])
r = s3(); eq('3.1', (*f(r), r['both'], r['one'], r['count'], r['known'], r['k']), (k(1), k(100_000), ks(500_000, 500_000, 500_000), ks(1, 0, 0, 0), ks(1, 1, 1, 0), ks(2, 2, 1, 0), [3] * 4, [3] * 3)); eq('3.1 spells', r['spell'], ks(2, Q(5, 3), 2, 0))
eq('3.2', s3(later='above')['years'], ks(333_333, 333_333, 500_000)); eq('3.2 edge', f(s3(edge='above'))[:2], (k(0), k(0))); eq('3.3', s3(among='all')['years'], ks(300_000, 300_000, 300_000))
d = [list(w) for w in D]; d[1][0] = (6, B, 1); eq('3.4', f(s3(d=d)), (k(1), k(100_000), ks(250_000, 250_000, 750_000))); r = s3(d=d); eq('3.4 marks', (r['count'][1], r['known'][1], r['one'][1]), (k(1), 2, k(0)))
r = s3(d=d, gaps='strict', unknown='open'); eq('3.4 strict', (*f(r), r['both'][1], r['one'][1]), (k(1), k(100_000), [B] * 3, k(0), B))
eq('3.5', f(s3([B, 2, 3, 4])), (k(0), k(0), ks(400_000, 400_000, 600_000))); eq('3.5 strict', f(s3([B, 2, 3, 4], gaps='strict')), (B, B, [B] * 3))
d = [list(w) for w in D]; d[0] = [(3, 2, B), (5, 0, B), (0, 0, B)]
r = s3(d=d); eq('3.6', (r['area'], r['both'][0], r['one'][0]), (k(0), k(0), k(1))); r = s3(d=d, unknown='open'); eq('3.6 open', (r['area'], r['share'], r['both'][0], r['one'][0], r['years']), (k(0), k(0), B, k(1), ks(500_000, 500_000, 500_000)))
six = [[(5, 0, 2), (5, 0, 2), (0, 0, 2), (0, 0, 2), (0, 0, 2), (0, 0, 1)]]; r = s3([9], six); eq('3.7', (r['area'], r['spell'][0], R(r['spell'][0][0])), (k(0), k(Q(11, 6)), 2))
eq('3.8', f(s3([9], [[(0, 0, 0)]])), (k(0), k(0), [m(5)])); eq('3.8 all', f(s3([9], [[(0, 0, 0)]], among='all'))[2], [k(0)]); eq('3.9', f(s3([0], [[(9, 0, 2)] * 2])), (k(0), m(5), [m(5)] * 2))

# 4, entry 320
good, edge_, fall = [(31, 31, 100)] * 5, [(30, 31, 100)] * 5, [(50, 40, 100), (40, 32, 80), (30, 24, 60), (20, 16, 40), (10, 8, 20)]
def s4(areas, y, gaps='skip', unknown='open', dry='out'): return fish(areas, y, gaps, unknown, CRIT, 30, 100, dry)
g = lambda r: (r['share'], r['area'], r['score'], r['flag'])
r = s4([1, 1, 2], [good, edge_, fall]); eq('4.1', (*g(r), r['rabi'], r['zaid'], r['trend']), (k(250_000), k(1), ks(100, 66, 67), ks(1, 0, 0), ks(310_000, 300_000, 500_000), ks(310_000, 310_000, 400_000), ks(0, 0, -1)))
dry = [(0, 0, 0)] * 2 + [(5, 5, 5)] + [(0, 0, 0)] * 2; eq('4.2', g(s4([1], [dry]))[2:], (ks(100), ks(1))); r = s4([1], [dry], dry='zero'); eq('4.2 zero', (r['score'], r['rabi']), (ks(33), ks(200_000)))
w = [(B, 31, 100)] + good[1:]; eq('4.3', g(s4([1], [w]))[2:], (ks(100), ks(1))); eq('4.3 strict', g(s4([1], [w], 'strict')), (B, B, [B], [B]))
w = [(31, 31, B)] + good[1:]; eq('4.4', g(s4([1, 3], [w, good])), (k(1_000_000), k(3), [m(5), k(100)], [m(5), k(1)])); eq('4.4 fails', g(s4([1, 3], [w, good], unknown='fails')), (k(750_000), k(3), ks(67, 100), ks(0, 1)))
eq('4.5', g(s4([B, 3], [good, edge_])), (k(0), k(0), ks(100, 66), ks(1, 0)))
w = [(3_000_001, 3_000_001, 10**7)] * 5; r = s4([4], [w]); eq('4.6', (r['share'], r['rabi'], r['exact'][0][0]), (k(1_000_000), ks(300_000), k(Q(3_000_001, 10**7))))
w = [(L, L, L)] * 5; eq('4.7', g(s4([1], [w])), (L, L, [L], [L])); eq('4.7 fails', g(s4([1], [w], unknown='fails'))[2:], (ks(0), ks(0)))
eq('4.8', s4([1], [[(0, 0, 0)] * 5])['score'], [m(5)]); eq('4.8 zero', s4([1], [[(0, 0, 0)] * 5], dry='zero')['score'], ks(33))

# 5, entry 324
def s5(v, gaps='skip', absent='zero'): r = works([v], gaps, absent)[0]; return r['composite'], r['irrigation'], r['works'], r['total'], r['k']
c1, c2, c3 = ks(1, 100), ks(2, 66), ks(3, 33); c1, c2, c3 = tuple(c1), tuple(c2), tuple(c3)
eq('5.1', s5((None, 330_000, 10**6, [50, 50])), (k(830_000), c2, c2, k(100), 2))
eq('5.2', [s5((None, i, 0, [150, x]))[:3] for i, x in ((329_999, 149), (660_000, 150), (660_001, 151))], [(k(330_000), c3, c2), (k(500_000), c2, c1), (k(500_000), c1, c1)]); eq('5.2 99', s5((None, 0, 0, [99]))[2], c3)
eq('5.3', s5(('HIGH', 0, 500_000, [L, L])), (k(415_000), c1, c3, k(0), 2)); eq('5.3 missing', s5(('HIGH', 0, 500_000, [L, L]), absent='missing'), (L, c1, (L, L), L, 0))
eq('5.4', s5(('Good', 900_000, B, [400, B])), (B, (m(6), m(6)), c1, k(400), 1)); eq('5.4 strict', s5(('Good', 900_000, 0, [400, B]), 'strict'), (B, (m(6), m(6)), (B, B), B, 1))
eq('5.5', s5((None, B, 335_000, [0]))[:2], (k(332_500), (B, B))); eq('5.5 rounded', R(335_000, 10_000), 34); eq('5.6', s5((None, 0, 333_333, [0]))[0], k(331_667))

# 6, entry 322
V = [500, 1200, 1999, 12_000, 7999, 30_000, 3000, B, 40_000, B, 20_000, 100, 200, 300, 5000, 690, 5000, 20_840, B, B, B, 1000, L]; mm = lambda v: [x * 1000 if isinstance(x, int) else x for x in v]
def s6(change={}, far='strict', near='skip'): v = mm(V); [v.__setitem__(i - 1, x) for i, x in change.items()]; return services([v], far, near)[0]
r = s6(); eq('6.1', (r['distances'], r['k'], r['cls'], r['score']), (ks(1_999_000, 7_999_000, B, 20_000_000, 5_000_000, 690_000, B, 1_000_000, L, 20_840_000), [3, 3, 1, 2, 4, 3, 0, 1, 0, 1], k(1), k(100)))
eq('6.1 skip', s6(far='skip')['distances'][2], k(3_000_000)); eq('6.1 near', s6(near='strict')['distances'][3], B)
eq('6.2', [s6({3: e, 5: h})['cls'][0] for e, h in ((2_000_000, 7_999_999), (1_999_999, 8_000_000), (2_000_001, 8_000_000), (2_000_001, 8_000_001), (1_999_999, 7_999_999))], [2, 2, 2, 3, 1])
eq('6.3', [s6({3: B})['cls'], s6({3: B})['score'], s6({3: B}, far='skip')['cls'], s6({3: B, 5: 9_000_000}, far='skip')['cls']], [B, B, k(1), k(2)]); eq('6.4', s6({4: B, 5: L, 6: B})['cls'], B)
eq('6.5', [s6({3: 2_004_000, 5: 9_000_000})['cls'], s6({3: 2_000_000, 5: 9_000_000})['cls'], s6({3: 1_996_000, 5: 3_000_000})['cls'], s6({3: 2_000_000, 5: 3_000_000})['cls']], ks(3, 2, 1, 2))

# 7, entry 326
rec = [('Asha', None, 5), ('asha ', None, B), ('NA', None, 2), ('Aba', None, 0), (None, None, 3)]
eq('7.1', tallies(rec, 'skip'), [(4, 1, k(0), 1), (1, 2, k(5), 1), (3, 2, k(5), 2)]); eq('7.2', tallies(rec, 'strict')[1], (1, 2, B, 1))
eq('7.3', tallies([('Asha', 'Pond', 4), ('Asha', None, 1), ('Asha', 'check-dam', 2), ('asha', 'POND', 3), ('Asha Nagar', 'Pond', B)], 'skip'), [(3, 1, k(2), 1), (1, 2, k(7), 2), (2, 1, k(1), 1), (5, 1, B, 0)]); eq('7.4', tallies([], 'skip'), [])

# 8, entry 319
ls = [(1, [11, 12]), (2, [12, 13]), (3, [13, 99])]; vs = [(11, 180_000), (12, 170_000), (13, M)]; ask = [11, 12, 13, 14]
def s8(by, facts, op, limit, gaps='skip', unknown='fails', absent='missing', lists=ls): r = marks(4, lists, by, facts, op, limit, ask, gaps, unknown, absent); return r['villages'], r['numbers'], r['marks'], r['lost']
x = ('villages', vs, '>', 170_000)
eq('8.1', s8(*x), ([(k(1), 1, 1), (k(1), 2, 2), (k(0), 2, 2), (m(5), 0, 0)], [2, 1, 1], ks(1, 0, 0, L), 1))
eq('8.2', s8(*x, unknown='open'), ([(k(1), 1, 1), (k(1), 1, 2), (B, 0, 2), (m(5), 0, 0)], [2, 0, 2], [k(1), B, B, L], 1)); eq('8.2 strict', s8(*x, gaps='strict', unknown='open')[0][1], (B, 1, 2))
wk = [(1, [60, 39]), (2, [60, 40])]; y = ('works', wk, '<', 100)
eq('8.3', s8(*y), ([(k(1), 1, 1), (k(1), 2, 2), (k(0), 1, 2), (m(5), 0, 0)], [2, 1, 1], [k(1), k(0), L, L], 1)); eq('8.3 zero', (s8(*y, absent='zero')[0][2], s8(*y, absent='zero')[2]), ((k(1), 2, 2), ks(1, 0, 1, 1))); eq('8.3 strict', s8(*y, gaps='strict')[0][2], (L, 1, 2))
y = ('works', [(1, [60, 39]), (2, [60, M])], '<', 100); eq('8.4', s8(*y)[2][1], k(1)); eq('8.4 strict', s8(*y, gaps='strict')[2][1], B)
eq('8.5', [s8('villages', [(11, v)], '>', 170_000)[2][0] for v in (170_040, 170_000)], ks(1, 0)); eq('8.6', s8(*x, lists=None), ([(m(5), 0, 0)] * 4, [0, 0, 4], [m(1)] * 4, 4))
eq('8.7', s8(*x, lists=[(1, [11]), (1, [12]), (2, M), (3, [0, 11])])[2], [m(3), B, k(1), L])

# 9, what is refused
no('9.1', 'Argument', land, [-1], [S1 + P1], 'all', 'zero', 'kharif'); no('9.2', 'Range', land, [10**14 + 1], [S1 + P1], *A); no('9.3', 'Range', land, [1], [[1_000_001] + [0] * 13], *A); no('9.4', 'Size', land, [], [], *A)
no('9.5', 'Range', s3, [1], [[(101, 0, 0)]]); no('9.6', 'Argument', fish, [1], [good], 'skip', 'open', CRIT, 3, 2, 'out'); no('9.7', 'Size', services, [[1] * 22], 'skip', 'skip'); no('9.8', 'Range', services, [[20_015_114_001] + [0] * 22], 'skip', 'skip')
no('9.9', 'Size', marks, 1, [], 'villages', [], '>', 0, [1, 1], 'skip', 'open', 'zero'); no('9.10', 'Range', marks, 1, [], 'villages', [], '>', 0, [0], 'skip', 'open', 'zero'); no('9.11', 'Range', tallies, [('A', None, -1)], 'skip')
no('9.12', 'Argument', works, [('x' * 1001, 0, 0, [1])], 'skip', 'zero', (5, 4, 'in')); no('9.13', 'Size', works, [('x' * 1001, 0, 0, [1])], 'skip', 'zero')
print(n, 'checks,', bad, 'differ')
