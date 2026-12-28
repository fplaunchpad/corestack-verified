"""The worked examples of rule_1.md. The answers were worked out by hand from the words."""
from rule_1 import *
n = 0
def eq(got, want, what):
    global n; n += 1; assert got == want, f'{what}: got {got}, want {want}'
K = 10 ** 8; U = DEG // 1000; H = 10 ** 8            # thousandths of a degree are 100 m, H is 1 ha
ring = lambda *q, u=U: [(round(x * u), round(y * u)) for x, y in q]
box = lambda a, b, c, d, u=U: ring((a, b), (c, b), (c, d), (a, d), u=u)
fix = lambda o, f, pts=(): repair(o, K, K, f, ring(*pts))
def three(o, area, lost, added, same, what):
    for f, a, l, d in zip(('odd', 'round', 'side'), area, lost, added):
        r = fix(o, f); eq((r['area'], r['lost'], r['added'], r['same']), (a * H, l * H, d * H, same), f'{what} {f}')
sq = [[box(0, 0, 2, 2)]]; Z = (0, 0, 0)
three(sq, (4, 4, 4), Z, Z, True, '2.1')
three([[ring((0, 0), (2, 2), (2, 0), (0, 2))]], (2, 2, 1), (0, 0, 1), Z, False, '2.2'); eq(fix([[ring((0, 0), (2, 2), (2, 0), (0, 2))]], 'side', [(1.5, 1), (.5, 1)])['points'], [True, False], '2.2')
three([[ring((0, 2), (2, 0), (2, 2), (0, 0))]], (2, 2, 1), (0, 0, 1), Z, False, '2.3'); eq(fix([[ring((0, 2), (2, 0), (2, 2), (0, 0))]], 'side', [(1.5, 1), (.5, 1)])['points'], [False, True], '2.3')
three([[ring((0, 0), (0, 4), (3, 1), (3, 3))]], (5, 5, 4), (0, 0, 1), Z, False, '2.4'); eq(fix([[ring((0, 0), (0, 4), (3, 1), (3, 3))]], 'side', [(.5, 2), (2.8, 2)])['points'], [True, False], '2.4')
three([[box(0, 0, 2, 2) * 2]], (0, 4, 4), Z, (0, 4, 4), False, '2.5')
track = [[ring((0, 0), (4, 0), (4, 4), (1, 4), (1, 1), (3, 1), (3, 3), (0, 3))]]
three(track, (11, 15, 15), Z, (0, 4, 4), False, '2.6')
three([[box(0, 0, 4, 4), box(3, 1, 6, 2)]], (17, 15, 15), (0, 2, 2), Z, False, '2.7')
three([[box(0, 0, 2, 2)], [box(1, 0, 3, 2)]], (6, 6, 6), Z, Z, True, '2.8')
three([[box(0, 0, 2, 2), box(1, 0, 3, 2)], [box(2, 0, 4, 2)]], (6, 6, 4), (0, 0, 2), Z, False, '2.9')
three([[box(0, 0, 2, 2)], [box(2, 0, 4, 2)]], (8, 8, 8), Z, Z, True, '2.10')
three([], Z, Z, Z, True, '2.11'); three([[ring((0, 0), (2, 2))]], Z, Z, Z, True, '2.11')
for f in ('odd', 'round', 'side'):
    eq(fix(sq, f, [(0, 1), (1, 0), (2, 1), (1, 2)])['points'], [True, True, False, False], '2.12'); eq(fix([[box(0, 0, 2, 2)], [box(2, 0, 4, 2)]], f, [(2, 1)])['points'], [True], '2.12')
    eq(fix(track, f, [(2, 2)])['points'], [f != 'odd'], '2.12')
far = ring((0, 60001)); eq(repair([[far]], 0, K, 'odd', []), 'Scale', '2.13'); eq(repair([[far]], K, K, 'odd', far), 'Corner', '2.13'); eq(repair(sq, K, K, 'odd', far), 'Point', '2.13')

ha = lambda v: v if v is M else v * H
def kept(l, want, what):
    for s, w in zip(('column', 'each', 'drawn'), want): eq(remain([(ha(a), ha(b)) for a, b in l], s, 400 * H)[0], w, f'{what} {s}')
kept([(500, 400), (500, 401), (390, 401)], ([2, 3], [2, 3], [1, 2]), '3.1'); kept([(500, 500), (500, M)], ([1], [1, 2], [1, 2]), '3.2')
eq(remain([(500 * H, 500 * H), (500 * H, M)], 'column', 400 * H)[1][1], (3, M), '3.2'); kept([(500, M), (300, M)], ([1],) * 3, '3.3')
kept([(M, 900), (500, M)], ([2],) * 3, '3.4'); kept([(0, 900), (500, 0)], ([], [], [2]), '3.5'); eq([r[0] for r in remain([(0, 900 * H), (500 * H, 0)], 'column', 400 * H)[1]], [2, 4], '3.5'); kept([], ([],) * 3, '3.6')
eq(remain([(-1, M)], 'column', -1), 'Least', '3.7'); eq(remain([(400 * H + 1, M), (400 * H, M)], 'column', 400 * H)[0], [1], '3.7'); eq(remain([(1, 10 ** 17 + 1)], 'drawn', 0), 'Area', '3.7')

m = DEG // 10 ** 5; q = lambda a, b, c, d: box(a, b, c, d, u=m)
G = (0, 90 * m, 30 * m, 30 * m, [[1, 2], [3, 4], [5, 6]]); cm = 10 ** 4
def order(o, area, small=900, grid=G, grow=15_000):
    r = [largest(o, K, K, area * cm, grow, small * cm, t, [grid, grid]) for t in ('centre', 'touched')]; assert all(x[0] == x[1] for x in r); return [x[0] for x in r]
eq(order([[q(0, 0, 10, 89)]], 890), [(5, 3, 3), (5, 3, 3)], '4.1'); eq(order([[q(0, 0, 10, 90)]], 900), [(M, 0, 0), (5, 3, 3)], '4.2')
eq(order([[q(30, 0, 40, 30)]], 300), [(6, 2, 2), (6, 1, 1)], '4.3'); eq(order([[q(31, 0, 40, 30)]], 270), [(6, 1, 1), (6, 1, 1)], '4.4')
hole = [[q(0, 0, 60, 60), q(10, 10, 20, 20)]]; eq(order(hole, 3500), [(6, 3, 3), (6, 4, 4)], '4.5'); eq(order(hole, 3500, 3501), [(6, 6, 6), (6, 4, 4)], '4.6')
eq(order([[ring((15, 0), u=m)]], 0), [(5, 1, 1), (M, 0, 0)], '4.7'); eq(order([[q(100, 0, 110, 10)]], 100), [(M, 0, 0)] * 2, '4.8')
g = lambda *l: (0, 90 * m, 30 * m, 30 * m, [[1, 2], [3, 4], list(l)]); eq(order([[q(0, 0, 60, 30)]], 1800, grid=g(5, M)), [(5, 2, 1)] * 2, '4.9'); eq(order([[q(0, 0, 60, 30)]], 1800, grid=g(M, M)), [(M, 2, 0)] * 2, '4.9')
bad = (0, 0, 0, 1, []); eq(largest([], K, K, -1, -1, 0, 'centre', [G]), 'Area', '4.10'); eq(largest([], K, K, 0, -1, 0, 'centre', [bad]), 'Margin', '4.10'); eq(largest([], K, K, 0, 0, 0, 'centre', [(0, 0, 1, 1, [[1, 2], [10 ** 15 + 1]])]), 'Map', '4.10')

W = [('12_100', [[box(0, 0, 10, 10)]]), ('12_101', [[box(10, 0, 20, 10)]])]
B = [[[box(*c)]] for c in ((8, 4, 12, 6), (2, 2, 3, 3), (4, 10, 6, 12), (20, 10, 22, 12), (30, 0, 31, 1))]
eq([r[0] for r in names(B, W, M, 'touch')], ['12_100_12_101_0', '12_100_1', '12_100_2', '12_101_3', '_4'], '5 touch'); eq([r[0] for r in names(B, W, M, 'area')], ['12_100_12_101_0', '12_100_1', '_2', '_3', '_4'], '5 area')
sq10 = [[box(0, 0, 10, 10)]]; V = [(t, sq10) for t in ('Tara', 'Asha', 'Asha', M, 'Do"b')]
eq(names([B[1]], [], V, 'touch')[0][2:], (5, 1, 3, 'Asha, Do"b, Tara', '["Asha","Do\\"b","Tara"]'), '5.6')
eq(names([B[1]], [], V[3:4], 'touch')[0][2:], (1, 1, 0, M, '[]'), '5.7'); eq(names([B[1]], [], [], 'touch')[0][2:], (0, 0, 0, M, '[]'), '5.7'); eq(names([B[1]], [], M, 'touch')[0][2:], (M,) * 5, '5.7')
b = [[box(4, 4, 5, 5)]]; h = lambda *c: [('A', [[box(0, 0, 10, 10), box(*c)]])]
for t, w in (('touch', (0, 1)), ('area', (0, 0))): eq((names([b], [], h(3, 3, 6, 6), t)[0][2], names([b], [], h(4, 4, 5, 5), t)[0][2]), w, '5.8')
eq([names([[[ring((10, 5))]]], W, M, t)[0][1] for t in ('touch', 'area')], [2, 0], '5.9'); eq(names([[[far]]], [(M, [])], M, 'touch'), 'Corner', '5.10')

BB = [([[q(0, 0, 10, 10)]], 100, []), ([[q(60, 0, 100, 50)]], 2000, [])]
P = lambda x, s, f=(), y=5: (round(x * m), y * m, K, K, s, list(f))
def cen(pts, noarea='zero', keep='closest', reach=90_000): return census(BB, pts, reach, noarea, keep, [], [])[:2]
eq(cen([P(100, 1050), P(100, 1051)])[0], [1, 2], '6.1'); eq(cen([P(100.001, 1050), P(200, 5)])[0], [2, 0], '6.2')
eq((cen([P(30, M), P(150, M)])[0], cen([P(30, M), P(150, M)], 'only')[0]), ([1, 2], [0, 2]), '6.3')
eq((cen([P(30, 3000), P(30, 1900)]), cen([P(30, 3000), P(30, 1900)], keep='first')), (([2, 2], [0, 2]), ([2, 2], [0, 1])), '6.4'); eq(cen([P(30, 2100), P(30, 1900)])[1], [0, 1], '6.5')
eq((cen([P(150, M), P(150, 9000)], 'only')[1], cen([P(150, M), P(150, 9000)])[1]), ([0, 2], [0, 1]), '6.6')
T = [(BB[0][0], 100, ['Hire', '2']), (BB[1][0], 2000, ['Kere', '3'])]
for v, w in ((M, '3'), ('5', '5')): eq(census(T, [P(150, 9000, (v, '77', 'Asha'))], 90_000, 'only', 'closest', ['name', 'depth'], ['depth', 'uid', 'owner'])[2:], (['name', 'depth', 'owner'], [['Hire', '2', M], ['Kere', w, 'Asha']]), '6.7')
eq(census([], [(0, 0, 0, K, 1, [])], -1, 'zero', 'first', [], []), 'Reach', '6.8'); eq(census([], [(0, 0, K, K, -1, [1, 2])], 0, 'zero', 'first', [], ['depth', 'depth']), 'Area', '6.8')

s2 = lambda x, y=0: [[box(x, y, x + 2, y + 2)]]
bo, po = [s2(0), s2(3), s2(10)], [s2(1, 1), s2(2, 1), s2(20)]; L = lambda r: ([(a, b) for a, b, _ in r[0]], r[1])
eq(L(ponds(bo, po, 'touch', 'groups')), ([([1, 2], [1, 2]), ([3], []), ([], [3])], []), '7.1'); eq(L(ponds(bo, po, 'touch', 'each')), ([([1], [1, 2]), ([2], [1, 2]), ([3], []), ([], [3])], [1, 2]), '7.2')
for j in ('groups', 'each'): eq(L(ponds(bo, po, 'area', j)), ([([1], [1]), ([2], [2]), ([3], []), ([], [3])], []), '7.3')
eq(fix(ponds(bo, po, 'area', 'each')[0][0][2], 'odd')['area'], 7 * H, '7.4'); eq((L(ponds([], po, 'area', 'groups')), L(ponds(bo, [], 'area', 'groups')), ponds([], [], 'area', 'each')), (([([], [i]) for i in (1, 2, 3)], []), ([([i], []) for i in (1, 2, 3)], []), ([], [])), '7.5')
eq(L(ponds([s2(0), s2(0)], [], 'touch', 'groups')), ([([1], []), ([2], [])], []), '7.6'); eq(L(ponds([s2(6), s2(0), s2(3)], [s2(1.5), s2(4.5)], 'area', 'groups')), ([([1, 2, 3], [1, 2])], []), '7.7')
print(n, 'checks of rule 1, no difference')
