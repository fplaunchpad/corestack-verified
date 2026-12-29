"""The examples of rule 8, each with the answer that stands there. Prints nothing but the number of examples when all agree."""
import pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
import rule as r
M = None; n = bad = 0
def ok(name, got, want):
    global n, bad; n += 1
    if got != want: bad += 1; print('DIFFERENT', name, 'rule.md:', want, 'program:', got)
def refused(f, *a, **k):
    try: return f(*a, **k)
    except r.Refused as e: return str(e)
F = lambda rows, **k: refused(r.fill, rows, **k)
def cells(rows, **k): v, w = F(rows, **k); return sum(v, []), sum(w, [])
# 2. the raster
ok(1, cells([[0, M, 9]]), ([0, 5, 9], [0, 1, 0])); ok('1a', cells([[0, M, 9]], a=10)[0][1], 45); ok('1b', cells([[0, M, 8]])[0][1], 4)
ok(2, cells([[0, M, M, 9]]), ([0, 3, 6, 9], [0, 1, 1, 0])); ok('2b', cells([[-9, M, M, 9]], low=-20)[0], [-9, -3, 3, 9])
ok(3, cells([[5, -1, 7]]), ([5, 6, 7], [0, 1, 0])); ok('3b', cells([[5, -1, 7]], low=-1)[0], [5, -1, 7]); ok('3c', cells([[5, 0, 7]])[0], [5, 0, 7])
sq = [[7] + [M] * 4] + [[M] * 5 for _ in range(4)]; v, w = F(sq); ok(4, (v[4][4], w[4][4], sum(q.count(7) for q in v), v[3][4]), (M, 2, 24, 7)); ok('4b', F(sq, reach=6)[0][4][4], 7)
ok(5, cells([[5] + [M] * 6 + [9]], reach=3)[0], [5, 5, 5, 5, 9, 9, 9, 9]); ok('5b', cells([[5] + [M] * 7 + [9]], reach=3), ([5, 5, 5, 5, M, 9, 9, 9, 9], [0, 1, 1, 1, 2, 1, 1, 1, 0]))
two = [[M, M], [90, M]]; ok(6, F([[0, M], [M, M], [M, 90]], a=1000)[0][1][0], 37279); ok('6b', F([[M, 0], [M, M], [90, M]], a=1000)[0][1][1], 37279)
tie = [[M, 10], [40, M]]
for t, a in (('mean', 25), ('column', 10), ('row', 40)): ok(f'7 {t}', F(tie, tie=t)[0][1][1], a)
far = [[M, 10, M], [40, M, M], [M, M, M]]
for t, a in (('mean', 25), ('column', 10), ('row', 40)): ok(f'7b {t}', F(far, tie=t)[0][2][2], a)
ok(8, F([[40, 10, M], [M, M, M], [M, M, 70]], a=1000)[0][1][1], 34853); ok('8b', F([[M, 10, 40], [M, M, M], [70, M, M]], a=1000)[0][1][1], 36360)
ok(9, cells([[M, M]]), ([M, M], [2, 2])); ok('9b', cells([[4]]), ([4], [0]))
ok(10, cells([[-3, M, 0]], low=-3)[0], [-3, -1, 0]); ok('10b', cells([[3, M, 0]], a=1, b=3)[0], [1, 1, 0])
for name, args, k in (('Size', [], {}), ('Size', [[]], {}), ('Reach', [[1]], {'reach': 0}), ('Reach', [[1]], {'reach': 10001}), ('Reach', [[10**15 + 1]], {'reach': 0}), ('Low', [[10**15 + 1]], {'low': 10**15 + 1}), ('Value', [[10**15 + 1]], {}), ('Scale', [[1]], {'b': 0})): ok('11 ' + name, F(args, **k), name)
# 3. the forest
scene = (1000, 1000, 2000, 1000, 3000, 2000, 1000, 40000); T = 10**12; H = 3600000; place = (0, 4, 0, 4, 2, 2); G = 10**9; L = 10**6
def day(q=(290, 300, 310, 320), t=T): return (t, [[0] * 4 for _ in range(16)] + [[v if v is M else v * G for v in q]])
def cut(f, limit, low, high): return [(f, limit, 1, 2), (low * L,), (high * L,)]
A = cut(2, G // 2, 30, 50); B = cut(8, 285720800000, 20, 40); base = dict(scene=scene, time=T, images=[day()], place=place, zones=[7], forests=[(7, [A, B])], a=1, b=10**4)
def ask(**k): return refused(r.forest, **{**base, **k})
one = lambda t: [(7, [t])]
ok(12, ask(), (2500, 0, 7)); ok('12b', ask(forests=[(7, [cut(2, G // 2 - 1, 30, 50), B])]), (3500, 0, 7)); ok('12c', ask(forests=[(7, [A, cut(8, 285720799999, 20, 40)])]), (3500, 0, 7))
for f, v in ((1, 200000000), (3, -200000000), (5, -200000000), (6, 500000000)): ok(f'13 {f}', (ask(forests=one(cut(f, v, 1, 2))), ask(forests=one(cut(f, v - 1, 1, 2)))), ((100, 0, 7), (200, 0, 7)))
ok('13 savi', [ask(forests=one(cut(4, v, 1, 2)))[0] for v in (749906261, 749906262)], [200, 100]); ok('13 albedo', [ask(forests=one(cut(7, v, 1, 2)))[0] for v in (1508840551181, 1508840551182)], [200, 100])
s = list(scene); s[3], s[4] = 21, 10; ok('14 msavi', [ask(scene=tuple(s), forests=one(cut(0, v, 1, 2)))[0] for v in (-G - 1, -G)], [200, 100])
s[3] = 10; ok('14b', [ask(scene=tuple(s), forests=one(cut(0, v, 1, 2)))[0] for v in (-1, 0)], [200, 100]); s[3] = 0; ok('14c', [ask(scene=tuple(s), forests=one(cut(0, v, 1, 2)))[0] for v in (G - 1, G)], [200, 100])
s[3] = s[4] = 0; ok('14d', [ask(scene=tuple(s), forests=one(cut(2, v, 1, 2)))[0] for v in (-1, 0)], [200, 100])
air = lambda v: one(cut(25, v * G, 1, 2)); ok(15, [ask(forests=air(v))[0] for v in (304, 305)], [200, 100]); ok('15b', [ask(forests=air(v), place=(0, 4, 0, 4, 1, 0))[0] for v in (292, 293)], [200, 100])
ok(16, [ask(forests=air(v), images=[day((300,) * 4, T - 12 * H), day((310,) * 4, T), day((900,) * 4, T + 12 * H)])[0] for v in (304, 305)], [200, 100])
ok('16b', ask(images=[day(t=T - 12 * H - 1), day(t=T + 12 * H)]), (M, 4, 7))
hole = [day((M, 300, 310, 320))]; ok(17, (ask(images=hole), ask(images=hole, short='leave', forests=air(310)), ask(images=hole, place=(0, 4, 0, 4, 4, 1))), ((M, 5, 7), (100, 0, 7), (2500, 0, 7)))
ok('17b', ask(images=[day((M,) * 4)], short='leave'), (M, 5, 7)); ok('17c', [ask(forests=air(v), images=[day((M, 300, 300, 300), T - H), day((308, 300, 300, 300))])[0] for v in (301, 302)], [200, 100])
ok(18, (ask(zones=[7, 4], forests=[(4, [B]), (7, [A])]), ask(zones=[4, 7], forests=[(4, [B]), (7, [A])]), ask(zones=[1, 7]), ask(zones=[])), ((3000, 0, 7), (2000, 0, 4), (M, 2, 1), (M, 1, M)))
ok('18b', (ask(scene=(M,) + scene[1:], zones=[1]), ask(scene=(M,) + scene[1:], images=[])), ((M, 2, 1), (M, 3, 7)))
ok(19, (ask(forests=one([(25 * 10**5,)]), b=10**6)[0], ask(forests=one([(-25 * 10**5,)]), b=10**6)[0], ask(forests=one([(10**9,)]), b=1)[0], ask(forests=[(7, [[(1,)], [(2,)]])], b=1)[0]), (3, -2, 10**9, 2))
for name, k in (('Size', dict(images=[day(t=i) for i in range(101)])), ('Scene', dict(scene=(65536,) + scene[1:])), ('Time', dict(images=[day(), day()])), ('Weather', dict(images=[day((2 * 10**9, 0, 0, 0))])), ('Place', dict(place=(0, 0, 0, 4, 0, 0))), ('Zone', dict(zones=[7, 7])), ('Tree', dict(forests=one([(26, 0, 1, 2), (1,), (1,)]))), ('Tree', dict(forests=one([(2, 0, 0, 1), (1,)]))), ('Scale', dict(b=0))): ok('20 ' + name, ask(**k), name)
# 5. the index
def years(jan, first=2001): return [v * 1000 if m == 0 else 0 for y in range(len(jan)) for v in [jan[y]] for m in range(12)][:12 * len(jan) - 6]
def S(jan, ref=(2001, 2100), **k): return refused(r.spei, years(jan), 2001, ref, **k)
a = S([1, 2, 3, 4, 5, 3], (2001, 2005)); ok(21, [a[0][12 * i] for i in range(5)], [(-118, 0, 0, 5), (-62, 0, 0, 5), (0, 0, 0, 5), (62, 0, 0, 5), (118, 0, 0, 5)]); ok('21b', (a[0][1], len(a[0]), len(a[1]), len(a[2])), ((M, 3, 0, 5), 60, 20, 5))
ok('21c', [a[1][4 * i] for i in range(5)], [(-118, 0, 0, 5), (-62, 0, 0, 5), (0, 0, 0, 5), (62, 0, 0, 5), (118, 0, 0, 5)]); ok('21d', a[2], [(-107, 0, 0, 4), (-37, 0, 0, 4), (37, 0, 0, 4), (107, 0, 0, 4), (-37, 0, 0, 4)])
b = S([0, 0, 1, 5, -1, 0], (2001, 2004)); ok(22, [b[0][12 * i] for i in range(5)], [(-54, 0, 0, 4)] * 2 + [(71, 0, 0, 4), (170, 0, 0, 4), (-800, 0, 1, 4)])
ok('22b', [S([0, 0, -1, -5, 1, 0], (2001, 2004))[0][12 * i][:3] for i in range(5)], [(54, 0, 0)] * 2 + [(-71, 0, 0), (-170, 0, 0), (800, 0, 1)]); ok('22c', [S([0, 0, 1, 5, -1, 0], (2001, 2004), far=150)[0][12 * i][:3] for i in (3, 4)], [(150, 0, 1), (-150, 0, 1)])
ok(23, [S([0, 0, 0, 7, 0, 0], (2001, 2004))[0][0], S([0, 7, 7, 7, 0, 0], (2001, 2004))[0][0], S([0, 0, 1, 5, 2, 2], (2001, 2003))[0][0], S([4, 4, 4, 4, 9, 2], (2001, 2004))[0][48]], [(M, 4, 0, 4), (M, 4, 0, 4), (M, 2, 0, 3), (M, 3, 0, 4)])
v = years([1, 2, 3, 4, 5, 3]); v[12] = M; c = r.spei(v, 2001, (2001, 2005)); ok(24, (c[0][12], c[0][0][3], c[1][4], c[2][0][:2], c[2][1][:2]), ((M, 1, 0, 4), 4, (M, 1, 0, 4), (M, 1), (M, 2)))
ok(25, [S([1, 2, 3, 4, 5, 3], (2001, 2005), a=1, far=f)[0][12 * i] for f, i in ((8, 4), (8, 3), (1, 4))], [(1, 0, 0, 5)] * 3); ok('25b', S([1, 2, 3, 4, 5, 3], (2050, 2060))[0][0], (M, 2, 0, 0))
for name, args, k in (('Size', ([0] * 24, 2001, (2001, 2005)), {}), ('Size', ([0] * 6, 2001, (2001, 2005)), {}), ('Year', (years([1, 2]), 0, (2001, 2005)), {}), ('Year', (years([1, 2]), 2001, (2005, 2001)), {}), ('Balance', ([10**9 + 1] + [0] * 17, 2001, (2001, 2005)), {}), ('Least', (years([1, 2]), 2001, (2001, 2005)), {'least': 3}), ('Scale', (years([1, 2]), 2001, (2001, 2005)), {'b': 0}), ('Far', (years([1, 2]), 2001, (2001, 2005)), {'far': 801})): ok('26 ' + name, refused(r.spei, *args, **k), name)
print(n, 'examples,', bad, 'different')
