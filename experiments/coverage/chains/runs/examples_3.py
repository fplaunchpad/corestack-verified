"""The worked examples of rule_3.md. The answers were worked out by hand from the words and are compared with rule_3.py.
The numbers K(1349), K(1350), kx and ky at 13.5 degrees are those of the tables in the rules that are named."""
from math import floor
from rule_3 import *
from rule_3 import rings as joined
n = bad = 0
def eq(name, got, want):
    global n, bad; n += 1
    if got != want: bad += 1; print(name, 'gives', got, 'and not', want)
def no(name, why, f, *a):
    try: eq(name, f(*a), why)
    except Refused as e: eq(name, str(e), why)
D = DEG; k = known; m = gone; at = lambda x, y: (int(Q(str(x)) * D), int(Q(str(y)) * D)); part = lambda w, s, e, n: [[at(w, s), at(e, s), at(e, n), at(w, n)]]; box = lambda *b: [part(*b)]
line = [[[at(0, 0), at(1, 0)]]]; ps = lambda *v: [p if p == M else at(*p) for p in v]

# 2, entry 295
o = box(0, 0, 10, 10) + box(10, 0, 20, 10); s2 = lambda o, p, a='single': [v if not r else f'M{r}' for v, r in sides(o, p, a)['sides']]
eight = ps((12, 7), (12, 3), (8, 3), (8, 7), (10, 9), (12, 5), (10, 5), M); eq('2.1', s2(o, eight), [2, 4, 6, 8, 1, 3, 0, 'M4']); eq('2.1 centre', s2(o, eight, 'centre'), [2, 4, 6, 8, 0, 0, 0, 'M4']); eq('2.1 at', sides(o, [], 'single')['centre'], k((10**10, 5 * 10**9)))
tri = [[[at(0, 0), at(1, 0), at(0, 1)]]]; p = at('0.3333333332', '0.5'); eq('2.2', (s2(tri, [p]), sides(tri, [], 'single')['centre'], p[0] > 333333333 * 10**6), ([8], k((333333333, 333333333)), True))
eq('2.3', (s2(line, ps((5, 5), M)), sides(line, [], 'single')['centre']), (['M5', 'M5'], m(5))); eq('2.4', s2(box(0, 0, 10, 10) + box(5, 0, 11, 10), ps((6, 7))), [8]); eq('2.5', s2(box(0, 0, 10, 10) + box(20, 0, 30, 20), ps((15, 15))), [8])
eq('2.6', s2(o, [M] * 9999 + ps((12, 7))), ['M4'] * 9999 + [2]); eq('2.7', s2(o[:1], ps((8, 7))), [2])

# 3, entry 309
b = box(78, '13.495', '78.01', '13.505'); s3 = lambda o, st=M, a='drawn': (lambda r: (r['k'], r['perimeter'], r['area']))(compact(o, st, a)); P = 2 * (1_082_634_750 + 1_106_348_130)
eq('3.1', (s3(b), compact(b, M, 'drawn')['exact'], 5 * (1_197_795_383 + 1_197_746_466)), ((k(113), 4_377_966, 11_977_709_245), P, 11_977_709_245))
eq('3.2', [s3(b, v, 'stored')[0] for v in (12_051_186_634, 12_051_186_635, 0, M, 10**14)], [k(113), k(112), m(5), m(4), k(1)])
two = [part(78, '13.495', '78.005', '13.505'), part('78.005', '13.495', '78.01', '13.505')]; eq('3.3', s3(two), (k(170), 6_590_662, 11_977_709_245)); hole = [part(78, '13.495', '78.01', '13.505') + part('78.004', '13.498', '78.006', '13.502')]; eq('3.4', s3(hole), (k(153), 5_696_098, 11_019_492_505))
stair = [[[at(78, '13.495')] + [at(f'{78 + (10 - i) / 1000:.3f}', f'{13.495 + (i + j) / 1000:.3f}') for i in range(10) for j in (0, 1)] + [at(78, '13.505')]]]; eq('3.5', (s3(stair), len(stair[0][0])), ((k(152), 4_377_979, 6_587_801_231), 22)); eq('3.5 slope', s3([[[at(78, '13.495'), at('78.01', '13.495'), at(78, '13.505')]]]), (k(136), 3_736_931, 5_988_915_769))
no('3.6', 'Centre', s3, line)

# 4, entry 296
K50 = 1_197_746_466; W = 5 * 10**12; H = 10**8; o = box(78, 13.5, 78.01, 13.51); L = [box('78.009', 13.5, '78.011', 13.51), box(78.01, 13.51, 78.02, 13.52), box('78.0042', 13.5, '78.0052', 13.51)]
s4 = lambda w=0, c=16, order='area', least=H, top=5, unit=10**7, o=o, L=L, li=[], p=[]: named(o, L, li, p, w, c, order, least, top, unit); g = lambda *a, **q: (lambda r: (r['chosen'], r['large'], r['cut'], r['areas']))(s4(*a, **q))
eq('4.1', g(), ([(1, K50, 120), (3, K50, 120)], 2, 0, [K50, 0, K50])); eq('4.1 one', g(top=1), ([(1, K50, 120)], 2, 1, [K50, 0, K50])); eq('4.1 list', g(order='list', top=1), ([(1, K50, 120)], 2, 0, [K50, 0, K50]))
eq('4.2', g(W, 1)[3], [2 * K50, 1_497_121_891, K50]); eq('4.2 K', ground(box(78.01, 13.51, 78.02, 13.52)) * Q(25, 2) / 100, s4(W, 1)['exact'][1]); eq('4.2 16', (g(W)[3], [a for a, *_ in g(W)[0]]), ([2 * K50, 2_347_431_776, K50], [1, 2, 3]))
eq('4.3', g(o=[*o, *box(78.03, 13.5, 78.04, 13.51)], L=[box('78.004', 13.5, '78.036', 13.51)])[3], [12 * K50])
wide = lambda u: [[[(78 * D, 27 * D // 2), (78 * D + u, 27 * D // 2), (78 * D + u, 1351 * D // 100), (78 * D, 1351 * D // 100)]]]; u = 83_490_123_192; eq('4.4', g(L=[wide(u), wide(u + 1)]), ([(2, H, 10)], 1, 0, [H, H])); eq('4.4 exact', [s4(L=[wide(u + i)])['exact'][0] >= H for i in (0, 1)], [False, True])
q = [at(78, 13.505), at(78.01, 13.505), at(78.015, 13.505), (78_015 * D // 1000 + 1, 13_505 * D // 1000), at('78.0135', '13.5135'), M]; t = lambda **v: [x if not r else f'M{r}' for x, r in s4(p=q, **v)['points']]; eq('4.5', (t(), t(w=W), t(w=W, c=1)), ([1, 0, 0, 0, 0, 'M4'], [1, 1, 1, 0, 1, 'M4'], [1, 1, 1, 0, 0, 'M4']))
li = [[[at(77.99, 13.505), at(78.02, 13.505)]], [[at(78.01, 13.5), at(78.01, 13.51)]], [[at(78.012, 13.5), at(78.012, 13.51)], [at(77, 13)]], [[at(78.015, 13.505), at(78.02, 13.505)]]]; eq('4.6', (s4(li=li)['lines'], s4(w=W, li=li)['lines']), ([1, 0, 0, 0], [1, 1, 1, 0]))
eq('4.7', g(L=[L[1]] * 9_999 + [L[0]])[:3], ([(10_000, K50, 120)], 1, 0)); eq('4.8', g(o=[], L=L, w=W)[0], []); eq('4.8 none', g(L=[]), ([], 0, 0, [])); eq('4.9', stamp(W, 2), hull([(5 * 10**12, 0), (3 * 10**12, 4 * 10**12), (0, 5 * 10**12), (-4 * 10**12, 3 * 10**12), (-5 * 10**12, 0), (-3 * 10**12, -4 * 10**12), (0, -5 * 10**12), (4 * 10**12, -3 * 10**12)]))

# 5, entry 315. Amounts are in millionths of a hectare, a week or a percent, but for works, which are counted
B, NL = m(4), m(2); X = 10**6; r5 = lambda *v: [x if isinstance(x, tuple) else k(x) for x in v]; h = lambda *v: [x if isinstance(x, tuple) else k(x * X) for x in v]
FIG = [('name', 0, 'skip', 'groundwater'), ('trend', 0, 'skip', None), ('years', [1, 2], 'skip', 5 * X), ('mean', 3, 'skip', None), ('part', [4, 5], 'skip', None), ('trend', 5, 'skip', None), ('total', [6, 7], 'strict', None), ('total', [8], 'strict', None), ('total', [9], 'strict', None), ('there', 10, 'skip', None), ('village', 0, 'skip', None), ('village', 1, 'skip', None), ('total', [11], 'skip', None)]
TAB = [(1, [(0, '!=', 0), (1, '=', -1)]), (1, [(2, '>=', 2), (3, '>=', 2 * X)]), (1, [(4, '<', Q(3, 10)), (5, '=', -1)]), (1, [(6, '>', 30 * X), (7, '>', 30 * X)]), (1, [(8, '>', 50 * X)]), (1, [(9, '=', 1)]), (0, [(10, '>', 17 * X), (11, '>', 33 * X)]), (0, [(12, '<', 100)])]
w1 = [h(5, 4, 3, 2, 1), h(3, 5, 0, 0, 0), h(2, 0, 0, 0, 0), h(2, 2, 2, 2, 2), h(1495, 1196, 897, 598, 299), h(5000, 4000, 3000, 2000, 1000), h(15), h(16), h(30), h(51), [NL], r5(60, 39)]
w2 = [h(5, B, 3, B, 1), h(9, B, B, B, B), h(0, 0, 0, 0, 0), h(3, B, B, B, B), h(0, B, B, B, B), h(0, B, B, B, B), h(B), h(16), h(31), h(B), [B], r5(B, B)]
w3 = [[NL] * len(c) for c in w1]; LISTS = [(1, [11, 12]), (2, M)]; V = [[(11, 10 * X), (12, 18 * X)], [(11, 34 * X), (12, 5 * X)]]
def s5(ws, names, unknown='open', lists=LISTS, V=V, fig=FIG, tab=TAB): r = engine(len(ws), [[w[c] for w in ws] for c in range(len(ws[0]))] if ws else [[]] * 12, [names], lists, V, fig, tab, unknown); return [[v if not q else f'M{q}' for v, q in s] for s in r['states']], r['hold'], r['intensity'], r['patterns']
N = [k('Critical'), k('No Data'), NL]; r = s5([w1, w2, w3], N)
eq('5.1', r[0], [[1, 1, 1, 0, 1, 0, 1, 1], ['M4', 0, 'M5', 'M4', 'M4', 1, 'M4', 'M4'], ['M2'] * 5 + [0, 'M2', 'M2']]); eq('5.1 hold', r[1], [[2, 2, 2, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 1, 0, 0], [0] * 8]); eq('5.1 number', (r[2], r[3]), ([(4, 0), (1, 4), (0, 5)], [(1, 2), (1, 1), (1, 2), (0, 2), (1, 2), (1, 0), (1, 2), (1, 2)]))
r = s5([w1, w2, w3], N, 'fails'); eq('5.2', (r[0][1:], r[2], r[3]), ([[0] * 5 + [1, 0, 0], [0] * 8], [(4, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)]))
r = s5([w1] + [w3] * 999, [N[0]] + [NL] * 999, lists=LISTS[:1]); eq('5.3', (r[2][0], r[2][999], r[3][0], r[3][5]), ((4, 0), (0, 5), (1, 999), (0, 0)))
one_ = lambda col, fig, t, unknown='open', lists=None, V=[]: (lambda r: (r['states'][0][0], r['facts'][0][0]))(engine(1, [[c] for c in col], [], lists, V, [fig], [(1, [(0, *t)])], unknown))
eq('5.4', [one_([h(*c[0]), h(*c[1])], ('part', [0, 1], 'skip', None), ('<', Q(3, 10)))[0] for c in (([3], [10]), ([2999999, 0], [10**7, 0]), ([1, 2], [10, 5]))], [k(0), k(1), k(1)]); eq('5.4 pooled', Q(3, 15) < Q(3, 10), True)
long_ = lambda v: [(j, M) for j in range(1, 5000) if j != 4321] + [(4321, v * X)]; f = ('village', 0, 'skip', None); every_ = [(1, list(range(1, 5001)))]; eq('5.5', [one_([], f, ('>', 17 * X), q, every_, [long_(v)])[0] for v, q in ((18, 'open'), (17, 'open'), (17, 'fails'))], [k(1), m(4), k(0)])
eq('5.6', [one_([h(*[B] * 48, 1, B, 3, *[B] * 49)], ('mean', 0, g_, None), ('>=', 2 * X)) for g_ in ('skip', 'strict')], [(k(1), k(2 * X)), (m(4), m(4))]); eq('5.7', [one_([[c]], ('there', 0, 'skip', None), ('=', 1))[0] for c in (k(0), B, m(3), NL, m(1), m(5))], [k(1), k(1), k(1), k(0), m(1), m(5)])
eq('5.8', [one_([h(3, 5, B, 4), h(2, B, 9, 0)], ('years', [0, 1], g_, 5 * X), ('>=', 1)) for g_ in ('skip', 'strict')], [(k(1), k(1)), (m(4), m(4))]); eq('5.9', one_([h(4, 3, 2, 1)], ('trend', 0, 'skip', None), ('=', -1))[0], m(5))
eq('5.10', [one_([], f, ('>', 17 * X), 'open', l, [[(11, 18 * X)]])[0] for l in ([(1, [])], [(1, [0])], [(1, [12, 11])], [(1, [12])], None, [])], [k(0), k(0), k(1), m(2), m(1), m(2)]); eq('5.11', s5([], []), ([], [], [], [(0, 0)] * 8))
fail2 = s5([w1], [k('Not Accessed')])[0][0][0]; eq('5.12', (fail2, s5([w1], [k('safe')])[0][0][0], s5([w1], [k('Saline')])[0][0][0]), (1, 0, 'M5'))

# 6, entry 335. Corners as small numbers, in units
S = lambda *c: [[list(c)]]; e6 = lambda o, f='odd': repair([o], f)['edges'][0]; sq = S((0, 0), (2, 0), (2, 2), (0, 2)); E4 = [((0, 0), (2, 0)), ((2, 0), (2, 2)), ((0, 2), (0, 0)), ((2, 2), (0, 2))]
eq('6.1', [e6(o) for o in (sq, S((0, 2), (2, 2), (2, 0), (0, 0)), S((0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (0, 2), (0, 0)))], [E4] * 3); fig8 = S((0, 0), (1, 2), (1, 0), (0, 1)); c = (Q(1, 3), Q(2, 3))
east = [((1, 0), (1, 2)), (c, (1, 0)), ((1, 2), c)]; west = [((0, 0), c), (c, (0, 1)), ((0, 1), (0, 0))]; eq('6.2', [sorted(e6(fig8, f)) for f in ('odd', 'round', 'side')], [sorted(east + west), sorted(east + west), sorted(east)]); eq('6.2 rings', sorted(map(len, joined(e6(fig8)))), [3, 3])
eq('6.3', e6([[[(0, 0), (2, 0), (2, 2), (0, 2)]], [[(2, 0), (4, 0), (4, 2), (2, 2)]]]), [((0, 0), (4, 0)), ((4, 0), (4, 2)), ((0, 2), (0, 0)), ((4, 2), (0, 2))]); t = e6([[[(0, 0), (1, 0), (1, 1), (0, 1)]], [[(1, 1), (2, 1), (2, 2), (1, 2)]]]); eq('6.4', (len(t), sorted(map(len, joined(t)))), (8, [4, 4]))
track = S((0, 0), (4, 0), (4, 4), (1, 4), (1, 1), (3, 1), (3, 3), (0, 3)); eq('6.5', [(len(e6(track, f)), sorted(map(len, joined(e6(track, f))))) for f in ('odd', 'side')], [(10, [4, 6]), (6, [6])]); eq('6.6', (repair([M] * 999 + [sq, S((0, 0), (2, 2)), [], S((0, 0), (2, 0), (0, 0), (2, 0))], 'odd')['reason']), [1] * 999 + [0, 2, 2, 2])
eq('6.7', e6(S(*[(i, 0) for i in range(30)], *[(30, i) for i in range(31)], (0, 30))), [((0, 0), (30, 0)), ((30, 0), (30, 30)), ((0, 30), (0, 0)), ((30, 30), (0, 30))]); eq('6.8', e6(S((0, 0), (2, 0), (2, 2), (2, 3), (2, 2), (0, 2))), E4); eq('6.9', len(e6([[[(0, 0), (4, 0), (4, 4), (0, 4)], [(1, 1), (2, 1), (2, 2), (1, 2)]]])), 8)

# 7, refusals
far = at(0, '60.001'); no('7.1', 'Argument', sides, [[[far]]], [], 'north'); no('7.2', 'Range', sides, [[[far]]], [], 'single'); no('7.3', 'Range', sides, line, [far], 'single'); no('7.4', 'Range', compact, line, 10**14 + 1, 'drawn'); no('7.5', 'Argument', s4, 10**13 + 1); no('7.6', 'Argument', lambda: s4(least=0)); no('7.7', 'Range', lambda: s4(o=box(78, 59.999, 78.01, 60), L=[], w=W)); eq('7.7 none', s4(o=box(78, 59.999, 78.01, 60), L=[])['large'], 0)
no('7.8', 'Argument', lambda: s5([w1], N[:1], fig=[('trend', 12, 'skip', None)], tab=[])); no('7.9', 'Argument', lambda: s5([w1], N[:1], fig=[('part', [3, 6], 'skip', None)], tab=[])); no('7.10', 'Size', lambda: s5([w1], N[:1], tab=[(1, [])])); no('7.11', 'Range', lambda: one_([h(1), h(-1)], ('part', [0, 1], 'skip', None), ('<', 1))); no('7.12', 'Argument', repair, [[[[far]]]], 'even'); no('7.13', 'Range', repair, [[[[far]]]], 'odd')
no('7.14', 'Range', lambda: s5([w1], N[:1], V=[[(0, 5)], None])); no('7.15', 'Argument', lambda: one_([h(1)], ('mean', 0, 'skip', None), ('~', 1)))
print(n, 'checks,', bad, 'differ')
