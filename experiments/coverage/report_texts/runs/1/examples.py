"""The worked examples of rule_1.md against rule.py. Each expected answer was worked out from the words. Not verified."""
from fractions import Fraction as Q
from rule import *
bad = 0
def eq(name, got, want):
    global bad
    ok = got == want; bad += not ok
    print(name, 'ok' if ok else f'GOT {got} WANT {want}')
def refused(name, f, *a, **k):
    try: f(*a, **k); eq(name, 'accepted', 'refused')
    except Refused as e: eq(name, str(e), k0[name])
k0 = {}
m = gone
def V(x, op='>', lim=5, q=(1, 2), e='at_least', g='skip', **k):
    r = vote(x, op, lim, q, e, g, **k); return tuple(v if not w else f'M{w}' for v, w in r.values())
eq('3.1', V([4, 5, 6]), (3, 3, 1, 333333, 0)); eq('3.1b', V([4, 5, 6], '>='), (3, 3, 2, 666667, 1))
eq('3.2', [V([1] * c + [0] * (5 - c), '=', 1, (2, 5), e)[4] for e in ('at_least', 'above') for c in (1, 2, 3)], [0, 1, 1, 0, 0, 1])
eq('3.3', [V([6, m(4), 4], g=g) for g in ('strict', 'skip')], [(3, 2, 1, 'M4', 'M4'), (3, 2, 1, 500000, 1)])
eq('3.4', [V([m(2), m(4)], g=g) for g in ('strict', 'skip')], [(2, 0, 0, 'M2', 'M2')] * 2)
eq('3.5', [V([]), V([], absent=True)], [(0, 0, 0, 'M5', 'M5'), ('M1',) * 5])
eq('3.6', V([-1, 0, m(5), -1], '=', -1), (4, 3, 2, 666667, 1))
eq('3.7', [V([0], q=(0, 1), e=e)[4] for e in ('at_least', 'above')], [1, 0])
eq('3.8', V([5, 4, 0, 9, m(4), 5, 4, 5], '>=', 5), (8, 7, 4, 571429, 1))

eq('4.1', compact(4_000_000, 10**10), known(113)); eq('4.2', compact(6_283_185, 31_415_926_536), known(100))
lo = next(p for p in range(3_980_000, 4_000_000) if compact(p, 10**10)[0] == 113); print('   first perimeter with 113:', lo)
eq('4.3', [compact(3_988_021, 10**10)[0], compact(3_988_022, 10**10)[0]], [112, 113])
eq('4.4', [compact(0, 5), compact(5, 0), compact(0, 0), compact(m(2), m(4)), compact(m(4), 0), compact(5, m(1))], [known(0), m(5), m(5), m(2), m(4), m(1)])
eq('4.5', compact(1_000_000, 10**10), known(28))

G = 10**9; c = (78 * G, 13 * G)
eq('5.1', [position(*c, x, y, 'single')[0] for x, y in ((c[0] - 1, c[1] + 1), (c[0] + 1, c[1] + 1), (c[0] + 1, c[1] - 1), (c[0] - 1, c[1] - 1))], [8, 2, 4, 6])
eq('5.2', [[position(*c, c[0] + 1, c[1], a)[0], position(*c, c[0], c[1] - 1, a)[0], position(*c, *c, a)[0]] for a in ('single', 'centre')], [[3, 5, 0], [0, 0, 0]])
eq('5.3', position(m(4), 1, m(2), 1, 'centre'), m(4))

A = [300, 100, 99, 300, m(4), 300, 500]
eq('6.1', largest(A, 100, 2), dict(n=7, big=5, missing=1, list=[7, 1], cut=1)); eq('6.2', largest(A, 100, 5), dict(n=7, big=5, missing=1, list=[7, 1, 4, 6, 2], cut=0))
eq('6.3', largest(A, 101, 9)['list'], [7, 1, 4, 6]); eq('6.4', [largest([], 0, 5), largest([], 0, 5, absent=True)], [dict(n=0, big=0, missing=0, list=[], cut=0), 1])
eq('6.5', largest(A, 100, 0), dict(n=7, big=5, missing=1, list=[], cut=0))

X = lambda *v: [x * 10_000 if not isinstance(x, tuple) else x for x in v] + [0] * (5 - len(v))
def T(p, q, on='distance', t=100): return mix(X(*p), X(*q), on, t)[0]
for p, q in (((60, 40), (40, 60)), ((57, 43), (43, 57)), ((58, 42), (43, 57)), ((55, 45), (45, 55)), ((100,), (0, 100))): d = mix(X(*p), X(*q), 'distance', 100)[3]; print('  ', p, q, 'D', round(d, 6), 'distance', round(d.sqrt(), 5))
eq('7.1', [T((57, 43), (43, 57)), T((58, 42), (43, 57)), T((60, 40), (40, 60)), T((60, 40), (40, 60), 'divergence')], [known(0), known(1), known(1), known(0)])
eq('7.2', [T((100,), (0, 100), 'divergence', t) for t in (693, 694)], [known(1), known(0)]); eq('7.3', [T((30, 70), (15, 35), o, 0) for o in ('distance', 'divergence')] + [T((30, 70), (31, 69), 'divergence', 0)], [known(0), known(0), known(1)])
eq('7.4', [mix(X(*v), X(100), 'distance', 100)[1] for v in ((40, 40, 20), (20, 30, 50), (30, 10, 30, 30), (0, 100))], [[known(1), known(2), known(2)], [known(3), known(2), known(1)], [known(1), known(3), known(3)], [known(2), known(1), known(1)]])
eq('7.5', mix(X(50, m(2), m(4)), X(0), 'distance', 100)[:3], (m(2), [m(2)] * 3, [m(5)] * 3)); eq('7.6', mix(X(0), X(100), 'distance', 100)[:3], (m(5), [m(5)] * 3, [known(1), known(2), known(1)]))

def P(p, w, op='>=', lim=20):
    r = parts(p, w, op, lim); f = lambda c: c[0] if not c[1] else f'M{c[1]}'
    return [f(r['sum']), f(r['flag']), f(r['rest']), f(r['over']), [f(x) for x in r['shares']], f(r['sum_share']), f(r['rest_share'])]
eq('8.1', P([10, 20, 5], 60), [35, 1, 25, 0, [166667, 333333, 83333], 583333, 416667])
eq('8.2', P([10, 15], 20), [25, 1, 0, 1, [500000, 750000], 1250000, 0]); eq('8.3', [[P([x], 100, o)[1] for x in (19, 20, 21)] for o in ('>=', '>')], [[0, 1, 1], [0, 0, 1]])
eq('8.4', P([m(4), 5, m(2)], 20), ['M4', 'M4', 'M4', 'M4', ['M4', 250000, 'M2'], 'M4', 'M4']); eq('8.5', P([10, m(4)], m(2)), ['M4', 'M4', 'M4', 'M4', ['M2', 'M4'], 'M4', 'M4'])
eq('8.6', P([10, 15], m(2)), [25, 1, 'M2', 'M2', ['M2', 'M2'], 'M2', 'M2']); eq('8.7', P([0], 0), [0, 0, 0, 0, ['M5'], 'M5', 'M5']); eq('8.8', P([3], 0), [3, 0, 0, 1, ['M5'], 'M5', 'M5'])
eq('8.9', P([1, 1], 3)[4:], [[333333, 333333], 666667, 333333])

E1 = [(3, 2, 1000, 500), (4, 0, 1200, 900), (0, 0, 1300, 800)]
def Y(L, w=5, e='at_least', g='strict', l=200, r='sums', o='percent'): return years(L, w, e, g, l, r, o)
r = Y(E1)
eq('9.1', [r[1]['n'], r[0]['n'], r[1]['a'], r[0]['a'], r['less'], r['flag'], r['percent']], [1, 2, (known(1000), 1), (known(1250), 2), known(250), known(1), known(200000)])
eq('9.2', [Y(E1, l=l)['flag'][0] for l in (249, 250, 251)], [1, 0, 0]); eq('9.3', [r[g]['part'][0][0] for g in (1, 0)] + [Y(E1, r='years')[0]['part'][0][0]], [500000, 680000, 682692])
eq('9.4', [r[1]['drop'][0], r[0]['drop'][0], r['harder']], [known(500000), known(320000), known(1)])
r = Y(E1, e='above'); eq('9.5', [r[1]['n'], r[0]['n'], r[1]['a'], r['less'], r['harder'], r[0]['a'][0]], [0, 3, (m(5), 0), m(5), m(5), known(1167)])
E2 = [(8, 0, 100, 50), (0, 0, 200, 120)]; eq('9.6', [Y(E2, o=o)['harder'][0] for o in ('percent', 'amount')], [1, -1])
E3 = E1 + [(1, m(4), 9, 9)]; eq('9.7', [Y(E3)[1]['a'], Y(E3, g='skip')[1]['a'], Y(E3, g='skip')['unknown'], Y(E3, g='skip')['less']], [(m(4), 1), (known(1000), 1), 1, known(250)])
E4 = [(3, 2, 1000, 500), (4, 0, m(2), 900), (0, 0, 1300, 800)]; eq('9.8', [Y(E4, g=g)[h]['a'] for g in ('strict', 'skip') for h in (1, 0)] + [Y(E4)[0]['b']], [(known(1000), 1), (m(2), 1), (known(1000), 1), (known(1300), 1), (known(850), 2)])
E5 = [(0, 0, 0, 10), (0, 0, 100, 50)]; eq('9.9', [Y(E5, r=x)[0]['part'][0][0] for x in ('sums', 'years')], [600000, 500000]); eq('9.10', [Y([(0, 0, 0, 0)], r=x)[0]['part'][0] for x in ('sums', 'years')], [m(5)] * 2)
eq('9.11', [Y([(0, 0, a, 0), (0, 0, b, 0)])[0]['sign'][0] for a, b in ((-3, 2), (-2, 2), (0, 1))], [-1, 0, 1]); eq('9.12', Y([(0, 0, -3, 0), (0, 0, 2, 0)])[0]['a'][0], known(0))

eq('10.1', [status(b, t, 'own', 'own', 0, 0)[0][0] for b in (1, 0, -1) for t in (1, 0, -1)], list(range(1, 10))); eq('10.2', [status(b, t, 'plus', 'falling', 0, 0)[0][0] for b in (1, 0, -1) for t in (1, 0, -1)], [1, 3, 3, 1, 3, 3, 7, 9, 9])
eq('10.3', status(5, m(5), 'plus', 'falling', 0, 0)[0], m(5)); eq('10.4', [status(1, 1, 'own', 'own', a, s)[1] for a, s in ((1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, m(4)), (0, 3), (0, m(4)), (m(2), m(4)))], [known(1), known(2), known(3), known(4), m(5), m(4), known(0), known(0), m(2)])

TT = [[[30, 40, 50], [30, 20, 0]], [[5, 5, 5], [0, 0, 0]]]
eq('11.1', latest(TT, 1, [[1, 2], [2]], 'nonzero', 'own'), ([(3, known(50)), (2, known(20))], [known(70), known(20)])); eq('11.2', latest(TT, 1, [[1, 2]], 'known', 'own'), ([(3, known(50)), (3, known(0))], [known(50)]))
eq('11.3', latest(TT, 1, [[1, 2]], 'nonzero', 'common'), ([(2, known(40)), (2, known(20))], [known(60)])); eq('11.4', latest(TT, 2, [[1, 2]], 'nonzero', 'own')[0], [(3, known(5)), (2, known(0))])
T2 = [[[30, 40, m(4)], [30, m(4), m(4)]], [[5, 5, m(4)], [3, 6, m(4)]]]; eq('11.5', latest(T2, 1, [[1, 2]], 'known', 'common'), ([(2, known(40)), (2, m(4))], [m(4)]))
eq('11.6', [latest([[[m(1)] * 2]], 1, [[1]], 'known', 'own'), latest([[[m(1), m(4)]]], 1, [[1]], 'known', 'own'), latest([[[0, 0]]], 1, [[1]], 'nonzero', 'own')], [([(0, m(1))], [m(1)]), ([(0, m(5))], [m(5)]), ([(0, m(5))], [m(5)])])

# Figures: 0 class, 1 trend of G, 2 years with drought, 3 mean dry spell, 4 share in rabi, 5 trend of water, 6, 7 lost to farming, 8 trees lost, 9 mines, 10 SC, 11 ST, 12 works
TABLE = [(1, [(0, '!=', 0), (1, '=', -1)]), (1, [(2, '>=', 2), (3, '>=', 2)]), (1, [(4, '<', Q(3, 10)), (5, '=', -1)]), (1, [(6, '>', 30), (7, '>', 30)]), (1, [(8, '>', 50)]), (1, [(9, '>=', 1)]), (0, [(10, '>', 17), (11, '>', 33)]), (0, [(12, '<', 100)])]
F1 = [1, -1, 2, 2, Q(299, 1000), -1, 31, 30, 51, 0, [10, 18], [34, 5], 99]
F2 = [m(4), -1, 1, m(4), Q(3, 10), m(5), m(2), 31, 50, 1, [m(4), 17], [m(4), 34], m(1)]
F3 = [4, -1, 2, m(4), m(5), 0, 31, 31, m(4), m(1), [], m(1), 100]
def E(F, u='open'): s, h, n, o = patterns(TABLE, [F], u)[0]; return [v if not w else f'M{w}' for v, w in s], h, n, o
eq('12.1', E(F1), ([1, 1, 1, 0, 1, 0, 1, 1], [2, 2, 2, 1, 1, 0, 2, 1], 4, 0)); eq('12.2', E(F2), (['M4', 0, 0, 'M2', 0, 1, 'M4', 'M1'], [1, 0, 0, 1, 0, 1, 1, 0], 1, 2))
eq('12.3', E(F3), ([1, 'M4', 0, 1, 'M4', 'M1', 0, 0], [2, 1, 0, 2, 0, 0, 0, 0], 2, 3)); eq('12.4', E(F2, 'fails'), ([0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1, 0], 1, 0))
eq('12.5', [patterns([(1, [(0, o, 5)])], [[4], [5], [6]], 'open')[i][0][0][0] for o in ('=', '!=', '>', '<', '>=', '<=') for i in range(3)], [0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0])
eq('12.6', [patterns([(1, [(0, '>', 5)])], [[x]], 'open')[0][0][0] for x in ([m(4), 6], [m(4), 5, m(2)], [], m(2), [5])], [known(1), m(4), known(0), m(2), known(0)])
def why(f):
    try: f(); return 'accepted'
    except Refused as e: return str(e)
eq('13', [why(lambda: V([10**14 + 1])), why(lambda: V([10**14 + 1], q=(2, 1))), why(lambda: compact(-1, 1)), why(lambda: V([(5, 4)])), why(lambda: P([], -1)), why(lambda: mix([0], [0] * 5, 'x', 1)), why(lambda: status(0, 0, 'own', 'own', 0, 5)), why(lambda: position(0, 90 * G + 1, m(1), 0, 'single')), why(lambda: compact(10**10, 10**14))], ['Range', 'Argument', 'Range', 'Range', 'Size', 'Argument', 'Range', 'Range', 'accepted'])
print('wrong:', bad)
