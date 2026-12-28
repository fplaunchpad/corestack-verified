"""The worked examples of rule_1.md and rule_2.md, typed from the words, against rule_1.py and rule_2.py."""
import rule_1 as a, rule_2 as b
from rule_2 import M
U = 10**13          # a hundredth of a degree
count = bad = 0


def eq(name, got, want):
    global count, bad
    count += 1
    if got != want:
        bad += 1
        print("DIFFERENT", name, "\n  got ", got, "\n  want", want)


def refused(name, kind, f):
    try:
        f(); got = None
    except (a.Refused, b.Refused) as e:
        got = str(e)
    eq(name, got, kind)


def ring(w, s, e, n):
    return [(int(x * U), int(y * U)) for x, y in ((w, s), (e, s), (e, n), (w, n))]


def box(*r, holes=()):
    return [[ring(*r)] + [ring(*h) for h in holes]]


def pt(x, y):
    return (int(x * U), int(y * U))


# rule 1, section 3
T = [(("Aa", "Bb", "Cc"), box(0, 0, 10, 10))]
W = [(1, box(2, 2, 4, 4)), (2, box(10, 0, 20, 10)), (3, box(10, 10, 12, 12)), (4, box(-9, 0, 1, 10)), (5, box(30, 0, 40, 10))]
q = ("aa", "bb", "cc")
t = lambda asked=q, lines=T, ws=W, meet="share", least=0: a.of_tehsil(lines, asked, ws, meet, least)
full, tenth = 10**6, 10**5
eq("3.1", t(), (1, 0, 0, [(1, full), (4, tenth)]))
eq("3.2", t(meet="touch"), (1, 0, 0, [(1, full), (2, 0), (3, 0), (4, tenth)]))
eq("3.3", (t(least=100000)[3], t(least=100001)[3]), ([(1, full), (4, tenth)], [(1, full)]))
eq("3.4", (t(("aa ", "B_b", "CC"))[::3], t(("aa ", " BB", "CC"))), ((0, []), t()))
eq("3.5", t(("aa", "bb", "Cc (North)")), (0, 0, 0, []))
eq("3.6", t(lines=T + [(q, box(10, 0, 20, 10))]), (2, 0, 0, [(1, full), (2, full), (4, tenth)]))
eq("3.7", t(ws=[(1, box(2, 2, 4, 4)), (1, box(12, 2, 14, 4))]), (1, 0, 0, [(1, 500000)]))
line = W + [(6, [[[pt(5, 5), pt(6, 6)]]])]
eq("3.8", (t(ws=line), t(ws=line, meet="touch")[2:]), ((1, 0, 1, [(1, full), (4, tenth)]), (1, [(1, full), (2, 0), (3, 0), (4, tenth), (6, None)])))
eq("3.9", t(lines=T + [((None, "Bb", "Cc"), box(10, 0, 20, 10))]), (1, 1, 0, [(1, full), (4, tenth)]))
refused("3.10", "Argument", lambda: t(meet="touch", least=1000001))
refused("3.10", "Argument", lambda: t(("--", "bb", "cc")))
eq("3.11", [n for n, _ in t(lines=[(q, box(0, 0, 10, 10, holes=[(1, 1, 5, 5)]))], meet="touch")[3]], [2, 3, 4])

# section 4
W = [(1, box(0, 0, 10, 10)), (2, box(10, 0, 20, 10)), (3, box(20, 0, 30, 10))]
for name, f, large, first in (
        ("4.1", box(9, 2, 19, 8), (1, 2, 900000, 1), (1, 1, 100000, 1)), ("4.2", box(5, 2, 15, 8), (1, 1, 500000, 1), (1, 1, 500000, 1)),
        ("4.4", pt(10, 5), (1, 2, full, 0), (1, 1, 0, 1)), ("4.5", pt(30, 5), (2, 0, None, 0), (1, 3, 0, 0)),
        ("4.6", box(30, 0, 40, 10), (2, 0, None, 0), (1, 3, 0, 0)), ("4.7", [[[pt(5, 5), pt(15, 5)]]], (2, 0, None, 0), (1, 1, None, 0)),
        ("4.8", None, (3, 0, None, 0), (3, 0, None, 0)), ("4.8b", [], (3, 0, None, 0), (3, 0, None, 0)),
        ("4.9", box(5, 0, 25, 10), (1, 2, 500000, 2), (1, 1, 250000, 2)), ("4.10", pt(50, 50), (2, 0, None, 0), (2, 0, None, 0)),
        ("4.11", box(-10, 0, 10, 10), (1, 1, 500000, 0), (1, 1, 500000, 0))):
    eq(name, (a.of_features(W, [f], "largest"), a.of_features(W, [f], "first")), ([large], [first]))
r = [W[1], W[0], W[2]]
eq("4.3", (a.of_features(r, [box(5, 2, 15, 8)], "largest"), a.of_features(r, [box(5, 2, 15, 8)], "first")), ([(1, 1, 500000, 1)], [(1, 2, 500000, 1)]))
eq("4.10b", a.of_features([], [pt(5, 5)], "first"), [(2, 0, None, 0)])

# section 5
A = [box(0, 0, 10, 10), box(10, 0, 20, 10)]
eq("5.1", a.works(A, [pt(5, 5), pt(10, 5), pt(20, 5), pt(0, 0), pt(20, 10), None]), ([1, 1, 0, 1, 0, None], 3, 2, 1))
eq("5.2", a.works([], [pt(5, 5), None])[0], [0, None])
eq("5.3", a.works(A, []), ([], 0, 0, 0))
eq("5.4", a.works([A[0], A[0]], [pt(5, 5)] * 2)[0], [1, 1])

# section 6
V = [(11, box(0, 0, 10, 10)), (12, box(10, 0, 20, 10)), (13, box(15, 0, 20, 10)), (None, box(18, 0, 30, 10))]
eq("6.1", a.inventory(V, [(1, pt(5, 5), "f"), (2, pt(10, 5), "f"), (3, pt(16, 5), "f")]), ([(1, 11, 1), (2, 12, 1), (3, 12, 1), (3, 13, 1)], 3, 1, 0, 0))
eq("6.2", a.inventory(V, [(1, pt(19, 5), "f"), (2, pt(25, 5), "f"), (3, pt(30, 5), "f")]), ([(1, 12, 1), (1, 13, 1), (2, 0, 1)], 2, 1, 0, 0))
eq("6.3", a.inventory(V, [(4, pt(5, 5), "f"), (4, pt(16, 5), "f"), (5, None, "f")]), ([(4, 11, 1)], 1, 0, 1, 1))
eq("6.4", a.inventory(V, [(4, None, "f"), (4, pt(5, 5), "f")]), ([], 0, 0, 1, 1))
eq("6.5", a.inventory(V, [(1, pt(5, 5), "_ "), (2, pt(5, 5), None), (3, pt(5, 5), "f")]), ([(1, 11, 0), (2, 11, 0), (3, 11, 1)], 3, 0, 0, 0))
eq("6.6", a.inventory(V + [(11, box(5, 0, 15, 10))], [(1, pt(6, 5), "f")])[0], [(1, 11, 1)])
eq("6.7", a.inventory([(0, V[3][1])], [(1, pt(25, 5), "f")])[0], [(1, 0, 1)])

# section 7
for name, o, w in (("7.1", box(0, 0, 10, 10), (5, 5)), ("7.2", box(0, 0, 10, 10, holes=[(2, 4, 9, 6)]), (1, 5)),
                   ("7.3", box(0, 0, 10, 10, holes=[(3, 4, 7, 6)]), (1.5, 5)), ("7.4", box(0, 0, 4, 2) + box(10, 0, 16, 8), (13, 4)),
                   ("7.5", [[[pt(0, 0), pt(10, 0), pt(0, 10)]]], (2.5, 5)), ("7.6", [[[pt(0, 0), pt(10, 0), pt(10, 4), pt(0, 10)]]], (2.5, 7))):
    eq(name, a.inner_point(o), pt(*w))
eq("7.7", a.inner_point([[[pt(0, 0), pt(5, 5)]]]), None)
eq("7.8", a.inner_point([[[pt(0, 5), pt(4, 5), pt(2, 5)]]]), None)
eq("7.9", a.inner_point([]), None)
eq("7.10", a.inner_point([[[(0, 0), (1, 0), (1, 1), (0, 1)]]]), (1, 1))

# section 8
E = 10**12          # a thousandth of a degree
P = (77000 * E, 28000 * E)
g = lambda *x: (int(x[0] * E), int(x[1] * E))
no = (2, 0, None, 0)
eq("8.1", a.nearest([P], [(1, g(77105, 28000)), (1, g(77000, 28100)), (2, P)], 2), [[(1, 1, 10309, 0), (1, 3, 0, 0)]])
eq("8.1 code", a.metres(P, g(77000, 28100)), 11120)
two = [(1, g(76900, 28000)), (1, g(77100, 28000))]
eq("8.2, 8.3", (a.nearest([P], two, 2), a.nearest([P], two[::-1], 2)), ([[(1, 1, 9818, 1), no]],) * 2)
eq("8.4", a.nearest([P], [(1, None), (2, g(77000, 27900))], 2), [[no, (1, 2, 11120, 0)]])
eq("8.5", a.nearest([P], [], 2), [[no, no]])
eq("8.6", a.nearest([None], [], 2), [[(3, 0, None, 0)] * 2])
eq("8.7", [a.metres((0, 0), (0, y)) for y in (4496601818, 4496601819, 13489805455, 13489805456)], [0, 1, 1, 2])
near = [(1, (0, 4496601819)), (1, (0, 4496601900))]
eq("8.8", (a.nearest([(0, 0)], near, 1), a.nearest([(0, 0)], near[::-1], 1)), ([[(1, 1, 1, 1)]],) * 2)
D = 1000 * E
eq("8.9", [a.metres(*x) for x in (((180 * D, 0), (-180 * D, 0)), ((0, 0), (180 * D, 0)), ((0, 60 * D), (180 * D, 60 * D)))], [0, 20015114, 6671705])

# section 9
d = [3000, None, 1000, 3000]
G = lambda m, t, s: a.group(d, m, t, s)
eq("9.1", (G([3, 1, 4], "far", "strict"), G([3, 1, 4], "near", "strict")), ((3000, 1, 3, 3), (1000, 3, 3, 3)))
eq("9.2", (G([4, 3, 1], "far", "strict"), G([4, 3, 1], "near", "skip")), ((3000, 4, 3, 3), (1000, 3, 3, 3)))
for t in ("far", "near"):
    eq("9.3", (G([1, 2], t, "skip"), G([1, 2], t, "strict")), ((3000, 1, 1, 2), (None, 0, 1, 2)))
    for s in ("skip", "strict"):
        eq("9.4", G([2], t, s), (None, 0, 0, 1))
        eq("9.5", G([], t, s), (None, 0, 0, 0))

# rule 2, sections 2 and 3
layer = [(1, [50]), (2, [M]), (3, [7]), (3, [8]), (4, [6]), (4, [6])]
eq("2.1", [b.cell(layer, k, 0) for k in (1, 2, 3, 4, 5)], [(50, 0), (M, 4), (M, 3), (6, 0), (M, 2)])
eq("2.2", [b.cell(layer, k, 0) for k in (0, M)], [(M, 7)] * 2)
eq("2.3", b.cell(None, M, 0), (M, 1))
rec = [(1, [50]), (2, [M]), (3, [7]), (3, [8]), (9, [1])]
J = lambda rows, l=rec: (lambda s, c, r, v, u: ([(x, y[0]) for x, y in zip(s, c)], r, v, u))(*b.join(rows, l, 1))
eq("3.1", J([1, 2, 3, 4]), ([(0, (50, 0)), (0, (M, 4)), (0, (M, 3)), (2, (M, 2))], (4, 0, 3, (750000, 0)), (4, 3, (750000, 0)), 1))
eq("3.2", J([1, 1, 4]), ([(0, (50, 0)), (0, (50, 0)), (2, (M, 2))], (3, 0, 2, (666667, 0)), (2, 1, (500000, 0)), 3))
eq("3.3", J([1, M, 0, -5]), ([(0, (50, 0))] + [(7, (M, 7))] * 3, (4, 3, 1, (250000, 0)), (1, 1, (full, 0)), 3))
eq("3.4", J([M])[1:], ((1, 1, 0, (0, 0)), (0, 0, (M, 5)), 4))
eq("3.5", J([]), ([], (0, 0, 0, (M, 5)), (0, 0, (M, 5)), 4))
eq("3.6", J([1, M], None), ([(1, (M, 1))] * 2, (2, 1, 0, (M, 1)), (1, 0, (M, 1)), 0))
eq("3.7", J([1, M], []), ([(2, (M, 2)), (7, (M, 7))], (2, 1, 0, (0, 0)), (1, 0, (0, 0)), 0))
eq("3.8", J([], None), ([], (0, 0, 0, (M, 1)), (0, 0, (M, 1)), 0))

# section 4
ten = list(range(1, 11))
gap = [1, M] + ten[2:]
pigs = ten[:8] + [11, 10]
L = lambda lines, quiet: b.livestock(None if lines is None else [(1, l) for l in lines], 1, quiet)
k = lambda *v: [x if isinstance(x, tuple) else (x, 0) for x in v]
B, X, NL = (M, 4), (M, 3), (M, 2)
for u in (0, 1):
    eq("4.1", L([ten], u), (k(3, 7, 11, 15, 19, 10, 45, 55), 10))
    eq("4.4", L([], u), ([NL] * 8, 0))
    eq("4.6", L([ten, pigs], u), (k(3, 7, 11, 15, X, 10, X, X), 9))
    eq("4.8", L(None, u), ([(M, 1)] * 8, 0))
    eq("4.9", L([[0] * 10], u), (k(*[0] * 8), 10))
eq("4.2", L([gap], 0), (k(B, 7, 11, 15, 19, B, 45, B), 9))
eq("4.3", L([gap], 1), (k(1, 7, 11, 15, 19, 8, 45, 53), 9))
eq("4.5", (L([[M] * 10], 1), L([[M] * 10], 0)), ((k(*[0] * 8), 0), ([B] * 8, 0)))
eq("4.7", L([gap, gap[:8] + [11, 10]], 0), (k(B, 7, 11, 15, X, B, X, B), 8))

# section 5
m, n = b.M_ENTRY, b.N
eq("5.1", b.check_numbers([0, 10**15, 10**15 + 1, -1, m, n], 0, 10**15), ((0, 0), 1, 1, 1, 1, 3))
eq("5.2", b.check_numbers([0, 10**18, m], 0, None), ((1, 0), 1, 0, 0, 0, 0))
eq("5.3", b.check_numbers([], 0, 1), ((1, 0), 0, 0, 0, 0, 0))
eq("5.4", b.check_numbers(None, 0, 1), (M, 1))
refused("5.5", "Argument", lambda: b.check_numbers(None, 2, 1))
eq("5.5", b.check_numbers([1, 2], 1, 1), ((0, 0), 0, 0, 0, 1, 2))
names = ["HIGH", "MEDIUM", "LOW"]
eq("5.6", b.check_names(["high", " High_", "LOW", "Very High", None, "", "No-Data", "none"], names), ((0, 0), [2, 0, 1], 3, 2, 4))
eq("5.7", b.check_names(["High\u00a0"], names), ((0, 0), [0, 0, 0], 0, 1, 1))
refused("5.8", "Argument", lambda: b.check_names([], ["high", "HIGH"]))
refused("5.8", "Argument", lambda: b.check_names([], ["--"]))
eq("5.9", b.check_numbers([n], None, None), ((0, 0), 0, 1, 0, 0, 1))
eq("5.10", b.check_numbers([-10**12], None, 0), ((1, 0), 0, 0, 0, 0, 0))

# section 6
R = [(1, [10, 200000, 100, 1]), (2, [20, 600000, 300, 3]), (3, [M, 900000, M, M]), (4, [5, M, 0, 2]), (5, [1, 500000, 0, 1])]
S = lambda rows, rep="once", gaps="skip", weigh="equal", l=R: [x[1:] for x in b.summary([r if isinstance(r, tuple) else (r, 7) for r in rows], l, rep, gaps, weigh)]
for rep in ("once", "each"):
    for gaps in ("skip", "strict"):
        for weigh, mean in (("equal", 400000), ("people", 500000)):
            eq("6.1", S([1, 2], rep, gaps, weigh), [(2, 2, 2, (30, 0), 2, (mean, 0), 2, (1, 0, 1, 0))])
eq("6.2", (S([1, 1, 2]), S([1, 1, 2], "each")), ([(3, 2, 2, (30, 0), 2, (400000, 0), 2, (1, 0, 1, 0))], [(3, 3, 3, (40, 0), 3, (333333, 0), 3, (2, 0, 1, 0))]))
eq("6.3", S([1, 3, 8]), [(3, 3, 2, (10, 0), 1, (550000, 0), 2, (1, 0, 0, 2))])
eq("6.4", S([1, 3, 8], gaps="strict"), [(3, 3, 2, B, 1, NL, 2, (1, 0, 0, 2))])
eq("6.4", S([1, 3, 8], gaps="strict", weigh="people")[0][5:7], (B, 1))
for weigh in ("equal", "people"):
    eq("6.5", S([4], weigh=weigh), [(1, 1, 1, (5, 0), 1, B, 0, (0, 1, 0, 0))])
eq("6.6", S([M, 0, 1]), [(3, 3, 1, (10, 0), 1, (200000, 0), 1, (1, 0, 0, 2))])
eq("6.7", [x[0] for x in b.summary([(1, M), (1, 9), (2, 7)], R, "once", "skip", "equal")], [7, 9, M])
eq("6.8", S([1], l=None), [(1, 1, 0, (M, 1), 0, (M, 1), 0, (0, 0, 0, 1))])
eq("6.9", S([5], weigh="people")[0][5:7], ((M, 5), 1))

# section 7
H = 10**8
areas = [(1, [500 * H, 480 * H]), (2, [M, 450 * H]), (3, [400 * H, 401 * H])]
terr = [(i + 1, [i]) for i in range(4)]
e = lambda src, ar=areas, te=terr, W=4: [tuple(zip(*b.eligible(W, ar, te, src, 400 * H)))[i] for i in range(3)]
F = lambda *v: tuple(x if isinstance(x, tuple) else (x, 0) for x in v)
eq("7.1", e("each"), [F(500 * H, 450 * H, 400 * H, NL), F(1, 1, 0, NL), F(1, 0, 0, NL)])
eq("7.2", e("column"), [F(500 * H, B, 400 * H, NL), F(1, B, 0, NL), F(1, B, 0, NL)])
eq("7.3", e("shape"), [F(480 * H, 450 * H, 401 * H, NL), F(1, 1, 0, NL), F(1, 0, 0, NL)])
blank = [(w, [M, v[1]]) for w, v in areas]
eq("7.4", e("column", blank), e("shape"))
one = lambda own, shape, te: b.eligible(1, [(1, [o, shape]) for o in own], te, "each", 400 * H)[0]
eq("7.5", one([400 * H + 1], M, [(1, [3])]), ((400 * H + 1, 0), (1, 0), (1, 0)))
eq("7.6", (one([300 * H], M, None)[1:], one([500 * H], M, None)[1:]), (((0, 0),) * 2, ((M, 1),) * 2))
eq("7.7", one([500 * H], M, [(1, [M])])[1:], (B, B))
eq("7.8", one([500 * H, 600 * H], 480 * H, [(1, [3])])[0], (480 * H, 0))

# section 8
eq("8.1", b.heights([70025, 70075, M, 71050], "skip"), ((700250, 0), (710500, 0), (703833, 0), 3, 4))
eq("8.1", b.heights([70025, 70075, M, 71050], "strict"), (B, B, B, 3, 4))
eq("8.2", b.heights([], "skip"), ((M, 5),) * 3 + (0, 0))
eq("8.3", b.heights([M, M], "skip"), (B, B, B, 0, 2))
eq("8.4", b.heights([-5, 4], "skip"), ((-50, 0), (40, 0), (-5, 0), 2, 2))
eq("8.5", (b.heights([1] + [0] * 19, "skip")[:3], b.heights([-1] + [0] * 19, "skip")[:3]), (((0, 0), (10, 0), (1, 0)), ((-10, 0), (0, 0), (0, 0))))
eq("8.6", b.heights(None, "skip"), ((M, 1),) * 3 + (0, 0))
print(count, "comparisons,", bad, "different")
