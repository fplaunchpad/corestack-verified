"""The worked examples of rule_1.md and rule_2.md. Every expected number was worked out by hand from the words."""
from fractions import Fraction as F
from rule_1 import *
import rule_2 as T
n = 0
def eq(got, want, what):
    global n; n += 1
    assert got == want, f"{what}: got {got}, want {want}"

# rule 1, section 2. 100 km to a degree, so a square of 0.01 degree is 1 km2
K, A, U = 10 ** 8, 10 ** 10, DEG // 1000           # U: a thousandth of a degree, 100 m
def box(a, b, c, d): return [(a * U, b * U), (c * U, b * U), (c * U, d * U), (a * U, d * U)]
sq = [[box(0, 0, 10, 10)]]; hole = [[box(0, 0, 10, 10), box(4, 4, 6, 6)]]
def ln(o, *p): return (o, [[(int(x * U), int(y * U)) for x, y in p]])
def den(o, l, area=A, times=1): r = density(o, l, K, K, area, times); return r
def tw(o, l, **k): r = den(o, l, **k); return r["plain"], r["weighted"]
eq(tw(sq, [ln(1, (-10, 5), (30, 5))]), (1000000, 155844), "1a")
eq(tw(sq, [ln(1, (-10, 5), (30, 5))], times=100), (1000000, 15584416), "1b")
eq(tw(sq, [ln(1, (0, 0), (0, 10))])[0], 1000000, "2 west"); eq(tw(sq, [ln(1, (10, 0), (10, 10))])[0], 0, "2 east")
eq(tw(sq, [ln(1, (0, 0), (10, 0))])[0], 1000000, "2 south"); eq(tw(sq, [ln(1, (0, 10), (10, 10))])[0], 0, "2 north")
eq(den(sq, [ln(3, (0, 0), (10, 10))])["length"][2], 1414214, "3"); eq(tw(sq, [ln(3, (0, 0), (10, 10))]), (1414214, 183664), "3")
eq(tw(hole, [ln(1, (0, 5), (10, 5))])[0], 800000, "4"); eq(tw(hole, [ln(1, (4, 4), (4, 6))])[0], 0, "4 west of hole")
eq(tw(hole, [ln(1, (6, 4), (6, 6))])[0], 200000, "4 east of hole")
two = [ln(1, (0, 5), (10, 5)), ln(11, (0, 6), (10, 6)), ln(12, (0, 7), (10, 7)), ln(0, (0, 8), (5, 8))]
r = den(sq, two); eq((r["plain"], r["weighted"], r["other"], r["orders"][0], r["orders"][10]), (2000000, 181818, 1500000, 155844, 25974), "5")
r = den(sq, two, area=0); eq((r["plain"], r["weighted"], r["length"][0]), (M, M, 1000000), "6")
eq(density([[[(0, 0), (DEG, 0), (DEG, DEG), (0, DEG)]]], [(1, [[(0, 0), (DEG // 2000, 0)]])], 1, 1, 1, 1)["plain"], 10 ** 7, "7 half")
eq(density([[[(0, 0), (DEG, 0), (DEG, DEG), (0, DEG)]]], [(1, [[(0, 0), (DEG // 2000 - 1, 0)]])], 1, 1, 1, 1)["plain"], 0, "7 below")
eq(tw(sq, []), (0, 0), "8"); eq(tw(sq, [(1, [[(U, U)]])]), (0, 0), "8 point")
eq(density(sq, [], 0, K, -1, 1), "Scale", "9"); eq(density(sq, [], K, K, -1, 7), "Area", "9"); eq(density(sq, [ln(1, (0, 0), (0, 60001))], K, K, A, 7), "Corner", "9"); eq(density(sq, [], K, K, A, 7), "Times", "9")

# section 3. side 10 units
def bx(a, b, c, d): return [[[(a, b), (c, b), (c, d), (a, d)]]]
p = lambda items, e="whole", t="centre", s=10: paint(items, s, e, t)
eq(p([(bx(0, 0, 36, 26), 5)], "cut"), [[5] * 3] * 2, "p1"); eq(p([(bx(0, 0, 36, 26), 5)]), [[5] * 4] * 3, "p1")
eq(p([(bx(0, 0, 34, 24), 5)]), [[5, 5, 5, M], [5, 5, 5, M], [M] * 4], "p2"); eq(p([(bx(0, 0, 34, 24), 5)], t="touched"), [[5] * 4] * 3, "p2")
L, R = (bx(0, 0, 15, 20), 1), (bx(15, 0, 40, 20), 2)
eq(p([L, R])[0], [1, 2, 2, 2], "p3"); eq(p([R, L])[0], [1, 2, 2, 2], "p3"); eq(p([L, R], t="touched")[0], [1, 2, 2, 2], "p3"); eq(p([R, L], t="touched")[0], [1, 1, 2, 2], "p3")
eq(p([(bx(0, 0, 20, 10), 1), (bx(10, 0, 20, 10), M)]), [[1, M]], "p4")
eq(p([(bx(0, 0, 20, 10), 1), (bx(20, 0, 30, 10), 2)], t="touched"), [[1, 1, 2]], "p5")
eq(p([(bx(0, 0, 9, 30), 1)], "cut"), "Small", "p6"); eq(p([(bx(0, 0, 9, 10), 1)]), [[1]], "p6"); eq(p([(bx(0, 0, 5, 10), 1)]), [[M]], "p6b")
eq(p([([], 1)]), "Empty", "p7"); eq(p([]), "Empty", "p7"); eq(p([], s=0), "Side", "p7")

# section 4
S, Lm, Sh = ("Sandstone", "Sandstone", "Eocene", 1200), ("Limestone", "Limestone", "Eocene", 600), ("Shale", "Shale", "Eocene", 400)
code = dict(how="part", skip=0, once=0)
rk = lambda t, g="QQ", a="ZZ": (g, t, a)
eq(rock_class(rk("SHALE AND LIMESTONE"), [S, Lm, Sh]), (2, 2, 3, False), "r1"); eq(rock_class(rk("SHALE AND LIMESTONE"), [S, Lm, Sh], **code), (1, 2, 2, True), "r1")
eq(rock_class(rk("Sand"), [S, ("Alluvium", "Sand", "E", 2200)]), (2, 1, 1, False), "r2"); eq(rock_class(rk("Sand"), [S, ("Alluvium", "Sand", "E", 2200)], **code), (1, 2, 2, False), "r2")
eq(rock_class(rk("LIMESTONE (LIMESTONE)/SANDSTONE"), [S, Lm]), (1, 2, 2, True), "r3"); eq(rock_class(rk("LIMESTONE (LIMESTONE)/SANDSTONE"), [S, Lm], **code), (2, 4, 3, False), "r3")
eq(rock_class(("QQ", "QX", "EOCENE"), [S]), (0, 0, M, False), "r4"); eq(rock_class(rk("SHALE LIMESTONE", a="Jurassic"), [Lm, ("Shale", "Shale", "Jurassic", 1200)]), (2, 3, 2, False), "r4")
for f, c in ((0, 3), (999, 3), (1000, 2), (1500, 2), (1501, 1), (M, M)): eq(rock_class(rk("SHALE"), [("Shale", M, M, f)])[2], c, "r5")
eq(rock_class((M, "QX", M), [(M, "Rock", M, 2000)]), (0, 0, M, False), "r6"); eq(rock_class(rk("SHALE"), [Sh, Lm], may={2})[0], 0, "r7"); eq(rock_class(rk("SHALE"), [("A", "B", "C", 10001)]), "Factor", "r8")

# section 5
eq(recharge([(1, d, 0, 1) for d in (0, 334, 335, 667, 668, 1000)]), [1, 1, 1, 1, 2, 2], "c1")
eq(recharge([(1, d, 0, 2) for d in (0, 334, 335, 667, 668, 1000)]), [1, 1, 2, 2, 3, 3], "c1")
eq(recharge([(1, d, 0, 3) for d in (0, 334, 335, 667, 668, 1000)]), [2, 2, 3, 3, 3, 3], "c1")
eq(recharge([(1, 0, 1, 3), (1, 1000, 1, 3)]), [1, 1], "c2")
eq(recharge([(1, 7, 0, 3)] * 2), [2, 2], "c3"); eq(recharge([(0, 0, 0, 1), (1, 500, 0, 2), (1, 1000, 0, 2)]), [M, 1, 3], "c4")
eq(recharge([(1, 500, 0, 2), (1, 1000, 0, 2)], (0, 1000)), [2, 3], "c5"); eq(recharge([(1, -5, 0, 2), (1, 9, 0, 2), (1, 5, 0, 2)], (5, 5)), [1, 3, 1], "c5")
eq(recharge([(1, M, 1, 1), (1, 3, M, 1), (1, 3, 0, M)]), [M] * 3, "c6"); eq(recharge([(1, 1, 0, 1)], (2, 1)), "Limits", "c7")

# section 6
P = lambda k, *s: [(1, k, F(x) ** 2) for x in s]
sl = ("1", "0.2", "0.2001", "0.2499", "0.25", "0.3", "0.3001")
eq(clart(P(1, *sl)), [5, 1, 0, 0, 4, 4, 5], "k1"); eq(clart(P(2, *sl)), [5, 2, 2, 2, 4, 4, 5], "k1"); eq(clart(P(3, *sl)), [5, 3, 0, 0, 4, 4, 5], "k1")
eq(clart(P(1, *sl), "fill"), [5, 1, 1, 1, 4, 4, 5], "k2"); eq(clart(P(3, 0, 0)), [3, 3], "k3")
eq(clart(P(1, "0.1", "3")), [1, 5], "k4"); eq(clart(P(1, "0.1", "0.4")), [4, 5], "k4"); eq(clart(P(1, "0.1", "3"), top=4000), [4, 5], "k4")
eq(clart([(0, 1, F(1)), (1, 1, F(1, 100)), (1, M, F(1, 100)), (1, 1, M)]), [M, 5, M, M], "k5")
h = [[0, 300, 1200], [0, 300, 1200]]; g = steep(h, [30000] * 2, [30000] * 2)
eq([x ** 2 + y ** 2 for x, y in g][:3], [F(1, 100), F(1, 25), F(9, 100)], "k6"); eq(clart([(1, 1, x * x + y * y) for x, y in g])[:3], [5, 5, 5], "k6")
eq(steep([[5, 6]], [10] * 1, [10])[0][1], M, "k7")

# section 7
eq(yields(["Upto 2%", " 2-3% ", "8 - 18%", "-", M, "Not Explored", "0.08", "Upto 5-2%"]), [200, 300, 1800, M, M, M, 800, 500], "y1")
eq(yields(["Upto 2%", "2-3%", "8 - 18%", "1-1.5%", "1-2.5"], "middle"), [200, 250, 1300, 125, 175], "y2")
eq(yields(["-", "2 - 3%", "x"]), ("Text", 2), "y3"); eq(yields(["upto 2%"]), ("Text", 1), "y3"); eq(yields([]), [], "y4"); eq(len(RANGES) + len(SINGLE) + len(NONE), 37, "y5")

# rule 2, section 2
for (x, y), s, a in (((0, 1), 0, 0), ((1, 0), 2, 90000), ((0, -1), 4, 180000), ((-1, 0), 6, 270000), ((1, 1), 1, 45000), ((1, -1), 3, 135000), ((-1, -1), 5, 225000), ((-1, 1), 7, 315000), ((0, 0), -1, -1),
                     ((2, 5), 0, 21801), ((5, 12), 1, 22620), ((-2, 5), 0, 338199), ((-5, 12), 7, 337380), ((12, 5), 1, 67380), ((5, 2), 2, 68199), ((-1, 10 ** 9), 0, 0)):
    eq((T.sector(x, y), T.angle(x, y)), (s, a), f"a {x} {y}")
eq(T.aspects([[0, 0, 0], [0, 0, 0], [100, 100, 100]], [30000] * 3, [30000] * 3), [-1] * 3 + [0] * 6, "a north")
eq(T.aspects([[0, 100, 200]] * 2, [30000] * 2, [30000] * 2), [6] * 6, "a west"); eq(T.aspects([[0, 100, 200]], [30000], [30000]), [M] * 3, "a row")

# section 3: values in millionths
m = 10 ** 6; one = lambda *v: [(x if x is M else round(x * m), 1) for x in v]
s = T.summary(one(6.2, 0, 6.4, M), "missing"); eq(s, {"count": 2, "known": 500000, "mean": 63000, "least": 6200000}, "s1")
s = T.summary(one(6.2, 0, 6.4, M)); eq(s, {"count": 3, "known": 750000, "mean": 42000, "least": 0}, "s1")
eq(T.summary([(m, 3), (2 * m, 1)])["mean"], 12500, "s2"); eq(T.summary(one(1, 1.0001))["mean"], 10001, "s3"); eq(T.summary(one(-1, -1.0001))["mean"], -10000, "s3")
eq(T.summary([]), {"count": 0, "known": M, "mean": M, "least": M}, "s4"); eq(T.summary(one(M, M)), {"count": 0, "known": 0, "mean": M, "least": M}, "s4")
v = one(40, 10, 30, 20); eq([T.percentile(v, q) for q in (0, 5, 10, 50, 90, 95, 100)], [100000, 115000, 130000, 250000, 370000, 385000, 400000], "s5")
eq([T.percentile(one(7, M), q) for q in (5, 95)], [70000] * 2, "s6"); eq(T.percentile(one(M), 50), M, "s6"); eq(T.percentile([(100, 1), (0, 1)], 50), 1, "s7 half"); eq(T.percentile([(98, 1), (0, 1)], 50), 0, "s7")
c = lambda *v: [(x, 1) for x in v]
eq(T.most(c(3, 3, 1, 1), T.TOP), 1, "m1"); eq(T.most(c(9, 9, 9, 2), T.TOP), 2, "m2"); eq(T.most(c(9, 9, 9, 2), T.TOP, listed="after"), M, "m2")
eq(T.most(c(0, 0, 4), T.DRAIN["from0"], "value"), 0, "m3"); eq(T.most(c(0, 0, 4), T.DRAIN["from1"]), 4, "m3"); eq([T.DRAIN[d][5] for d in ("from0", "from1", "turned")], ["Poorly drained", "Imperfectly drained", "Well drained"], "m3")
eq(T.most([(1, 5), (2, 3), (3, 3)], T.TOP), 1, "m4"); eq(T.most(c(0, M), T.TOP), M, "m5"); eq(T.WATER[T.most(c(7), T.WATER)], 0, "m6")
eq(T.most(c(*[13] * 7, *[3] * 3), T.SUB), 13, "m7")

# section 6 and 7
eq(T.direction(c(0, 0, 7)), 0, "d1"); eq(T.direction(c(1, 7)), 1, "d2"); eq(T.direction(c(-1, -1, 4)), 4, "d3"); eq(T.direction(c(-1, M)), -1, "d4"); eq(T.direction(c(M)), M, "d4"); eq(T.direction([]), M, "d4"); eq(T.direction([(1, 2), (5, 3), (1, 2)]), 1, "d5")
eq(T.profile("topsoil", "Coarse"), [(1, 1), (2, 0), (3, 0)], "f1"); eq(T.profile("topsoil", "Coarse,Medium"), [(1, 1), (2, 1), (3, 0)], "f1"); eq(T.profile("topsoil", "coarse"), ("Name", 1), "f2")
eq(T.profile("topsoil", " , "), "Empty", "f3"); eq(T.profile("land", "Flooded vegetation"), [(5, 0), (6, 1), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0)], "f4"); eq(sum(b for _, b in T.profile("land", "Snow and ice")), 0, "f5")
eq(T.profile("water", "150, 0"), [(1, 1), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 1)], "f6"); eq(T.profile("slope", "x"), "Variable", "f7")
eq([[c for c, b in T.profile("drainage", "Well drained", d) if b] for d in ("from0", "from1", "turned")], [[2], [3], [5]], "f8"); eq([c for c, b in T.profile("aspect", "North, Southwest") if b], [0, 5], "f9")
r = one(0, 0, 50); eq((T.summary(r)["count"], T.summary(r)["mean"], T.percentile(r, 90), T.percentile(r, 50)), (3, 166667, 400000, 0), "n1")
eq(T.summary(one(2, 0, 3), "missing")["mean"], 25000, "s8"); q = [(6400000, 40), (0, 60)]
eq((T.summary(q, "missing")["mean"], T.summary(q, "missing")["known"], T.summary(q)["mean"]), (64000, 400000, 25600), "d6")
# one reading: the examples added for the doubts of the second program
one_deg = [[[(0, 0), (DEG, 0), (DEG, DEG), (0, DEG)]]]; e6 = 6 * DEG // 10000
r = density(one_deg, [(1, [[(-e6, 0), (e6, 0)]])], 1, 1, 1, 1); eq((r["length"][0], r["plain"]), (0, 5000000), "10 rounded first")
eq(density(sq, [ln(10 ** 6, (0, 5), (10, 5))], K, K, A, 1)["other"], 1000000, "9 order"); eq([density(sq, [ln(10 ** 6 + 1, (0, 5), (10, 5))], K, K, A, t) for t in (1, 7)], ["Order", "Times"], "9 order")
O = [(bx(0, 0, 20, 10), 1), ([[[(13, 4)]]], 2)]; eq([p(O, t=t) for t in ("touched", "centre")], [[[1, 2]], [[1, 1]]], "p8")
eq(p([(bx(0, 0, 10, 10), 1), (bx(20, 0, 30, 10), M)]), [[1, M, M]], "p9"); q4 = lambda a, b, c, d: [(a, b), (c, b), (c, d), (a, d)]
eq(p([([[q4(0, 0, 10, 10), q4(20, 0, 30, 10)]], 1)]), [[1, M, 1]], "p9")
for hh, w in ((q4(12, 12, 18, 18), [M, 1]), (q4(10, 10, 20, 20), [M, M])): eq([p([([[q4(0, 0, 30, 30), hh]], 1)], t=t)[1][1] for t in ("centre", "touched")], w, "p10")
eq(p([([[[(0, 0), (0, 10)]]], 1)], t="touched"), "Small", "p11")
Kk = ("Shale", "Shale", "Eocene", 1200)
eq([rock_class(rk("SHALE"), [Sh, Kk], may=m) for m in ([1], [1, 2], [1, 1, 7])], [(1, 2, 3, False), (1, 2, 3, True), (1, 2, 3, False)], "r9")
no = ("Shale", "Shale", M, M); eq([rock_class(rk("SHALE"), a) for a in ([no, Sh], [no, no])], [(1, 2, M, True), (1, 2, M, False)], "r10")
eq(rock_class(rk("SHALE\tLIMESTONE"), [Lm, Sh]), (0, 0, M, False), "r11")
eq([rock_class(rk("SHALE", a="EOCENE OF EOCENE"), [Sh], **k) for k in ({}, code)], [(1, 3, 3, False), (1, 4, 3, False)], "r12")
eq([rock_class(rk("SANDSTONE"), [("Sand/stone", "Sand/stone", M, 5)], how=h)[:2] for h in ("word", "part")], [(0, 0)] * 2, "r13")
eq(rock_class(rk("SHALE"), [("A", "B", "C", 10001)], may=[10 ** 6 + 1]), "May", "r8")
B = 10 ** 15 + 1; eq([recharge([(1, 1, 0, 1)], (B, 1)), recharge([(0, B, 0, 1)]), recharge([(0, B, 0, 1)], (2, 1))], ["Bounds", "Density", "Limits"], "c7")
eq([recharge([(1, 0, *z), (1, 500, 0, 2), (1, 1000, 0, 2)]) for z in ((0, M), (M, 2))], [[M, 2, 3]] * 2, "c8"); eq(recharge([(1, 500, 0, 2), (1, 1000, 0, 2)]), [1, 3], "c8")
eq(clart([(1, M, F(1)), (1, 1, F(1, 100))]), [M, 1], "k8a"); eq(clart([(1, 1, F(1, 100))]), [5], "k8a")
h = [[10 ** 6, -10 ** 5], [-10 ** 5, -10 ** 5]]; eq(heights(2, 2, h, [1000] * 2, [1000] * 2), None, "k8b"); g = steep(h, [1000] * 2, [1000] * 2)[0]; eq(g[0] ** 2 + g[1] ** 2, 242000000, "k8b")
eq([clart([(1, 1, F(242000000))]), clart([(0, 1, F(242000001))]), clart([(0, 1, F(242000001))], top=10 ** 6 + 1)], [[5], "Slope", "Top"], "k8b"); eq(heights(1, 1, [[10 ** 6 + 1]], [1000], [1000]), "Height", "k8b")
eq([yields(["Upto 2%\t"]), yields([" " * 10001]), yields([" " * 10000])], [("Text", 1), "Long", [M]], "y4")
eq([T.right(1, 114591, *z) for z in ((1, 1), (0, 1), (0, 0), (1, 0))], [True, False, False, False], "a6"); eq([T.right(1, 114592, *z) for z in ((0, 1), (1, 1), (0, 0))], [True, False, False], "a6")
eq([T.right(2, 229183, *z) for z in ((1, 1), (0, 0), (0, 1), (1, 0))], [True, True, False, False], "a6"); eq([T.sector(1, 114591), T.sector(1, 114592), T.sector(2, 229183)], [0] * 3, "a6")
far = 10 ** 13 + 1; eq([T.refused([([(M, 0)], 10 ** 13)]), T.refused([([(1, 1)], 10 ** 13)], 101), T.refused([([(M, 0)], 10 ** 13)], 101)], ["Weight", "Percent", "Weight"], "s7")
eq(T.refused([([(far, 1)], 10 ** 13), ([(10 ** 6 + 1, 1)], 10 ** 6)]), "Value", "s7b"); eq(T.refused([([(far, 1)], 10 ** 13), ([(5, 0)], 10 ** 13)]), "Weight", "d7"); eq(T.refused([([(8, 1)], 7)]), "Value", "d7")
eq([T.TOP.get(T.most(c(9, 9, 9, 2), T.TOP, listed=l)) for l in ("before", "after")], ["Medium", None], "s4.6")
z = T.summary(one(0, 0, 50, M)); eq((z["known"], z["mean"], T.summary(one(0, 0, 50))["known"], T.summary(one(M))["known"]), (750000, 166667, 1000000, 0), "n2")
mm = lambda *v: (lambda s: M if s is M else near(F(s, 1000)))(T.summary(one(*v))["least"]); eq([mm(0, 40), mm(12.0005, 40), mm(M, 40), mm(M)], [0, 12001, 40000, M], "d6b")
eq([T.profile("topsoil", ", ,Fine,x"), T.profile("topsoil", "Coarse\t"), T.profile("topsoil", " " * 10001)], [("Name", 2), ("Name", 1), "Long"], "f2")
print(n, "examples hold")
