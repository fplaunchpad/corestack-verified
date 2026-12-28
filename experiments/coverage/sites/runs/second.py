"""The new examples that need no new range, asked of reference/sites, which another author wrote."""
import sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "reference/sites"))
import rule_1 as a, rule_2 as b
D = a.DEGREE; n = 0
def eq(g, w):
    global n; n += 1; assert g == w, (g, w)
def q(w, s, e, h): return [(w, s), (e, s), (e, h), (w, h)]
def why(f, *x):
    try: f(*x)
    except a.Refused as e: return str(e), e.place
e6 = 6 * D // 10000
eq(a.streams([[q(0, 0, D, D)]], 1, 1, 1, [(1, [[(-e6, 0), (e6, 0)]])], 1)["plain"], 5000000)
m = lambda o, t: a.map_of_numbers(o, 10, "whole", t)["values"]
O = [([[q(0, 0, 20, 10)]], 1), ([[[(13, 4)]]], 2)]; eq(m(O, "touched"), [[1, 2]]); eq(m(O, "centre"), [[1, 1]])
eq(m([([[q(0, 0, 10, 10)]], 1), ([[q(20, 0, 30, 10)]], None)], "centre"), [[1, None, None]]); eq(m([([[q(0, 0, 10, 10), q(20, 0, 30, 10)]], 1)], "centre"), [[1, None, 1]])
for h, w in ((q(12, 12, 18, 18), [None, 1]), (q(10, 10, 20, 20), [None, None])): eq([m([([[q(0, 0, 30, 30), h]], 1)], t)[1][1] for t in ("centre", "touched")], w)
eq(why(a.map_of_numbers, [([[[(0, 0), (0, 10)]]], 1)], 10, "whole", "touched")[0], "Small")
H, K, L, N = [("Shale", "Shale", "Eocene", 400), ("Shale", "Shale", "Eocene", 1200), ("Limestone", "Limestone", "Eocene", 600), ("Shale", "Shale", None, None)]
def r(t, aq, may=None, how="word", s=1, o=1, age="ZZ"): return tuple(a.class_of_rock(("QQ", t, age), aq, may or [1, 2], how, s, o).values())
eq([r("SHALE", [H, K], x) for x in ([1], [1, 2], [1, 1, 7])], [(1, 2, 3, False), (1, 2, 3, True), (1, 2, 3, False)])
eq([r("SHALE", x) for x in ([N, H], [N, N])], [(1, 2, None, True), (1, 2, None, False)]); eq(r("SHALE\tLIMESTONE", [L, H])[:2], (0, 0))
eq(r("SHALE", [H], age="EOCENE OF EOCENE"), (1, 3, 3, False)); eq(r("SHALE", [H], None, "part", 0, 0, "EOCENE OF EOCENE"), (1, 4, 3, False)); eq(r("SANDSTONE", [("Sand/stone", "Sand/stone", None, 5)], None, "part")[:2], (0, 0))
eq([a.potential([(1, 0, *z), (1, 500, 0, 2), (1, 1000, 0, 2)], "own") for z in ((0, None), (None, 2))], [[None, 2, 3]] * 2)
eq(a.clart([(1, None, F(1)), (1, 1, F(1, 100))], "leave", "own"), [None, 1]); eq(why(a.yields, ["Upto 2%\t"], "top"), ("Text", 1))
eq([b.direction_of(1, 114591), b.direction_of(1, 114592), b.direction_of(2, 229183)], [(0, 1, True), (0, 0, True), (0, 1, True)])
eq(why(b.figures, [None], [0], "value", [101])[0], "Weight"); eq(why(b.figures, [1], [1], "value", [101])[0], "Percent"); eq(why(b.figures, [1], [1], "value", [F(5, 2)])[0], "Percent")
good = {k: [(1, 1)] for k in b.SITE_MEANS + b.SOIL_MEANS + b.SOIL_CLASSES + ("direction",) + b.DISTANCES}
s = lambda **k: {**good, **k}
eq(why(b.site, s(rain=[(10 ** 13 + 1, 1)], settlements=[(1, 0)]), "from0")[0], "Weight"); eq(why(b.site, s(direction=[(8, 1)]), "from0")[0], "Value")
eq([b.site(s(roads=v), "from0")["roads"] for v in ([(0, 1), (40 * 10 ** 6, 1)], [(12000500, 1)], [(None, 1)])], [0, 12001, None])
g = b.nutrients({k: [0, 0, 50 * 10 ** 6, None] for k in b.NUTRIENTS})["N"]; eq((g["count"], g["known"], g["mean"]), (3, 750000, 166667))
so = {k: [1] for k in b.SOIL_MEANS + b.SOIL_CLASSES}; so["topsoil texture"] = [9, 9, 9, 2]; eq([b.soil(so, "from0", l)["topsoil texture"] for l in ("before", "after")], ["Medium", None])
eq([why(b.profile, "topsoil", t, "from0") for t in (", ,Fine,x", "Coarse\t")], [("Name", 2), ("Name", 1)])
print(n, "comparisons with the second program agree")
