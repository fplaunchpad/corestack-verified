# The examples on doubts and refusals, written down from the words, against the second program in reference/report_indicators.
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../../reference/report_indicators")))
import rule_1 as a
import rule_2 as b
M, ha = a.M, 10**8
bad = count = 0
def eq(name, got, want):
    global bad, count
    count += 1
    if got != want: bad += 1; print("DIFFERENT", name, got, want)
def why(f, *x):
    try: f(*x)
    except a.Refused as e: return str(e)
    return "accepted"
no = lambda r: (M, r)

eq("2.7", a.read([M, 5], [-1]), [M, 5])
eq("5.8", [a.code_of("Hard\tRock", "aquifer"), a.code_of("Hard\u00a0Rock", "aquifer")], [(0, 0), no(6)])
c6 = lambda rows, g, C=M: a.land_cover(4, 1, 2, rows, [(1, C)], g)
eq("6.9", c6([(1, 0, M, M)], "skip"), {"mean share": (M, 5, 0, 2), "cropped share": no(4)})
eq("6.10", c6([(1, M, 10*ha, M)], "skip")["mean share"], (M, 4, 1, 2))
rows = [(1, 100*ha, 10*ha, 20*ha), (1, 100*ha, 10*ha, 30*ha)]
eq("6.11", [c6(rows, g)["mean share"] for g in ("skip", "strict")], [(1000, 0, 1, 2), (M, 3, 1, 2)])
eq("7.8", a.upstream_and_fires(4, 1, [(1, [0, -5, 9])], [], 1)["upstream"], (3, 0))
V = [200000 + 10000 * i for i in range(11)]; V[2] = 205000
eq("8.10", list(a.low_in_nutrient(4, 1, [(1, *V)], [(1, M)], 280000, "with").values()), [no(5)] * 3 + [no(4)])
L = [(1, 40*ha, x*ha, M) for x in (50, 60)]
eq("11.6", [a.ever_cropped(4, 1, [2024, 2025], L, 2025, y) for y in ("latest", "asked")], [{"area": (40*ha, 0), "year": 2024}, {"area": no(4), "year": M}])
eq("11.7", a.ever_cropped(4, 1, [2025], None, 2025, "latest"), {"area": no(1), "year": M})
eq("11.8-9", [why(a.ever_cropped, 4, 1, y, None, 2025, "asked") for y in (list(range(2000, 2101)), list(range(2000, 2100)), [1999], [1999, 1999])], ["Size", "accepted", "Range", "Size"])
s3 = lambda W, w, every=0, second="less": why(a.cropping_worse, W, w, [(1, 0, 0)], [(1, 0, 0, 0, every)], 1, second)
eq("13", [s3(4, 1, -1), s3(0, 1), s3(200000, 1), s3(200000, 300000)], ["Range", "Argument", "Size", "Argument"])
eq("13 area", [why(a.tree_cover, 4, 1, [(1, x)], [], p) for x, p in ((10**14, 75), (10**14 + 1, 75), (-1, 75), (-1, 101))], ["accepted", "Range", "Range", "Argument"])
eq("13 fires", why(a.upstream_and_fires, 4, 1, [(1, [2])], [(1, -1)], 1), "Range")

km = 1000
D = [(11, km, 2*km, 3*km, 4*km), (13, km, M, 2*km, M)]
v3 = lambda W, w, g="skip", people=None: b.villages(W, w, [(1, [0, 11, 11, 13])], D, None, people, "all", "first", g)
eq("2/3.8", v3(4, 1)["bank"], (3*km, 0, 1, 2))
eq("2/4.6", b.features(3, 2, [(9, 1, 1), (1, 0, M)]), {"numbers": [(0, 0)] * 3, "flags": [(0, 0)] * 3, "sectors": [(0, 0)] * 2, "without": (0, 0)})
f = b.features(3, 2, [(1, 0, 2), (2, 1, 1)])
eq("2/4.7", [f["flags"], f["numbers"], f["sectors"], f["without"]], [[(0, 0), (1, 0), (0, 0)]] * 2 + [[(1, 0), (0, 0)], (0, 0)])
H, Z = [(1, 700*km, 800*km, 750*km), (2, 600*km, 640*km, 610*km)], [(1, 0), (2, 0), (3, ha)]
eq("2/5.7", [(r["mean"], r["relative"]) for r in (b.relief(3, H, Z, "area", g) for g in ("skip", "strict"))], [((M, 5, 2, 3), [no(5), no(5), no(2)]), ((M, 2, 2, 3), [no(2)] * 3)])
eq("2/5.8", b.relief(1, [(1, 5*km, 8*km, 20*km)], None, "equal", "skip"), {"relief": [(3*km, 0)], "mean": (20*km, 0, 1, 1), "relative": [(0, 0)]})
eq("2/7 W", [why(v3, 0, 1), why(b.features, 0, 2, []), why(b.relief, 0, [], None, "equal", "skip"), why(v3, 200000, 1), why(v3, 200000, 300000)], ["Argument", "Size", "Size", "Size", "Argument"])
eq("2/7", [why(v3, 4, 1, "none"), why(v3, 4, 1, "skip", [(11, -1)])] + [why(b.relief, 3, H, [(1, -1)], w, "skip") for w in ("area", "equal")], ["Argument", "Range", "Range", "accepted"])
print(count, "checks,", bad, "different")
