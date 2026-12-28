# The examples of rule_1.md and rule_2.md: answers written down from the words, against rule.py.
import sys
sys.dont_write_bytecode = True
from rule import *
ha, km = 10**8, 1000
bad = count = 0
def eq(name, got, want):
    global bad, count
    count += 1
    if got != want:
        bad += 1; print("DIFFERENT", name, got, want)
one = lambda **f: [(1, f)]

L = [(1, {"x": 50}), (2, {"x": M}), (3, {"x": 7}), (3, {"x": 8}), (4, {"x": 6}), (4, {"x": 6}), (9, {"x": 1})]
eq("2.1", [cell(L, w, "x") for w in (1, 2, 3, 4)], [(50, 0), (M, 4), (M, 3), (6, 0)])
eq("2.2", cell([], 1, "x"), (M, 2)); eq("2.3", cell(None, 1, "x"), (M, 1))
eq("2.4", [read(x, [-1, -9999]) for x in (0, -1, -9999, None)], [0, M, M, M])
eq("2.5", [write([0, M], -9999), write([0, M], None)], [[0, -9999], [0, None]]); eq("2.6", write([-1, M], -1), "Clash")

def c3(fb, fs, ds, td, ts, al, extra=0, gone=False):
    s = lambda v: M if v == M else v * ha
    f = one(fb=s(fb), fs=s(fs) + extra if fs != M else M); c = None if gone else one(ds=s(ds), td=s(td), ts=s(ts), all=s(al))
    return worse(f, c, 1), low_yield(f, c, 1, "all"), low_yield(f, c, 1, "less")
b4, n1 = (M, 4), (M, 1)
eq("3.1", c3(1, 2, 3, 4, 5, 20), ((15*ha, 0), (0, 0), (0, 0))); eq("3.2", c3(1, M, 3, 4, 5, 20), (b4, b4, b4))
eq("3.3", c3(10, 20, 31, 0, 0, 31), ((61*ha, 0), (0, 0), (0, 0))); eq("3.4", c3(10, 20, 10, 10, 10, 31, 1), ((60*ha + 1, 0), (1, 0), (0, 0)))
eq("3.5", c3(20, 20, 10, 10, 11, M), ((71*ha, 0), b4, (1, 0))); eq("3.6", c3(1, 2, 0, 0, 0, 0, gone=True), (n1, n1, n1))
eq("3.7", c3(0, 0, 0, 0, 0, 0), ((0, 0), (0, 0), (0, 0)))

t4 = lambda d, f=0: trees_change(one(up=0), one(down=d, farm=f), 1)
eq("4.1", t4(10*ha)[3], (75*ha//10, 0)); eq("4.2", t4(2)[3], (2, 0)); eq("4.3", t4(0)[3], (0, 0)); eq("4.4", t4(M, 3*ha)[1:], (b4, (3*ha, 0), b4))

eq("5.1-3", [code("Hard-Rock", "aquifer"), code(" Semi_ Critical ", "groundwater"), code("SAND", "texture")], [(0, 0), (1, 0), (0, 0)])
eq("5.4", [code("Clay (heavy)", "texture"), code("Clay heavy", "texture")], [(3, 0), (M, 6)])
eq("5.5", [code(x, "aquifer") for x in (None, "", "--", "No Data")], [b4] * 4); eq("5.6", code("Basalt", "aquifer"), (M, 6)); eq("5.7", landform(-1), (M, 6))

def m6(A, xs, gaps="skip"): return mean_share(one(A=A, **{f"y{i}": x for i, x in enumerate(xs)}), 1, [f"y{i}" for i in range(len(xs))], gaps)
s6 = lambda A, C: cropped_share(one(A=A), one(C=C), 1)
eq("6.1", m6(100*ha, [10*ha, 20*ha, 30*ha]), ((2000, 0), 3, 3)); eq("6.2", m6(100*ha, [10*ha, M, 30*ha]), ((2000, 0), 2, 3)); eq("6.2 strict", m6(100*ha, [10*ha, M, 30*ha], "strict"), (b4, 2, 3))
eq("6.3", m6(100*ha, [M, M]), (b4, 0, 2)); eq("6.4", m6(100*ha, []), ((M, 5), 0, 0)); eq("6.5", m6(0, [1, M]), ((M, 5), 1, 2))
eq("6.6-8", [s6(3*ha, ha), s6(200*ha, ha//100), s6(90*ha, M)], [(3333, 0), (1, 0), b4])

u = lambda l: upstream(one(up=l), 1)
eq("7.1-4", [u([2, 3]), u([2, 2, 1]), u([]), u(M)], [(2, 0), (1, 0), (0, 0), b4])
eq("7.5-7", [fires(one(fires=150), 1, 1), fires(one(fires=M), 1, 1), fires(one(fires=M), 1, 0), fires(None, 1, 1), fires(None, 1, 0)], [(150, 0), (0, 0), b4, n1, n1])

V = [200000 + 10000 * i for i in range(11)]
def l8(v, edge, t=280000, C=100*ha):
    r = low([(1, {**dict(enumerate(v)), "C": C})], 1, t, edge); return [x[0] if not x[1] else ("M", x[1]) for x in r]
eq("8.1", [l8(V, "with"), l8(V, "below")], [[8000, 80, 90, 80*ha], [8000, 70, 80, 80*ha]])
eq("8.2", [l8(V, e, 285000) for e in ("with", "below")], [[8500, 80, 90, 85*ha]] * 2); eq("8.3", l8([v + 81000 for v in V], "with"), [0, 0, 5, 0])
eq("8.4", [l8([280000] * 11, e) for e in ("with", "below")], [[10000, 95, 100, 100*ha], [0, 0, 5, 0]])
eq("8.5", [l8([v + 80000 for v in V], e)[:3] for e in ("with", "below")], [[500, 5, 10], [0, 0, 5]])
eq("8.6", [l8([v - 20000 for v in V], e)[:3] for e in ("with", "below")], [[10000, 95, 100], [9500, 90, 95]])
eq("8.7", l8(V[:2] + [M] + V[3:], "with"), [("M", 4)] * 4); eq("8.8", l8(V[:2] + [205000] + V[3:], "with"), [("M", 5)] * 4)
eq("8.9", l8(V, "with", C=M), [8000, 80, 90, ("M", 4)])

t9 = lambda v, d=5*ha, gaps="skip": tree_mean([(1, dict(zip((2017, 2018, 2019), v)))], one(d=d, g=0), 1, gaps)
eq("9.1", t9([30*ha, 60*ha, 90*ha]), ((60*ha, 0), 3, 3, (833, 0), (0, 0))); eq("9.2", t9([30*ha, M, 90*ha]), ((60*ha, 0), 2, 3, (833, 0), (0, 0)))
eq("9.2 strict", t9([30*ha, M, 90*ha], gaps="strict"), (b4, 2, 3, b4, b4)); eq("9.3", t9([0, 0, 0]), ((0, 0), 3, 3, (M, 5), (M, 5)))
eq("9.4", t9([30*ha, 60*ha, 90*ha], M), ((60*ha, 0), 3, 3, b4, (0, 0))); eq("9.5", t9([1, 1, 0], 1), ((1, 0), 3, 3, (15000, 0), (0, 0)))
eq("10", [streams(one(len=l), 1) for l in ([1500000, 250000], [], [1500000, M], M)], [(1750000, 0), (0, 0), b4, b4])
def e11(ys, s, how): return ever([(1, {**ys, "s": s})], 1, list(ys), 2025, how)
eq("11.1", e11({2025: 50*ha}, 10000, "asked"), ((50*ha, 0), 2025)); eq("11.2", [e11({2024: 40*ha}, M, h) for h in ("asked", "latest")], [(b4, M), ((40*ha, 0), 2024)])
eq("11.3", e11({}, 750000, "latest"), ((75*ha, 0), 0)); eq("11.4", e11({2025: 0}, 7, "asked"), ((0, 0), 2025)); eq("11.5", [e11({2026: 60*ha}, M, h) for h in ("asked", "latest")], [(b4, M)] * 2)
w = lambda l: [x[0] if not x[1] else ("M", x[1]) for x in weeks(one(labels=l), 1)]
eq("12", [w([0, 1, 2, 3, 3]), w([]), w([0, -1, 2, M]), w(M)], [[1, 1, 1, 2, 0], [("M", 5)] * 5, [1, 0, 1, 0, 2], [("M", 4)] * 5])

d = lambda *x: dict(zip("abco", [M if v == M else v * km for v in x]))
D = [(11, d(1, 2, 3, 4)), (12, d(7, 8, 9, 10)), (13, d(1, M, 2, M))]
A = [(11, {"l": 10, "s": M}), (12, {"l": 1, "s": 2})]
q = lambda vs, *a, **k: villages(one(villages=vs), D, A, None, 1, *a, **k)
T = [11, 12, 13]
eq("2/3.1", [q(T, "bank", "first"), q(T, "bank", "first", of="any")], [((3*km, 0), 1, 3), ((km, 0), 1, 3)])
eq("2/3.2", [q(T, "bank", "largest"), q(T, "bank", "largest", of="any")], [((9*km, 0), 2, 3), ((7*km, 0), 2, 3)])
eq("2/3.3", [q(T, "coop", "largest"), q(T, "coop", "largest", gaps="strict")], [((10*km, 0), 2, 3), (b4, 2, 3)])
eq("2/3.4", q([13, 11], "bank", "first"), (b4, 0, 2)); eq("2/3.5", q([0, 11, 11], "coop", "largest"), ((4*km, 0), 1, 1))
eq("2/3.6", [q(x, "coop", "largest") for x in ([14], [], M)], [((M, 2), 0, 1), ((M, 5), 0, 0), (b4, 0, 0)]); eq("2/3.7", q([11, 12], "animals", "largest"), ((5, 0), 1, 2))

o = lambda *x: [(v, 0) for v in x]
eq("2/4.1", features([(1, 1, 2), (1, 1, M), (3, 1, 1), (9, 1, 1)], 3, 2), (o(1, 0, 1), o(2, 0, 1), o(1, 1, 1))); eq("2/4.2", features([(1, 1, 2), (2, 0, M)], 3, 2), (o(1, 0, 0), o(1, 0, 0), o(0, 1, 0)))
eq("2/4.3", features([(1, 0, M), (2, 0, M), (3, 0, M)], 3, 2), ([n1] * 3,) * 3); eq("2/4.4", features([], 3, 2), (o(0, 0, 0),) * 3); eq("2/4.5", features(None, 3, 2), ([n1] * 3,) * 3)

h = lambda *r: [(i + 1, dict(zip(("lo", "hi", "m"), [v * 1000 for v in x]))) for i, x in enumerate(r)]
H, n2, Z = h((700, 800, 750), (600, 640, 610)), (M, 2), [(1, {"A": 3*ha}), (2, {"A": ha}), (3, {"A": ha})]
rl = [(100000, 0), (40000, 0), n2]
eq("2/5.1", heights(H, None, 3, "equal", "skip"), (rl, (680000, 0), 2, 3, [(70000, 0), (-70000, 0), n2])); eq("2/5.2", heights(H, None, 3, "equal", "strict"), (rl, n2, 2, 3, [n2] * 3))
eq("2/5.3", heights(H, Z, 3, "area", "skip"), (rl, (715000, 0), 2, 3, [(35000, 0), (-105000, 0), n2]))
eq("2/5.4", heights(h((0, 0, 3), (0, 0, -3)), None, 2, "equal", "skip")[1:], ((0, 0), 2, 2, [(3000, 0), (-3000, 0)]))
eq("2/5.5", heights([(1, {"lo": 0, "hi": 0, "m": 1}), (2, {"lo": 0, "hi": 0, "m": 2})], None, 2, "equal", "skip")[1:], ((2, 0), 2, 2, [(0, 0), (1, 0)])); eq("2/5.6", heights(h((5, 4, 4)), None, 1, "equal", "skip")[0], [(M, 5)])

src = [(101, 9), (102, 9), (103, 10), (104, M), (105, 10), (M, 77), (301, 77), (0, 9)]
eq("2/6.1", panchayats([101, 103, 104, 200], src), ([(1, 101, 9), (2, 102, 9), (1, 103, 10), (2, 105, 10), (3, 104, M), (3, 200, M)], 0, 0))
eq("2/6.2", panchayats([101, M, 0], src), ([(1, 101, 9), (2, 102, 9)], 2, 0))
eq("2/6.3", panchayats([101, 101], src + [(101, 10)]), ([(1, 101, 9), (2, 102, 9), (1, 101, 10), (2, 103, 10), (2, 105, 10)], 0, 1))
eq("2/6.4", panchayats([200, 200], []), ([(3, 200, M)], 0, 0)); eq("2/6.5", panchayats([], src), ([], 0, 0))
eq("2.7", [read(x, [-1]) for x in (M, 5)], [M, 5])
eq("5.8", [code("Hard\tRock", "aquifer"), code("Hard\u00a0Rock", "aquifer")], [(0, 0), (M, 6)])
eq("6.9", [m6(0, [M, M]), s6(0, M)], [((M, 5), 0, 2), b4]); eq("6.10", m6(M, [10*ha, M]), (b4, 1, 2))
two = [(1, {"A": 100*ha, "a": 10*ha, "b": x*ha}) for x in (20, 30)]
eq("6.11", [mean_share(two, 1, ["a", "b"], g) for g in ("skip", "strict")], [((1000, 0), 1, 2), ((M, 3), 1, 2)])
eq("7.8", u([0, -5, 9]), (3, 0)); eq("8.10", l8(V[:2] + [205000] + V[3:], "with", C=M), [("M", 5)] * 3 + [("M", 4)])
two = [(1, {2024: 40*ha, 2025: x*ha, "s": M}) for x in (50, 60)]
eq("11.6", [ever(two, 1, [2024, 2025], 2025, h_) for h_ in ("latest", "asked")], [((40*ha, 0), 2024), (b4, M)]); eq("11.7", ever(None, 1, [2025], 2025, "latest"), (n1, M))
eq("2/3.8", q([0, 11, 11, 13], "bank", "first"), ((3*km, 0), 1, 2))
eq("2/4.6", features([(9, 1, 1), (1, 0, M)], 3, 2), (o(0, 0, 0),) * 3); eq("2/4.7", features([(1, 0, 2), (2, 1, 1)], 3, 2), (o(0, 1, 0), o(0, 1, 0), o(1, 0, 0)))
Z0 = [(1, {"A": 0}), (2, {"A": 0}), (3, {"A": ha})]
eq("2/5.7", [heights(H, Z0, 3, "area", g)[1:] for g in ("skip", "strict")], [((M, 5), 2, 3, [(M, 5), (M, 5), n2]), (n2, 2, 3, [n2] * 3)])
eq("2/5.8", heights(h((5, 8, 20)), None, 1, "equal", "skip"), ([(3000, 0)], (20000, 0), 1, 1, [(0, 0)]))
print(count, "checks,", bad, "different")
