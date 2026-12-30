#!/usr/bin/env python3
"""examples.py PROGRAM: the worked examples of sections 2 to 4 and 9 of rule_1.md, with their answers written out; which cells each figure names, in their order, with
every one of them missing and every two; what can change a figure, with an answer that differs on both sides; every limit with the numbers beside it; refusals, alone and two at once; and
questions made by chance that model.py answers too. Ends with 1 when an answer is another one. `examples.py PROGRAM written` asks only those whose answers stand here."""
import itertools, os, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model as m
A14, CRIT, text = m.A14, m.CRIT, m.text; LAYER, LINE, DIFFER, BLANK, NONE = [(None, i) for i in range(1, 6)]
asked = []  # (group, name, line, answer)
def ask(group, name, l, want): asked.append((group, name, text(l) if isinstance(l, list) else l, want if isinstance(want, str) else text(want)))
def flat(l): return [w for v in l for w in (v if isinstance(v, tuple) else (v, 0))]
class N(int): """A number that stands alone, without a reason."""
def out(*l): return [0] + [w for v in l for w in ([int(v)] if isinstance(v, N) else v if isinstance(v, tuple) else (v, 0))]
def ns(*l): return [N(v) for v in l]

# {1 Section 2}
def wide(s, plains=0, slopes=0): """The 17 cells of a watershed from its area and its 14 shares."""; return [s[0], plains, slopes, *s[1:]] if len(s) == 15 else s
def line(section, *args, sheds): """As in model.py, but that a watershed of section 2 can be without its shares of plains and slopes, and [over] is whole when it is not said."""; return m.line(section, *args, *([1] * (4 - len(args)) if section == 2 else []), sheds=[wide(s) for s in sheds] if section == 2 else sheds)
W1 = [1, 100_000, 20_000, 400_000, 100_000, 50_000, 30_000, 0, 50_000, 0, 10_000, 200_000, 40_000, 100_000, 0]
W2 = [3] + [LINE] * 7 + [90_000, 4_000, 30_000, 400_000, 80_000, 60_000, 20_000]
def but(l, **at): l = list(l); [l.__setitem__(int(i[1:]), v) for i, v in at.items()]; return l
def land(name, sheds, slopes, plains, ks, farms, gaps=1, absent=1, single=1, over=1, g='examples of the rule'): ask(g, name, line(2, gaps, absent, single, over, sheds=sheds), out(*slopes, *plains, *ns(*ks), *farms))
def rule_2():
    S, P = [25_000, 5_000, 100_000, 45_000], [80_000, 3_000, 25_000, 435_000]
    land('2.1', [W1, W2], S, P, [2] * 8, [180_000, 300_000, 0, 480_000]); land('2.2', [W1, W2], S, P[:3] + [505_000], [2] * 8, [180_000, 340_000, 0, 560_000], single=0)
    land('2.3', [W1, W2], [100_000, 20_000, 400_000, 180_000], P, [1] * 4 + [2] * 4, [180_000, 300_000, LINE, 480_000], absent=0)
    land('2.3 strict', [W1, W2], [LINE] * 4, P, [1] * 4 + [2] * 4, [180_000, 300_000, LINE, 480_000], absent=0, gaps=0)
    land('2.4', [but(W1, _2=BLANK, _13=BLANK), W2], [25_000, 0, 100_000, 45_000], P[:3] + [480_000], [2, 1, 2, 2, 2, 2, 2, 1], [180_000, BLANK, 0, 480_000])
    land('2.5', [but(W1, _0=BLANK), W2], [0] * 4, [90_000, 4_000, 30_000, 480_000], [1] * 8, [180_000, 300_000, 0, 480_000]); land('2.5 strict', [but(W1, _0=BLANK), W2], [BLANK] * 4, [BLANK] * 4, [1] * 8, [180_000, 300_000, 0, 480_000], gaps=0)
    land('2.6', [[1] + [0] * 3 + [100_049] * 3 + [0] * 8], [0, 0, 0, 300_147], [0] * 4, [1] * 8, [300_147, 0]); land('2.7', [[5, 1] + [0] * 13, [5, 2] + [0] * 13], [2, 0, 0, 0], [0] * 4, [2] * 8, [0] * 4)
    land('2.8', [but(W1, _0=0)], [NONE] * 4, [NONE] * 4, [1] * 8, [180_000, 300_000])
    Z = [0] * 14; T = lambda v: [0, 0, v, 0]; one, two = [100, 100_000, 100_000, 0, 0, 500_000] + [0] * 11, [100, 600_000, 200_000] + Z; lost = but(one, _2=BLANK); none = but(one, _1=0, _2=0); X = [0] * 4
    land('2.9', [one, two], T(250_000), X, [2] * 8, X); land('2.9 parts', [one, two], T(100_000), X, [2] * 8, X, over=0); land('2.10', [lost, two], X, X, [1] * 8, X, over=0); land('2.10 strict', [lost, two], [BLANK] * 4, [BLANK] * 4, [1] * 8, X, over=0, gaps=0)
    land('2.10 whole', [lost, two], T(250_000), X, [2] * 8, X); land('2.11', [none, two], X, X, [2] * 8, X, over=0); land('2.12', [none], [NONE] * 4, [NONE] * 4, [1] * 8, [0, 0], over=0)
def more_2():
    g = 'section 2, more'; Z = [1] + [0] * 14
    # Each share alone: the figure and the farmland in which it is, and no other.
    for i in range(1, 15):
        s = but(Z, **{f'_{i}': 6}); side, k = divmod(i - 1, 7)
        for single in (0, 1):
            means = [[0] * 4, [0] * 4]; farm = [0, 0]
            if k < 3: means[side][k] = 2
            elif not (single and side and k == 4): means[side][3] = 2; farm[side] = 6
            land(f'share {i} alone, single {single}', [but(s, _0=5), but(Z, _0=10)], *means, [2] * 8, farm + [0, 0], single=single, g=g)
            for absent in (0, 1):  # a share without a line, or blank: only the first is read as 0
                for c in (LINE, BLANK):
                    known = c == LINE and absent; means = [[2] * 3 + [8], [2] * 3 + [8 - 2 * single]]; farm = [24, 24 - 6 * single]; ks = [2] * 8; in_farm = k >= 3 and not (single and side and k == 4)
                    if k < 3: means[side][k] = 0; ks[4 * side + k] = 2 if known else 1
                    elif in_farm: means[side][3] -= 2 if known else means[side][3]; farm[side] = farm[side] - 6 if known else c; ks[4 * side + 3] = 2 if known else 1
                    land(f'share {i} {c[1]}, absent {absent}, single {single}', [but([5] + [6] * 14, **{f'_{i}': c}), but(Z, _0=10)], *means, ks, farm + [0, 0], absent=absent, single=single, g=g)
    land('an area without a line is not read as 0', [but(Z, _0=LINE, _1=9), but(Z, _1=4)], [4, 0, 0, 0], [0] * 4, [1] * 8, [0] * 4, g=g); land('the same, strict', [but(Z, _0=LINE, _1=9), but(Z, _1=4)], [LINE] * 4, [LINE] * 4, [1] * 8, [0] * 4, gaps=0, g=g)
    land('means below and at a half', [[1, 1] + [0] * 6 + [1] + [0] * 6, [2, 0] + [0] * 6 + [1] + [0] * 6, but(Z, _0=1)], [0, 0, 0, 0], [1, 0, 0, 0], [3] * 8, [0] * 6, g=g)
    land('the farmland is weighed with the area', [but(Z, _0=3, _4=10), but(Z, _0=1, _11=20)], [0, 0, 0, 8], [0, 0, 0, 5], [2] * 8, [10, 0, 0, 20], g=g)
    land('a farmland with a gap is left out with skip, and its crops are not', [but(Z, _4=LAYER, _5=50), but(Z, _4=10)], [0, 0, 0, 10], [0] * 4, [2, 2, 2, 1] + [2] * 4, [LAYER, 0, 10, 0], g=g)
    land('nothing is used: the first reason', [but(Z, _1=BLANK), but(Z, _1=LAYER)], [BLANK, 0, 0, 0], [0] * 4, [0] + [2] * 7, [0] * 4, g=g)
    land('the share is named before the area', [but(Z, _0=LAYER, _1=BLANK, _8=DIFFER)], [BLANK, LAYER, LAYER, LAYER], [DIFFER, LAYER, LAYER, LAYER], [0] * 8, [0, 0], g=g)
    land('area 0 beside an area', [but(Z, _0=0, _1=9), but(Z, _1=4)], [4, 0, 0, 0], [0] * 4, [2] * 8, [0] * 4, g=g); land('all the land is farmland, four times', [[1, 0, 0, 0] + [10 ** 6] * 4 + [0] * 3 + [10 ** 6] * 4], [0, 0, 0, 4 * 10 ** 6], [0, 0, 0, 3 * 10 ** 6], [1] * 8, [4 * 10 ** 6, 3 * 10 ** 6], g=g)

def more_weights():
    g = 'section 2, weights'; X = 10 ** 6; Z = [0] * 14; O = [0] * 4; T = lambda v: [v, 0, 0, 0]; s = lambda area, plains, slopes, v: [area, plains, slopes, v] + Z[1:]
    # The weight is a whole number and is not rounded, however small or large it is: 1 and 3 millionths of a unit, and 2 . 10^20 of them.
    land('weights below one unit', [s(1, 1, 0, 4), s(1, 2, 1, 8)], T(7), O, [2] * 8, O, over=0, g=g); land('a weight of 1 beside 10^20', [s(A14, X, 0, 3), s(1, 1, 0, X)], T(3), O, [2] * 8, O, over=0, g=g)
    land('weights of 2 . 10^20 and one less', [s(A14, X, X, 1), s(A14, X, X - 1, 0)], T(1), O, [2] * 8, O, over=0, g=g); land('the same, the other way round', [s(A14, X, X, 0), s(A14, X, X - 1, 1)], O, O, [2] * 8, O, over=0, g=g)
    land('plains and slopes above all of the area', [s(1, X, X, 6), s(1, X, 0, 0)], T(4), O, [2] * 8, O, over=0, g=g); land('the plains and slopes count for both sides', [but(s(1, 1, 0, 8), _10=8), s(1, 0, 3, 0)], T(2), T(2), [2] * 8, O, over=0, g=g)
    land('the area counts too', [s(3, 5, 5, 8), s(1, 5, 5, 0)], T(6), O, [2] * 8, O, over=0, g=g); land('a half goes up', [s(1, 1, 1, 1), s(2, 1, 0, 0)], T(1), O, [2] * 8, O, over=0, g=g)
    # Each of the three missing alone and each two, with each reason: the first in the order area, plains, slopes, never read as 0, and behind the reason of the share.
    for absent, gaps in itertools.product((0, 1), repeat=2):
        for i, j in itertools.combinations_with_replacement(range(3), 2):
            for c, d in itertools.product((LAYER, LINE, DIFFER, BLANK, NONE), repeat=2):
                for over in (0, 1):
                    first_ = but(s(2, 5, 5, 8), **{f'_{j}': d, f'_{i}': c}); lost = not over or i == 0; used = T(4) if not lost else O if gaps else [c] * 4
                    land(f'{i} and {j} missing with {c[1]} and {d[1]}, absent {absent}, gaps {gaps}, over {over}', [first_, s(2, 5, 5, 0)], used, O if gaps or not lost else [c] * 4, [1 if lost else 2] * 8, O, absent=absent, gaps=gaps, over=over, g=g)
    for i in range(3): land(f'the share is named before the weight, {i}', [but(s(1, 5, 5, BLANK), **{f'_{i}': LAYER})], [BLANK, LAYER, LAYER, LAYER], [LAYER] * 4, [0] * 8, [0, 0], over=0, g=g)
    for a, p, q in ((0, 5, 5), (5, 0, 0), (0, 0, 0)): land(f'no weight, {a} {p} {q}', [s(a, p, q, 8)], [NONE] * 4, [NONE] * 4, [1] * 8, [0, 0], over=0, g=g); land(f'no weight beside one, {a} {p} {q}', [s(a, p, q, 8), s(1, 1, 0, 2)], T(2), O, [2] * 8, O, over=0, gaps=0, g=g)
    land('a weight of 0 from the area, and plains that are not known', [s(0, BLANK, 5, 8), s(1, 1, 0, 2)], [BLANK] * 4, [BLANK] * 4, [1] * 8, O, over=0, gaps=0, g=g)
    land('the plains of the eleventh of 11 watersheds', [s(1, 1, 0, 0)] * 10 + [s(1, 10, 0, 4)], T(2), O, [11] * 8, [0] * 22, over=0, g=g); land('the slopes of the eleventh of 11 watersheds', [s(1, 1, 0, 0)] * 10 + [s(1, 0, 10, 4)], T(2), O, [11] * 8, [0] * 22, over=0, g=g)
    land('the slopes of the eleventh are missing, strict', [s(1, 1, 0, 0)] * 10 + [s(1, 10, BLANK, 4)], [BLANK] * 4, [BLANK] * 4, [10] * 8, [0] * 22, over=0, gaps=0, g=g)
    # A watershed without a line of the terrain has none of the three: that is a gap, and no weight of 0. One is left, with the weight 1 and the share 2.
    gone = [LINE] * 3 + [8] + Z[1:]; left = s(1, 1, 0, 2)
    for absent in (0, 1):
        land(f'no line for all three, absent {absent}, strict', [gone, left], [LINE] * 4, [LINE] * 4, [1] * 8, O, over=0, absent=absent, gaps=0, g=g); land(f'no line for all three, absent {absent}, skip', [gone, left], T(2), O, [1] * 8, O, over=0, absent=absent, g=g)
        land(f'no line for all three alone, absent {absent}', [gone], [LINE] * 4, [LINE] * 4, [0] * 8, [0, 0], over=0, absent=absent, g=g)
    # Weights 1 . (1 + 1) = 2 and 3 . (4 + 2) = 18 with parts, 1 and 3 with whole. Each share is 40 in the first and 0 in the second: 80 / 20 = 4, and 40 / 4 = 10.
    # The farmland is 160, or 120 without the crop outside kharif: 320 / 20 = 16 and 240 / 20 = 12, and 160 / 4 = 40 and 120 / 4 = 30. With all settings of the arguments.
    for gaps, absent, single, over in itertools.product((0, 1), repeat=4):
        v, w, x = (10, 40, 30) if over else (4, 16, 12)
        land(f'eight means, gaps {gaps}, absent {absent}, single {single}, over {over}', [[1, 1, 1] + [40] * 14, [3, 4, 2] + Z], [v] * 3 + [w], [v] * 3 + [x if single else w], [2] * 8, [160, 120 if single else 160, 0, 0], gaps=gaps, absent=absent, single=single, over=over, g=g)
    # Many watersheds: 299 weigh 1 and the last 301 with parts, 301 . 6 / 600 = 3.01; with whole all weigh 1, 600 / 300 = 2.
    land('the last of 300 watersheds, parts', [s(1, 1, 0, 0)] * 299 + [s(1, 301, 0, 6)], T(3), O, [300] * 8, [0] * 600, over=0, g=g); land('the last of 300 watersheds, whole', [s(1, 1, 0, 0)] * 299 + [s(1, 301, 0, 600)], T(2), O, [300] * 8, [0] * 600, g=g)

# {1 Section 3}
D1, D2, D3, D4 = [1, [3, 2, 2], [5, 0, 2], [0, 0, 2]], [2, [6, 0, 1], [6, 0, 1], [0, 0, 3]], [3, [0, 0, 4], [0, 0, 2], [6, 0, 0]], [4, [0, 0, 0], [0, 0, 0], [0, 0, 0]]
FOUR = [(1, 1, 2, N(3), 6, 3), (0, 1, 2, N(3), 5, 3), (0, 1, 1, N(3), 6, 3), (0, 0, 0, N(3), 0, 3)]
def dry(name, sheds, area, share, years, ks, signs, g='examples of the rule', gaps=1, unknown=1, weeks=5, edge=0, later=0, often=2, spell=2, among=1):
    ask(g, name, line(3, gaps, unknown, weeks, edge, later, often, spell, among, sheds=sheds), out(area, share, *years, *ns(*ks), *[v for s in signs for v in s]))
def rule_3():
    A = [D1, D2, D3, D4]; H = 500_000; dry('3.1', A, 1, 100_000, [H] * 3, [3] * 3, FOUR); dry('3.2 later', A, 1, 100_000, [333_333, 333_333, H], [3] * 3, FOUR, later=1)
    # Above 5 weeks for the count: watershed 1 has none, 2 two, 3 one.
    dry('3.2 edge', A, 0, 0, [H] * 3, [3] * 3, [(0, 1, 0, N(3), 6, 3), *FOUR[1:]], edge=1); dry('3.3', A, 1, 100_000, [300_000] * 3, [4] * 3, FOUR, among=0)
    B = [D1, [2, [6, BLANK, 1], *D2[2:]], D3, D4]; dry('3.4', B, 1, 100_000, [250_000, 250_000, 750_000], [2] * 3, [FOUR[0], (0, 0, 1, N(2), 5, 3), *FOUR[2:]])
    dry('3.4 strict, open', B, 1, 100_000, [BLANK] * 3, [2] * 3, [FOUR[0], (0, BLANK, BLANK, N(2), 5, 3), *FOUR[2:]], gaps=0, unknown=0)
    C = [[BLANK, *D1[1:]], D2, D3, D4]; dry('3.5', C, 0, 0, [400_000, 400_000, 600_000], [2] * 3, FOUR); dry('3.5 strict', C, BLANK, BLANK, [BLANK] * 3, [2] * 3, FOUR, gaps=0)
    E = [[1, [3, 2, BLANK], [5, 0, BLANK], [0, 0, BLANK]], D2, D3, D4]; dry('3.6', E, 0, 0, [H] * 3, [3] * 3, [(0, 1, 2, N(3), BLANK, BLANK), *FOUR[1:]]); dry('3.6 open', E, 0, 0, [H] * 3, [3] * 3, [(BLANK, 1, 2, N(3), BLANK, BLANK), *FOUR[1:]], unknown=0)
    dry('3.7', [[1, [5, 0, 2], [5, 0, 2], [0, 0, 2], [0, 0, 2], [0, 0, 2], [0, 0, 1]]], 0, 0, [10 ** 6] * 2 + [0] * 4, [1] * 6, [(0, 1, 2, N(6), 11, 6)])
    Q = [[1, [0, 0, 0]]]; dry('3.8', Q, 0, 0, [NONE], [0], [(0, 0, 0, N(1), 0, 1)]); dry('3.8 all', Q, 0, 0, [0], [1], [(0, 0, 0, N(1), 0, 1)], among=0)
    dry('3.9', [[0, [9, 0, 2], [9, 0, 2]]], 0, NONE, [NONE] * 2, [1] * 2, [(1, 1, 2, N(2), 4, 2)])
def more_3():
    g = 'section 3, more'; X = 10 ** 6; one = lambda name, shed, *a, **b: dry(name, [shed], *a, g=g, **b)
    # What is known and what is not of the two signs, with one year: T holds, F fails, and a reason. Both and one are written out, open and then fails.
    T, L, D = (5, 0), (0, 0), (DIFFER, 9); states = {'TT': (1, 1), 'TF': (0, 1), 'FT': (0, 1), 'FF': (0, 0), 'TM': (BLANK, 1), 'MT': (DIFFER, 1), 'FM': (0, BLANK), 'MF': (0, DIFFER), 'MM': (DIFFER, DIFFER)}
    closed = {'TM': (0, 1), 'MT': (0, 1), 'FM': (0, 0), 'MF': (0, 0), 'MM': (0, 0)}
    for s, (two, any_) in states.items():
        for unknown in (0, 1):
            both, some = closed.get(s, (two, any_)) if unknown else (two, any_); a, b = s; year = [*{'T': T, 'F': L, 'M': D}[a], {'T': 2, 'F': 1, 'M': BLANK}[b]]; n = {'T': 1, 'F': 0, 'M': DIFFER}[a]; k = N(a != 'M'); sp = (year[2],) * 2 if b == 'M' else (year[2], 1)
            for among in (0, 1):
                out_ = among and some == 0; hit = {'T': X, 'F': 0, 'M': DIFFER}[a]; w = some if among and isinstance(some, tuple) else NONE if out_ else hit
                one(f'{s}, unknown {unknown}, among {among}', [7, year], 7 if both == 1 else both, X if both == 1 else both, [w], [0 if out_ or isinstance(w, tuple) else 1], [(both, some, n, k, *sp)], often=1, unknown=unknown, among=among)
    # One missing hides the weeks and the area, which are missing too: the reason of one comes first, then the weeks, then the area.
    P = [7, [0, 0, BLANK], [LAYER, 0, BLANK]]; sg = (BLANK, BLANK, LAYER, N(1), BLANK, BLANK); H = [1, [9, 0, 9], [0, 0, 9]]
    dry('one is missing in one watershed, strict', [P, H], LAYER, LAYER, [LAYER, LAYER], [1, 1], [(LAYER, LAYER, *sg[2:]), (1, 1, 1, N(2), 18, 2)], g=g, gaps=0, unknown=0, often=1)
    dry('one is missing in one watershed, skip', [P, H], 1, 125_000, [X, 0], [1, 1], [(0, BLANK, 0, N(1), BLANK, BLANK), (1, 1, 1, N(2), 18, 2)], g=g, unknown=0, often=1)
    dry('all are looked at', [P, H], 1, 125_000, [125_000, 0], [2, 1], [(0, BLANK, 0, N(1), BLANK, BLANK), (1, 1, 1, N(2), 18, 2)], g=g, unknown=0, often=1, among=0)
    # Moderate is named before severe. In year 2 the weeks are missing for another reason than the count, and the sign is named first.
    one('two kinds of weeks missing', [3, [BLANK, LAYER, 9]], BLANK, BLANK, [BLANK], [0], [(BLANK, 1, BLANK, N(0), 9, 1)], unknown=0); one('sign, weeks and area missing', [DIFFER, [BLANK, 0, LINE], [LAYER, 0, LINE]], BLANK, BLANK, [BLANK] * 2, [0] * 2, [(BLANK, BLANK, BLANK, N(0), LINE, LINE)], unknown=0)
    # A watershed without a sign is left out also when its weeks or its area are missing, and one with a sign is not.
    N0 = [BLANK, [0, 0, 0], [DIFFER, 0, 0]]
    dry('left out with all its gaps', [N0, H], BLANK, BLANK, [X, 0], [1, 1], [(0, 0, DIFFER, N(1), 0, 2), (1, 1, 1, N(2), 18, 2)], g=g, gaps=0, unknown=1, often=1)
    dry('looked at with all its gaps', [N0, H], BLANK, BLANK, [BLANK, DIFFER], [1, 1], [(0, 0, DIFFER, N(1), 0, 2), (1, 1, 1, N(2), 18, 2)], g=g, gaps=0, unknown=1, often=1, among=0)
    # The years are not mixed up, nor the two kinds of weeks, nor the two tests of the weeks.
    Y3 = [1, [4, 1, 9], [6, 0, 9], [1, 3, 9]]
    for e, l, c, ys in ((0, 0, 2, (X, X, 0)), (1, 0, 1, (X, X, 0)), (0, 1, 2, (0, X, 0)), (1, 1, 1, (0, X, 0))): one(f'edge {e}, later {l}', Y3, 1, X, ys, [1] * 3, [(1, 1, c, N(3), 27, 3)], edge=e, later=l, often=1)
    for often in range(4): one(f'2 of 3 years, often {often}', Y3, *((1, X) if often <= 2 else (0, 0)), [X, X, 0], [1] * 3, [(int(often <= 2), 1, 2, N(3), 27, 3)], often=often)
    Q4 = [1, [0, 0, 6], [0, 0, 7], [0, 0, 7], [0, 0, 7]]; one('a mean of 27 / 4 is at least 6', Q4, 1, X, [0] * 4, [1] * 4, [(1, 1, 0, N(4), 27, 4)], often=0, spell=6); one('a mean of 27 / 4 is not 7', Q4, 0, 0, [NONE] * 4, [0] * 4, [(0, 0, 0, N(4), 27, 4)], often=1, spell=7)
    one('a count of 0 is enough for often 0, and a mean of 0 for spell 0', [3, [0, 0, 0]], 3, X, [0], [1], [(1, 1, 0, N(1), 0, 1)], often=0, spell=0)
    one('a known spell in a year without weeks', [3, [BLANK, 0, 4], [0, 0, BLANK]], 0, 0, [BLANK, 0], [0, 1], [(0, 1, 0, N(1), 4, 1)], often=1)
    dry('shares with a half', [[1, [9, 0, 9]], [1_999_999, [0, 0, 9]]], 1, 1, [1], [2], [(1, 1, 1, N(1), 9, 1), (0, 1, 0, N(1), 9, 1)], g=g, often=1); dry('shares below a half', [[1, [9, 0, 9]], [2_000_000, [0, 0, 9]]], 1, 0, [0], [2], [(1, 1, 1, N(1), 9, 1), (0, 1, 0, N(1), 9, 1)], g=g, often=1)

# {1 Section 4}
A, B, C = [[31, 31, 100]] * 5, [[30, 31, 100]] * 5, [[v // 2, v * 4 // 10, v] for v in (100, 80, 60, 40, 20)]
def pond(name, sheds, share, area, each, k, waters, g='examples of the rule', gaps=1, unknown=0, crit=CRIT, c=30, d=100, dry=0):
    ask(g, name, line(4, gaps, unknown, crit, c, d, dry, sheds=sheds), out(share, area, *[v for s in each for v in s], N(k), *[v for s in waters for v in s]))
def rule_4():
    X = 10 ** 6; a, b, c = (310_000, 310_000, 0), (300_000, 310_000, 0), (500_000, 400_000, -1); once = [[0] * 3] * 2 + [[5] * 3] + [[0] * 3] * 2
    pond('4.1', [[1, *A], [1, *B], [2, *C]], 250_000, 1, [(100, 1), (66, 0), (67, 0)], 3, [a, b, c]); pond('4.2', [[1, *once]], X, 1, [(100, 1)], 1, [(X, X, 0)]); pond('4.2 zero', [[1, *once]], 0, 0, [(33, 0)], 1, [(200_000, 200_000, 0)], dry=1)
    G = [[31, 31, 100], [BLANK, 31, 100], *A[2:]]; pond('4.3', [[1, *G]], X, 1, [(100, 1)], 1, [a]); pond('4.3 strict', [[1, *G]], BLANK, BLANK, [(BLANK, BLANK)], 0, [(BLANK, 310_000, 0)], gaps=0)
    H = [[31, 31, 100], [31, 31, BLANK], *A[2:]]; pond('4.4', [[1, *H], [3, *A]], X, 3, [(NONE, NONE), (100, 1)], 1, [(310_000, 310_000, NONE), a]); pond('4.4 fails', [[1, *H], [3, *A]], 750_000, 3, [(67, 0), (100, 1)], 2, [(310_000, 310_000, NONE), a], unknown=1)
    pond('4.5', [[BLANK, *A], [3, *B]], 0, 0, [(100, 1), (66, 0)], 1, [a, b]); pond('4.6', [[1] + [[3_000_001, 3_000_001, 10_000_000]] * 5], X, 1, [(100, 1)], 1, [(300_000, 300_000, 0)])
    Z = [1] + [[LINE] * 3] * 5; pond('4.7', [Z], LINE, LINE, [(LINE, LINE)], 0, [(LINE,) * 3]); pond('4.7 fails', [Z], 0, 0, [(0, 0)], 1, [(LINE,) * 3], unknown=1)
    E = [1] + [[0] * 3] * 5; pond('4.8', [E], NONE, NONE, [(NONE, NONE)], 0, [(NONE, NONE, 0)]); pond('4.8 zero', [E], 0, 0, [(33, 0)], 1, [(0, 0, 0)], dry=1)
def more_4():
    g = 'section 4, more'; X = 10 ** 6
    # Every outcome of the three tests, known: 31 or 30 of 100 for each season, and a whole surface that is steady, falls or grows.
    for r, z, t in itertools.product((1, 0), (1, 0), (0, -1, 1)):
        ys = [[(31 if r else 30) * w, (31 if z else 30) * w, 100 * w] for w in {0: (1,) * 5, -1: (5, 4, 3, 2, 1), 1: (1, 2, 3, 4, 5)}[t]]; s = 34 * r + 33 * z + 33 * (t != -1); f = int(s == 100)
        pond(f'rabi {r}, zaid {z}, trend {t}', [[7, *ys]], X * f, 7 * f, [(s, f)], 1, [(300_000 + 10_000 * r, 300_000 + 10_000 * z, t)], g=g)
    # Each of the three missing, alone and together, open and fails. A year with an unknown surface of one season does not touch the other. Without a trend for want of years the reason is 5.
    four = [[31, 31, 100]] * 4; no = lambda i, c: [[c if i == 0 else 31, c if i == 1 else 31, 100]] * 5
    for u_ in (0, 1):
        lost = lambda c, s: [((c, c) if not u_ else (s, 0))]; w = lambda c, v: (c, c) if not u_ else (v, v); q = lambda name, ys, c, s, waters: pond(f'{name}, unknown {u_}', [[2, *ys]], *w(c, 0), lost(c, s), u_, [waters], g=g, unknown=u_)
        q('no rabi', no(0, DIFFER), DIFFER, 66, (DIFFER, 310_000, 0)); q('no zaid', no(1, LAYER), LAYER, 67, (310_000, LAYER, 0)); q('four years', four, NONE, 67, (310_000, 310_000, NONE))
        q('no rabi and no zaid', [[BLANK, LAYER, 100]] * 5, BLANK, 33, (BLANK, LAYER, 0)); q('no zaid and no trend', [[31, LAYER, 100]] * 4, LAYER, 34, (310_000, LAYER, NONE)); q('no rabi and no trend', [[DIFFER, 31, 100]] * 4, DIFFER, 33, (DIFFER, 310_000, NONE))
    # The mean of shares is no share of sums, and it stands beside the limit as the exact fraction.
    M = [[2, 1, 3], [1, 2, 3], *[[1, 1, 2]] * 3]; pond('2/3 1/3 and halves is a half', [[1, *M]], 0, 0, [(33, 0)], 1, [(500_000, 500_000, 0)], g=g, c=1, d=2); pond('the same, limit 499 / 1000', [[1, *M]], X, 1, [(100, 1)], 1, [(500_000, 500_000, 0)], g=g, c=499, d=1000)
    pond('not the share of the sums', [[1, [9, 0, 10], [0, 9, 90], [0, 9, 90], [0, 9, 90], [0, 9, 90]]], 0, 0, [(33, 0)], 1, [(180_000, 80_000, 0)], g=g, c=18, d=100); pond('a third is above 333 / 1000 and not above 1 / 3', [[1] + [[1, 1, 3]] * 5], 0, 0, [(33, 0)], 1, [(333_333,) * 2 + (0,)], g=g, c=1, d=3)
    pond('a third above 333 / 1000', [[1] + [[1, 1, 3]] * 5], X, 1, [(100, 1)], 1, [(333_333,) * 2 + (0,)], g=g, c=333, d=1000)
    # Dry years: out or 0, a year with rabi and no whole surface, and one whose rabi alone is missing.
    D5 = [[8, 6, 10], [0, 0, 0], [0, 0, 0], [0, 0, 0], [8, 6, 10]]; pond('dry years are out', [[1, *D5]], X, 1, [(100, 1)], 1, [(800_000, 600_000, 0)], g=g); pond('dry years are 0', [[1, *D5]], 0, 0, [(67, 0)], 1, [(320_000, 240_000, 0)], g=g, dry=1)
    O5 = [[8, 6, 10], [9, 9, 0], [BLANK, 0, 0], [0, BLANK, 0], [8, 6, 10]]
    pond('rabi beside a whole of 0, out', [[1, *O5]], X, 1, [(100, 1)], 1, [(800_000, 600_000, 0)], g=g); pond('rabi beside a whole of 0, as 0', [[1, *O5]], 0, 0, [(67, 0)], 1, [(400_000, 300_000, 0)], g=g, dry=1)
    pond('no line is no dry year', [[1, [LINE] * 3, *A]], X, 1, [(100, 1)], 1, [(310_000, 310_000, 0)], g=g, dry=1)
    pond('a known year is dry, the others have gaps, strict', [[1, [0, 0, 0], [BLANK, 1, 1], *[[0, 0, 0]] * 4]], BLANK, BLANK, [(BLANK, BLANK)], 0, [(BLANK, 166_667, 0)], g=g, gaps=0, dry=1)
    pond('areas of which none is good', [[4, *B], [BLANK, *C]], 0, 0, [(66, 0), (67, 0)], 1, [(300_000, 310_000, 0), (500_000, 400_000, -1)], g=g); pond('area 0', [[0, *A]], NONE, 0, [(100, 1)], 1, [(310_000, 310_000, 0)], g=g)
    pond('the score before the area', [[LAYER, *no(1, DIFFER)], [1, *A]], DIFFER, DIFFER, [(DIFFER, DIFFER), (100, 1)], 1, [(310_000, DIFFER, 0), (310_000, 310_000, 0)], g=g, gaps=0)
    pond('the trend at its limit', [[1, *[[31, 31, w] for w in (100, 101, 102, 104, 103)]]], X, 1, [(100, 1)], 1, [(303_980, 303_980) + (0,)], g=g)
    pond('the trend at its limit, a smaller crit', [[1, *[[31, 31, w] for w in (104, 103, 102, 100, 101)]]], 0, 0, [(67, 0)], 1, [(303_980, 303_980) + (-1,)], g=g, crit=293_999_999)
    pond('the trend at its limit, just that crit', [[1, *[[31, 31, w] for w in (104, 103, 102, 100, 101)]]], X, 1, [(100, 1)], 1, [(303_980, 303_980) + (0,)], g=g, crit=294_000_000)

# {1 Which cells a figure names}  In their order, for two watersheds. With every two cells missing the first one named gives the reason, and a figure that names neither is as it was.
def named():
    g = 'named cells'; w = lambda size: [[s * size + i for i in range(size)] for s in (0, 1)]; tables = []
    for single in (0, 1):
        S = w(15); uses = lambda s, side: [[s[1 + 7 * side]], [s[2 + 7 * side]], [s[3 + 7 * side]], [c for i, c in enumerate(s[4 + 7 * side:8 + 7 * side]) if not (single and side and i == 1)]]
        figures = [[c for s in S for c in uses(s, side)[k] + [s[0]]] for side in (0, 1) for k in range(4)] + [None] * 8 + [uses(s, side)[3] for s in S for side in (0, 1)]
        tables.append((f'section 2, single {single}', lambda c, a=single: line(2, 0, 0, a, sheds=[c[:15], c[15:]]), [2] + [7] * 14 + [3] + [9] * 14, figures))
    # Section 3: the count, the mean spell, both signs, the area, and the years with [among] = all. Each watershed has both signs, with two years.
    S = w(7); weeks = lambda s, j: [s[1 + 3 * j], s[2 + 3 * j]]; count = lambda s: weeks(s, 0) + weeks(s, 1); spell = lambda s: [s[3], s[6]]; area = [c for s in S for c in count(s) + spell(s) + [s[0]]]
    figures = [area, area] + [[c for s in S for c in weeks(s, j) + [s[0]]] for j in (0, 1)] + [None] * 2 + [f for s in S for f in (count(s) + spell(s), 'one', count(s), None, spell(s), spell(s))]
    tables.append(('section 3', lambda c: line(3, 0, 0, 5, 0, 0, 1, 2, 0, sheds=[[s[0], s[1:4], s[4:]] for s in (c[:7], c[7:])]), [1, 5, 0, 2, 4, 3, 3] * 2, figures))
    S = w(16); season = lambda s, i: [c for j in range(5) for c in (s[1 + 3 * j + i], s[3 + 3 * j])]; whole = lambda s: s[3::3]; score = lambda s: season(s, 0) + season(s, 1) + whole(s)
    figures = [[c for s in S for c in score(s) + [s[0]]]] * 2 + [score(s) for s in S for _ in (0, 1)] + [None] + [f for s in S for f in (season(s, 0), season(s, 1), whole(s))]
    tables.append(('section 4', lambda c: line(4, 0, 0, CRIT, 30, 100, 0, sheds=[[s[0], *[s[i:i + 3] for i in range(1, 16, 3)]] for s in (c[:16], c[16:])]), [3] + [40, 50, 100] * 5 + [1] + [40, 30, 90] * 5, figures))
    for name, make, cells, figures in tables:
        base = m.reply(make(cells))[1:]; at = []; p = 0  # where each figure stands in the answer
        for f in figures: at.append(p); p += 1 if f is None else 2
        assert p == len(base)
        for i, j in itertools.combinations_with_replacement(range(len(cells)), 2):
            for a, b in ((4, 1), (1, 4)):
                gone = {i: a, j: b} if i != j else {i: a}; want = list(base); c = [(None, gone[x]) if x in gone else v for x, v in enumerate(cells)]
                for f, p in zip(figures, at):
                    if f is None: continue
                    if f == 'one':  # one sign is enough, so both have to be missing
                        s = 7 * (p > at[figures.index('one')]); u, v = ([x for x in l if x in gone] for l in (count(range(s, s + 7)), spell(range(s, s + 7)))); why = gone[u[0]] if u and v else 0
                    else: why = next((gone[x] for x in f if x in gone), 0)
                    if why: want[p:p + 2] = None, why
                for x, f in enumerate(figures):  # the numbers of what is known
                    if f is None: want[at[x]] = counted(name, x, gone)
                ask(g, f'{name}, {i} and {j} missing with {a} and {b}', make(c), [0] + want)
def counted(name, x, gone):
    """How many are known, by the place of the number in the list of figures."""
    if 'section 2' in name:
        single = name.endswith('1'); side, k = divmod(x - 8, 4); at = [1 + 7 * side + k] if k < 3 else [c for c in range(4 + 7 * side, 8 + 7 * side) if not (single and c == 12)]; return sum(not any(15 * s + c in gone for c in [0, *at]) for s in (0, 1))
    if 'section 3' in name:
        if x < 6: j = x - 4; return sum(not any(7 * s + c in gone for c in (0, 1 + 3 * j, 2 + 3 * j)) for s in (0, 1))
        s = 7 * (x > 11); return sum(not (s + 1 + 3 * j in gone or s + 2 + 3 * j in gone) for j in (0, 1))
    return sum(not any(c // 16 == s for c in gone) for s in (0, 1))

# {1 Limits}
KEYS = {2: 299, 3: 317, 4: 320}; ONE = {2: line(2, 1, 1, 1, 0, sheds=[wide(W1, 300_000, 200_000), wide(W2, 0, 600_000)]), 3: line(3, 1, 1, 5, 0, 0, 2, 2, 1, sheds=[D1, D2]), 4: line(4, 1, 0, CRIT, 30, 100, 0, sheds=[[1, *A], [1, *B]])}
HIGH = {2: [1, 1, 1, 1], 3: [1, 1, 100, 1, 1, 100, A14, 1], 4: [1, 1, 10 ** 9, None, 1000, 1]}
def cells_at(k): return range(4 + len(HIGH[k]), len(ONE[k]), 2)
def top(k, i):
    size = 17 if k == 2 else 1 + 3 * ONE[k][3]; c = (i - 4 - len(HIGH[k])) // 2 % size; return A14 if c == 0 or k == 4 else 10 ** 6 if k == 2 else 100 if c % 3 else A14
def put(l, *at): l = list(l); [l.__setitem__(i, v) for i, v in at]; return l
def refusals():
    g = 'refusals'; bad = {2: [], 3: [], 4: []}  # of each section: kind, name and the changed words
    for k, l in ONE.items():
        n = 4 + len(HIGH[k])
        for i, h in enumerate(HIGH[k], 4):
            h = l[8] if h is None else h; low = 1 if (k, i) == (4, 8) else 0
            for v in (low - 1, None, 'x', h + 1, -h - 1): bad[k].append((11, f'argument {i} is {v}', ((i, v),)))
        for i in cells_at(k):
            for v, r in ((-1, 0), (top(k, i) + 1, 0), (None, 0), (5, 1), (None, 6), (None, -1), (0, 2), ('x', 0), (0, None), (None, 'x')): bad[k].append((13, f'cell {i} is {v} {r}', ((i, v), (i + 1, r))))
            for v in (0, top(k, i)): ask(g, f'section {k}, cell {i} is {v}', q := put(l, (i, v), (i + 1, 0)), m.text(m.reply(q))); assert m.reply(q)[0] == 0
        for i in range(4, n): ask(g, f'section {k}, no argument {i}', l[:i] + l[i + 1:], '2')
        for j in (1, 2, 3): ask(g, f'section {k}, {j} words less', l[:-j], '2'); ask(g, f'section {k}, {j} words more', l + [0] * j, '2')
        for i in range(4): [ask(g, f'section {k}, word {i} is {v}', put(l, (i, v)), '12' if (k, i, v) == (2, 3, 1) else '2') for v in (None, 'x', -1, l[i] + 1, l[i] - 1)]
        ask(g, f'section {k}, no words behind the second', l[:2], '2'); ask(g, f'section {k}, W and Y alone', l[:4], '2')
        some = {f'{c[0]} {c[1].split()[0]} {c[1].split()[-1]} {c[2][0][1] if c[0] == 13 else ""}': c for c in bad[k]}
        for c in bad[k]: ask(g, f'section {k}, {c[1]}', put(l, *c[2]), str(c[0]))
        # Every argument with every kind of wrong cell: Argument. The cells before Size and Size before Range, with every kind of each.
        for c, e in itertools.product([c for c in bad[k] if c[0] == 11], [c for c in some.values() if c[0] == 13]): ask(g, f'section {k}, {c[1]} and {e[1]}', put(l, *c[2], *e[2]), '11')
        none = [l[0], l[1], 0, *l[3:n]]; size = [('no watershed', none, 0), ('no year', put(l[:n], (3, 0)), 1), ('no watershed and no year', put(none, (3, 0)), 0)] if k != 2 else [('no watershed', none, 0), ('a year', put(none, (3, 1)), 0), ('two watersheds and a year', put(l, (3, 1)), None)]
        wrongs = [c for c in bad[k] if c[0] == 11]
        for name, q, once in size:
            q = q + [w for s in range(q[2]) for w in (1, 0)] if once else q
            ask(g, f'section {k}, {name}', q, '12'); [ask(g, f'section {k}, {name} and {c[1]}', put(q, *c[2]), '11') for c in wrongs]
            if q[2] > 0:
                for v, r in ((-1, 0), (None, 0), (5, 1), (None, 6), ('x', 0), (0, None)): ask(g, f'section {k}, {name} and a cell {v} {r}', put(q, (n, v), (n + 1, r)), '12')
        years = lambda y: [l[0], l[1], 1, y, *l[4:n]] + [0, 0] * (1 + 3 * y)
        if k > 2:
            for y, w in ((100, '0'), (101, '12')):
                q = years(y); ask(g, f'section {k}, {y} years', q, m.text(m.reply(q))); assert m.reply(q)[0] == int(w)
            ask(g, f'section {k}, 101 years and a cell', put(years(101), (n, -1)), '12'); ask(g, f'section {k}, 101 years and an argument', put(years(101), (4, 2)), '11')
def outer():
    """Refusals with their answers written out: those of the rule, wrong forms, and each argument, size and cell one beside its range."""
    g = 'written refusals'
    ask(g, '9.1', line(2, 'all', 1, 1, sheds=[but(W1, _0=-1)]), '11'); ask(g, '9.2', line(2, 1, 1, 1, sheds=[but(W1, _0=A14 + 1)]), '13'); ask(g, '9.3', line(2, 1, 1, 1, sheds=[but(W1, _9=1_000_001)]), '13'); ask(g, '9.4', [2, 299, 0, 0, 1, 1, 1, 1], '12')
    ask(g, '9.5', line(3, 1, 1, 5, 0, 0, 2, 2, 1, sheds=[[1, [101, 0, 0]]]), '13'); ask(g, '9.6', line(4, 1, 0, CRIT, 3, 2, 0, sheds=[[1, *A]]), '11'); ask(g, 'a crop that plays no part is out of its range', line(2, 1, 1, 1, sheds=[but(W1, _12=1_000_001)]), '13')
    for q in ('', 'M', '2', '2 299', '2 317', '3 299', '3 320', '4 317', '4 299', '1 299 0 0 0 0 0', '5 324 0 0', '17 316 0 0', 'x 299 0 0 0 0 0', '2 x', '2 299 -1 0 1 1 1 1', '2 299 1 -1 1 1 1 1' + ' 0 0' * 17, '2 299 1 0 1 1 1' + ' 0 0' * 15, '2 299 1 0 1 1 1 1' + ' 0 0' * 15, '2 299 1 0 1 1 1' + ' 0 0' * 17): ask(g, f'the line {q[:20]!r}', q, '2')
    for k, a in ((2, [1, 1, 1, 1]), (3, [1, 1, 100, 1, 1, 100, A14, 1]), (4, [1, 1, 10 ** 9, 1000, 1000, 1])):
        cells = [A14] + [10 ** 6] * 16 if k == 2 else [A14, [100, 100, A14]] if k == 3 else [A14, [A14] * 3]; q = line(k, *a, sheds=[cells]); n = 4 + len(a)
        ask(g, f'section {k}, all at their largest', q, {2: out(*[10 ** 6] * 3, 4 * 10 ** 6, *[10 ** 6] * 3, 3 * 10 ** 6, *ns(*[1] * 8), 4 * 10 ** 6, 3 * 10 ** 6), 3: out(0, 0, 10 ** 6, N(1), 0, 1, 1, N(1), A14, 1), 4: out(0, 0, 0, 0, N(1), 10 ** 6, 10 ** 6, NONE)}[k])
        for s, i in itertools.product((1, 2, 3, 4, 5, 17), (298, 299, 300, 316, 317, 318, 319, 320, 321)): (s, i) in m.KINDS or ask(g, f'the words of section {k} as {s} {i}', put(q, (0, s), (1, i)), '2')
        for i in range(4, n): ask(g, f'section {k}, argument {i} is one more', put(q, (i, q[i] + 1)), '11'); ask(g, f'section {k}, argument {i} is -1', put(q, (i, -1)), '11')
        for i in range(n, len(q), 2): ask(g, f'section {k}, cell {i} is one more', put(q, (i, q[i] + 1)), '13'); ask(g, f'section {k}, cell {i} is -1', put(q, (i, -1)), '13'); ask(g, f'section {k}, cell {i} has the reason 6', put(q, (i, None), (i + 1, 6)), '13')
    ask(g, 'c above d', line(4, 1, 1, 0, 6, 5, 0, sheds=[[1, *A]]), '11'); ask(g, 'd is 0', line(4, 1, 1, 0, 0, 0, 0, sheds=[[1, *A]]), '11'); ask(g, 'range before the reading of absent', line(2, 1, 1, 1, sheds=[but(W1, _1=(0, 2))]), '13'); ask(g, 'a year in section 2', line(2, 1, 1, 1, sheds=[W1])[:3] + [1, 1, 1, 1, 1], '2')
    ask(g, 'a year in section 2, of the right length', put(line(2, 1, 1, 1, sheds=[W1]), (3, 1)), '12'); ask(g, 'Argument before Size in section 2', [2, 299, 0, 0, 2, 1, 1, 1], '11'); ask(g, 'Argument before Range', put(line(2, 1, 1, 1, sheds=[W1]), (6, 2), (8, -1)), '11')
    ask(g, '101 years', [3, 317, 1, 101, 1, 1, 5, 0, 0, 1, 1, 0] + [0, 0] * 304, '12'); ask(g, '101 years of water', [4, 320, 1, 101, 1, 1, 5, 0, 1, 0] + [0, 0] * 304, '12'); ask(g, 'no year', [3, 317, 1, 0, 1, 1, 5, 0, 0, 1, 1, 0, 1, 0], '12'); ask(g, 'Argument before Size', [3, 317, 1, 0, 2, 1, 5, 0, 0, 1, 1, 0, 1, 0], '11'); ask(g, 'Size before Range', [3, 317, 1, 0, 1, 1, 5, 0, 0, 1, 1, 0, -1, 0], '12')
def limits():
    """The largest and the smallest of each range, and the number beside it, where the two have different answers. The answers are written out."""
    g = 'limits'; X = 10 ** 6; Z = [0] * 14
    for a, w in ((A14, 1), (A14 - 1, 0)): land(f'area {a}', [[a, 1] + Z[1:], [A14] + Z], [w, 0, 0, 0], [0] * 4, [2] * 8, [0] * 4, g=g)
    for v in (X, X - 1, 1, 0): land(f'share {v}', [[1] + [v] * 14], [v] * 3 + [4 * v], [v] * 3 + [4 * v], [1] * 8, [4 * v] * 2, single=0, g=g)
    for a in (A14, A14 - 1, 1, 0):
        dry(f'cropped area {a}', [[a, [9, 0, 9]]], a, X if a else NONE, [X] if a else [NONE], [1], [(1, 1, 1, N(1), 9, 1)], g=g, often=1); s = int(a >= A14 - 1); big = a > 1
        for limit in (A14, A14 - 1, 1, 0): ok = int(a >= limit); dry(f'a spell of {a}, limit {limit}', [[1, [9, 0, a]]], ok, X * ok, [X], [1], [(ok, 1, 1, N(1), a, 1)], g=g, often=1, spell=limit)
    for wk in (0, 1, 99, 100):
        for a, b in ((100, 0), (0, 100), (99, 0), (0, 99), (1, 0), (0, 1), (0, 0), (50, 50)):
            for e in (0, 1): ok = int(a + b > wk or not e and a + b == wk); dry(f'{a} and {b} weeks, limit {wk}, edge {e}', [[1, [a, b, 9]]], ok, X * ok, [X * ok], [1], [(ok, 1, ok, N(1), 9, 1)], g=g, weeks=wk, edge=e, later=e, often=1)
    for n in (99, 100):
        for often in (99, 100): ok = int(n >= often); dry(f'{n} of 100 years, often {often}', [[1] + [[5, 0, 9]] * n + [[0, 0, 9]] * (100 - n)], ok, X * ok, [X] * n + [0] * (100 - n), [1] * 100, [(ok, 1, n, N(100), 900, 100)], g=g, often=often)
    w = lambda name, year, ok, r, **o: pond(name, [[3] + [year] * 5], X * ok, 3 * ok, [(33 + 67 * ok, ok)], 1, [(r, r, 0)], g=g, **o)
    w('rabi 10^14 above 10^14 - 1', [A14, A14, A14 - 1], 1, X, c=1, d=1); w('rabi 10^14 - 1 beside the same', [A14 - 1] * 3, 0, X, c=1, d=1); w('rabi 10^14 beside 10^14', [A14] * 3, 0, X, c=1000, d=1000); w('rabi 10^14 above 999 / 1000', [A14] * 3, 1, X, c=999, d=1000)
    w('limit 1 / 1000', [1001, 1001, X], 1, 1001, c=1, d=1000); w('limit 1 / 999', [1001, 1001, X], 0, 1001, c=1, d=999); w('limit 0 / 1', [1, 1, A14], 1, 0, c=0, d=1); w('limit 0 / 1, no water in rabi', [0, 0, 9], 0, 0, c=0, d=1); w('limit 1 / 1', [1, 1, 2], 0, 500_000, c=1, d=1); w('limit 1 / 2', [2, 2, 3], 1, 666_667, c=1, d=2)
    # Five falling values have S = -10 and V = 300, and 18 . 81 . 10^8 = 300 . 486,000,000. For at most 100 years no question tells 10^9 from 10^9 - 1, nor 0 from 1.
    down = [[1, *[[x, x, x] for x in (5, 4, 3, 2, 1)]]]
    for c, k in ((0, 0), (1, 0), (485_999_999, 0), (486_000_000, 1), (10 ** 9 - 1, 1), (10 ** 9, 1)): pond(f'five falling values, crit {c}', down, X * k, k, [(67 + 33 * k, k)], 1, [(X, X, k - 1)], g=g, crit=c)
    pond('no step up more than down, crit 0', [[1, *[[5, 5, x] for x in (9, 8, 7, 8, 9)]]], X, 1, [(100, 1)], 1, [(615_079, 615_079, 0)], g=g, crit=0)

# {1 What goes from step to step}
def between():
    """What goes from step to step, where a wrong step has looked right: reasons, areas of 0, limits of 0, halves, shares above all, and more than ten years. Worked out by hand."""
    g = 'between the steps'; X = 10 ** 6; Z = [0] * 14
    land('no answer is no missing line', [[1, NONE] + [0] * 5 + [NONE] + [0] * 7], [NONE, 0, 0, NONE], [0] * 4, [0, 1, 1, 0] + [1] * 4, [NONE, 0], g=g)
    land('area 0 and an unknown share, strict', [[0, BLANK] + Z[1:], [1] + Z], [BLANK, 0, 0, 0], [0] * 4, [1] + [2] * 7, [0] * 4, gaps=0, g=g); land('the same, skip', [[0, BLANK] + Z[1:], [1] + Z], [0] * 4, [0] * 4, [1] + [2] * 7, [0] * 4, g=g)
    land('a half goes up, 1 / 2', [[1, 1] + Z[1:], [1] + Z], [1, 0, 0, 0], [0] * 4, [2] * 8, [0] * 4, g=g)
    lost = (0, 0, BLANK, N(0), 1, 1); no = [[3, [BLANK, 0, 1]]]
    dry('unknown weeks are no count of at least 0', no, 0, 0, [NONE], [0], [lost], g=g, often=0); dry('the same, open', [[3, [BLANK, 0, 9]]], BLANK, BLANK, [BLANK], [0], [(BLANK, 1, BLANK, N(0), 9, 1)], g=g, often=0, unknown=0)
    dry('unknown weeks are not at least 0', no, 0, 0, [NONE], [0], [lost], g=g, weeks=0, often=1); dry('the same, all', no, 0, 0, [BLANK], [0], [lost], g=g, weeks=0, often=1, among=0)
    dry('unknown spells are no mean of at least 0', [[3, [0, 0, BLANK]]], 0, 0, [NONE], [0], [(0, 0, 0, N(1), BLANK, BLANK)], g=g, often=1, spell=0)
    dry('area 0 and an unknown pattern, strict', [[0, [9, 0, BLANK]], [1, [9, 0, 9]]], BLANK, BLANK, [X], [2], [(BLANK, 1, 1, N(1), BLANK, BLANK), (1, 1, 1, N(1), 9, 1)], g=g, gaps=0, unknown=0, often=1)
    a, b = (310_000, 310_000, 0), (300_000, 310_000, 0)
    pond('the good share is a half, 1 of 2,000,000', [[1, *A], [1_999_999, *B]], 1, 1, [(100, 1), (66, 0)], 2, [a, b], g=g); pond('mean shares with a half, 1 / 128 and 3 / 128', [[1] + [[1, 3, 128]] * 5], 0, 0, [(33, 0)], 1, [(7_813, 23_438, 0)], g=g)
    pond('more in the seasons than in the year', [[1] + [[3, 5, 2]] * 5], X, 1, [(100, 1)], 1, [(1_500_000, 2_500_000, 0)], g=g)
    blind = [[BLANK, 31, 100]] * 5
    for gaps, s in ((1, (X, 1)), (0, (BLANK, BLANK))): pond(f'area 0 and an unknown flag, gaps {gaps}', [[0, *blind], [1, *A]], *s, [(BLANK, BLANK), (100, 1)], 1, [(BLANK, 310_000, 0), a], g=g, gaps=gaps)
    dead, full = [[0, 0, 100]] * 10, [[100, 100, 100]] * 2; w = [(100, 1)], 1, [(166_667, 166_667, 0)]
    pond('two good years behind ten', [[1, *dead, *full]], X, 1, *w, g=g, c=10); pond('two good years in front of ten', [[1, *full, *dead]], X, 1, *w, g=g, c=10)
    late = [[31, 31, BLANK]] * 7 + [[31, 31, 100]] * 5; pond('a trend of the last five of twelve years', [[1, *late]], X, 1, [(100, 1)], 1, [a], g=g); pond('a trend of the first five of twelve years', [[1, *late[::-1]]], X, 1, [(100, 1)], 1, [a], g=g)
    # The test of the count is not that of the years, also when all watersheds are looked at.
    dry('all, 5 weeks count and are not above 5', [[1, [5, 0, 9]]], 1, X, [0], [1], [(1, 1, 1, N(1), 9, 1)], g=g, edge=0, later=1, often=1, among=0); dry('all, 5 weeks do not count and are at least 5', [[1, [5, 0, 9]]], 0, 0, [X], [1], [(0, 1, 0, N(1), 9, 1)], g=g, edge=1, later=0, often=1, among=0)
    # "No answer" is no year without water, and no spell of 0.
    pond('a whole surface with no answer is no dry year', [[1, *A, [31, 31, NONE]]], X, 1, [(100, 1)], 1, [a], g=g, dry=1); dry('a spell with no answer is not 0', [[1, [0, 0, 2], [0, 0, 2], [0, 0, NONE]]], 0, 0, [0] * 3, [1] * 3, [(0, 1, 0, N(3), 4, 2)], g=g)
    # 39 / 20 = 1.95 is below 2 by less than a half of a tenth; it takes 20 years.
    dry('a mean spell of 39 / 20 is not 2', [[1, *[[5, 0, 2]] * 19, [5, 0, 1]]], 0, 0, [X] * 20, [1] * 20, [(0, 1, 20, N(20), 39, 20)], g=g)
    # A sum of areas can be above the largest area of one watershed.
    pond('a good area of 2 . 10^14', [[A14, *A]] * 2, X, 2 * A14, [(100, 1)] * 2, 2, [a] * 2, g=g); dry('a matched area of 2 . 10^14', [[A14, [5, 0, 2]]] * 2, 2 * A14, X, [X], [2], [(1, 1, 1, N(1), 2, 1)] * 2, g=g, often=1)
    # The eleventh watershed counts: 11 / 11 = 1 in 299, and 1 of 11 areas, 90,909.09, in the others.
    land('shrubs in the eleventh of 11 watersheds', [[1] + Z] * 10 + [[1, 11] + Z[1:]], [1, 0, 0, 0], [0] * 4, [11] * 8, [0] * 22, g=g)
    dry('a drought in the eleventh of 11 watersheds', [[1, [0, 0, 0]]] * 10 + [[1, [5, 0, 2]]], 1, 90_909, [90_909], [11], [(0, 0, 0, N(1), 0, 1)] * 10 + [(1, 1, 1, N(1), 2, 1)], g=g, often=1, among=0)
    pond('good water in the eleventh of 11 watersheds', [[1, *B]] * 10 + [[1, *A]], 90_909, 1, [(66, 0)] * 10 + [(100, 1)], 11, [b] * 10 + [a], g=g)
    pond('a hundred falling years', [[1] + [[0, 0, v] for v in range(100, 0, -1)]], 0, 0, [(0, 0)], 1, [(0, 0, -1)], g=g)
# Each cell missing alone and each two together once more: strict and with skip, with limits of 0, with an area of 0, and one alone in twelve years. All watersheds
# and years are the same, so what is left out changes no share, and what a figure has to be is said by what is used.
def first(l, gone): return next((gone[x] for x in l if x in gone), 0)
def after(units, gaps, gone):
    """[units] are lists of cells that are used or left out together: why the figure is missing, or 0, and which are used."""
    whys = [first(u, gone) for u in units]; used = [i for i, w in enumerate(whys) if not w]; return (0 if used and gaps else next((w for w in whys if w), 0)), used
def by_area(why, used, areas, share): return (None, why) if why else (None, 5) if not sum(areas[i] for i in used) else share
def missing(n, all_pairs):
    for i, j in itertools.combinations_with_replacement(range(n), 2):
        if i == j or all_pairs:
            for a, b in ((4, 1), (1, 4)): yield {i: a, j: b} if i != j else {i: a}, f'{i} and {j} missing with {a} and {b}'
AREAS = ((3, 3), (0, 3), (3, 0))
def alike():
    g = 'named cells, all alike'; X = 10 ** 6; W = (0, 1); cut = lambda c, gone: [(None, gone[i]) if i in gone else v for i, v in enumerate(c)]
    for areas, gaps, single, whole in itertools.product(AREAS, W, W, W):  # a third is plains and a fifth slopes, so all weights are as the areas are
        for gone, name in missing(34, True):
            c = cut([v for a in areas for v in [a, 300_000, 200_000] + [7] * 14], gone); crops = lambda s, side: [17 * s + 6 + 7 * side + i for i in range(4) if not (single and side and i == 1)]; means, ks = [], []
            for side, k in itertools.product(W, range(4)):
                w, used = after([([17 * s + 3 + 7 * side + k] if k < 3 else crops(s, side)) + [17 * s + i for i in range(1 if whole else 3)] for s in W], gaps, gone); means.append(by_area(w, used, areas, 7 if k < 3 else 7 * len(crops(0, side)))); ks.append(len(used))
            land(f'section 2, areas {areas}, gaps {gaps}, single {single}, over {whole}, {name}', [c[:17], c[17:]], means[:4], means[4:], ks, [(None, first(crops(s, side), gone)) if first(crops(s, side), gone) else 7 * len(crops(s, side)) for s in W for side in W], gaps=gaps, absent=0, single=single, over=whole, g=g)
    for (areas, gaps, among), (weeks, often, spell), n in itertools.product(itertools.product(AREAS, W, W), ((5, 2, 4), (0, 0, 0)), (2, 12)):
        size = 1 + 3 * n
        for gone, name in missing(2 * size, n == 2):
            c = cut([v for a in areas for v in [a] + [5, 0, 4] * n], gone); pair = lambda s, j: [size * s + 3 * j + 1, size * s + 3 * j + 2]; signs, twos, ones = [], [], []
            for s in W:
                w, k = after([pair(s, j) for j in range(n)], gaps, gone); v, m = after([[size * s + 3 * j + 3] for j in range(n)], gaps, gone); rare = not w and len(k) < often  # two droughts are frequent, and one is not
                two = 0 if rare else (None, w or v) if w or v else 1; one = 1 if not v or not (w or rare) else (None, w or v)
                twos.append(two); ones.append(one); signs.append((two, one, (None, w) if w else len(k), N(len(k)), (None, v) if v else 4 * len(m), (None, v) if v else len(m)))
            whys = [t[1] if isinstance(t, tuple) else first([size * s], gone) for s, t in enumerate(twos)]; used = [s for s in W if not whys[s]]; w = 0 if used and gaps else next((x for x in whys if x), 0)
            area = sum(areas[s] * twos[s] for s in used); years, ks = [], []
            for j in range(n):
                whys = [(among and isinstance(ones[s], tuple) and ones[s][1]) or first(pair(s, j) + [size * s], gone) for s in W]; u = [s for s in W if not whys[s]]; years.append(by_area(0 if u and gaps else next((x for x in whys if x), 0), u, areas, X)); ks.append(len(u))
            dry(f'section 3, areas {areas}, gaps {gaps}, among {among}, limits {weeks} {often} {spell}, {n} years, {name}', [[c[size * s], *[c[size * s + 3 * j + 1:size * s + 3 * j + 4] for j in range(n)]] for s in W], (None, w) if w else area, by_area(w, used, areas, X * area // (sum(areas[s] for s in used) or 1)),
                years, ks, signs, gaps=gaps, unknown=0, weeks=weeks, often=often, spell=spell, among=among, g=g)
    for (areas, gaps), (c_, crit, whole), n in itertools.product(itertools.product(AREAS, W), ((30, CRIT, 100), (0, 0, 100)), (5, 12)):
        size = 1 + 3 * n
        for gone, name in missing(2 * size, n == 5):
            c = cut([v for a in areas for v in [a] + [40, 50, whole] * n], gone); waters, scores = [], []
            for s in W:
                at = lambda i: [size * s + 3 * j + i for j in range(n)]; seasons = [after([[x, y] for x, y in zip(at(i), at(3))], gaps, gone)[0] for i in (1, 2)]; t, used = after([[x] for x in at(3)], gaps, gone); t = t or (5 if len(used) < 5 else 0); w = seasons[0] or seasons[1] or t
                waters.append(tuple((None, y) if y else v for y, v in zip((*seasons, t), (X * 2 // 5, X // 2, 0)))); scores.append((None, w) if w else 100)
            whys = [v[1] if isinstance(v, tuple) else first([size * s], gone) for s, v in enumerate(scores)]; used = [s for s in W if not whys[s]]; w = 0 if used and gaps else next((x for x in whys if x), 0)
            pond(f'section 4, areas {areas}, gaps {gaps}, c {c_}, {n} years, {name}', [[c[size * s], *[c[size * s + 3 * j + 1:size * s + 3 * j + 4] for j in range(n)]] for s in W], by_area(w, used, areas, X), (None, w) if w else sum(areas[s] for s in used), [(v, v if isinstance(v, tuple) else 1) for v in scores], len(used), waters, gaps=gaps, crit=crit, c=c_, g=g)

# {1 By chance}
def chance(n, seed):
    r = random.Random(seed); few = lambda *l: r.choice(l)
    def cell(low, high, holes): return (None, r.choice((1, 2, 2, 3, 4, 5))) if r.random() < holes else r.randint(low, high)
    for i in range(n):
        s = few(2, 3, 3, 4, 4); holes = few(0, 0, .05, .3, .9); w = few(1, 2, 3, 5); wide = few(3, 12, 1000, A14); area = lambda: cell(few(0, 1), wide, holes / 2)
        if s == 2: args = [r.randint(0, 1) for _ in range(4)]; none = few(0, .4); two = few(3, 10 ** 6); sheds = [[area(), cell(0, two, holes / 2), cell(0, two, holes / 2)] + [LINE if a else cell(0, few(3, 10 ** 6), holes) for a in [r.random() < none] * 7 + [r.random() < none] * 7] for _ in range(w)]
        elif s == 3:
            y = few(1, 2, 3, 6); wk = few(0, 1, 5, 100); args = [r.randint(0, 1), r.randint(0, 1), wk, r.randint(0, 1), r.randint(0, 1), few(0, 1, 2, 3, 100), few(0, 1, 2, 3, A14), few(0, 1, 1)]; h = max(1, min(100, few(wk, wk // 2 + 1))); sp = few(3, 4, A14)
            sheds = [[area()] + [[cell(0, h, holes), cell(0, h, holes), cell(0, sp, holes)] for _ in range(y)] for _ in range(w)]
        else:
            y = few(1, 4, 5, 6, 7, 9); d = few(1, 2, 3, 10, 100, 1000); args = [r.randint(0, 1), r.randint(0, 1), few(0, CRIT, CRIT, 10 ** 9), r.randint(0, d), d, r.randint(0, 1)]; h = few(2, 4, 30, A14); up = few(0, 0, 1, -1); base = few(0, 5)
            sheds = [[area()] + [[cell(0, h, holes), cell(0, h, holes), cell(0, h, holes) if not up else min(A14, max(0, base + up * j + r.randint(0, 2)))] for j in range(y)] for _ in range(w)]
        l = line(s, *args, sheds=sheds); ask('by chance', f'number {i}', l, m.reply(l))
        if i % 5 == 0:
            j = r.randrange(len(l)); l = put(l, (j, few(None, 'x', -1, 0, 1, 2, 7, 10 ** 15, 10 ** 30))); ask('one word changed', f'number {i}', l, m.reply(l))

def run(program, lines):
    with tempfile.TemporaryDirectory(prefix='chains-', dir=os.environ.get('TMPDIR')) as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(''.join(l + '\n' for l in lines)); r = subprocess.run([program, i, o], capture_output=True, text=True)
        return o.read_text().split('\n')[:-1] if r.returncode == 0 else [f'the program ended with {r.returncode}']
def written(): rule_2(); rule_3(); rule_4(); more_2(); more_weights(); more_3(); more_4(); limits(); outer(); between(); alike()
def every(n=20_000, seed=1): written(); named(); refusals(); chance(n, seed)
if __name__ == '__main__':
    written() if sys.argv[2:] == ['written'] else every(*map(int, sys.argv[2:])); got = run(sys.argv[1], [l for _, _, l, _ in asked]); bad = 0; groups = {}
    for (g, name, l, want), v in itertools.zip_longest(asked, got, fillvalue=None) if len(got) == len(asked) else [(a, got[0] if got else '') for a in asked]:
        groups.setdefault(g, [0, 0]); groups[g][0] += 1
        if v != want: bad += 1; groups[g][1] += 1; bad <= 12 and print(f'WRONG {g}, {name}: {l[:150]}\n   {str(v)[:220]}\n   and not {want[:220]}')
    kinds = {}
    for (g, _, l, want) in asked:
        if g == 'by chance': kinds[l[0]] = kinds.get(l[0], 0) + (want[:2] == '0 ')
    if min(kinds.values(), default=0) < 100 and len(sys.argv) < 3: print('a section has fewer than 100 questions by chance with figures'); bad += 1
    print(', '.join(f'{g} {n}' for g, (n, _) in groups.items()) + f'; {len(asked)} questions, {bad} wrong'); sys.exit(bad > 0)
