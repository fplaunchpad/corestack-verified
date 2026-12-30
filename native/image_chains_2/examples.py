"""The examples of rule_10.md and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all for the program image_chains_2_month in FOLDER. M is missing. A case has a name, a question and an answer. Where the
answer was not worked out by hand, [same] takes that of model.py, and these are the groups `ends, model` and `by chance`."""
import importlib.util, itertools, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
def load(name, path): s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
M = None; G = 10 ** 9; DAY = 86_400_000; HOUR = DAY // 24; T13 = 10 ** 13; E18 = 10 ** 18; asked = []; group = ''
NOTHING, WINDOW, SIZE, SCENE, TIME, WEATHER, PLACE, TREE, SCALE = 2, 11, *range(13, 20)
# The names of the features 0 to 25 as section 3 of rule_8.md lists them, written here by hand.
NAMES = ['MSAVI', 'NDMI', 'NDVI', 'NDWI', 'SAVI', 'NDBI', 'NDIIB7', 'Albedo', 'LST', 'Rainf_tavg', 'RootMoist_inst', 'SoilMoi0_10cm_inst', 'CanopInt_inst', 'AvgSurfT_inst', 'Qair_f_inst', 'Wind_f_inst', 'Psurf_f_inst',
         'SoilTMP0_10cm_inst', 'Qsb_acc', 'Swnet_tavg', 'Lwnet_tavg', 'Qg_tavg', 'Qh_tavg', 'Qle_tavg', 'SWdown_f_tavg', 'Tair_f_inst']
def case(name, question, *answer): asked.append((group, name, list(question), list(answer)))
def same(name, question): case(name, question, *model.month(list(question)))

# {1 Questions}
def one(f, t): return [0, f, t, 0, 0, 0]
def steps(a, b, s, l, end=0): return [3, a, b, s, l, end]
def corners(ll, lr, ul, ur, k=0, other=1):
    """17 quantities, all of 1 but number k, which has these four corners. A corner is one number or a list."""
    side = max(len(c) if isinstance(c, (list, tuple)) else 1 for c in (ll, lr, ul, ur)); full = lambda c: list(c) if isinstance(c, (list, tuple)) else [c] * side
    return [[full(c) for c in ((ll, lr, ul, ur) if n == k else (other,) * 4)] for n in range(17)]
ONES = corners(1, 1, 1, 1)
S, T = [1, 1, 1, 1, 3, 1, 1, 1], [1, 1, 1, 1, 4, 1, 1, 1]              # B5 is 3 and 4, so feature 2 is 0.5 and 0.6
FIRST, SECOND = [(2, G // 2, 1, 2), 1_000_000, 2_250_000], [1_200_000]
def tree(t): return [-1, len(t), *map(ord, t)] if isinstance(t, str) else [len(t), *(w for n in t for w in ([0, n] if isinstance(n, int) else [1, *n]))]
def ask(scenes, weather=((0, ONES),), trees=(FIRST, SECOND), w=(0, 0, 31, 0, 0, 0), right=0, up=0, leave=1, a=1, b=10 ** 6, side=None):
    if side is None: side = round(len(weather[0][1][0][0]) ** .5) if weather else 1
    l = [*w, right, up, leave, a, b, side, len(scenes), *(x for t, v in scenes for x in (t, *v)), len(weather)]
    for t, q in weather: l += [t, *(q[k][c][j] for j in range(len(q[0][0])) for k in range(17) for c in range(4))]
    return l + [len(trees), *(x for t in trees for x in tree(t))]

# {1 By hand}
def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'; s, t = (0, S), (1, T)
    case('14', ask([s, t]), 0, 1, 0, 2, 2); case('14 b = 100', ask([s, t], b=100), 0, 14125, 0, 2, 2)
    case('15 B7', ask([s, (1, T[:6] + [M, 1])]), 0, 1, 0, 2, 1); case('15 a day later', ask([s, (DAY, T)]), 0, 1, 0, 2, 1)
    case('15 at 18 h', ask([(18 * HOUR, S), (18 * HOUR + 1, T)], [(6 * HOUR, ONES)], b=100), 0, 11000, 0, 2, 1); case('15 no weather', ask([s], ()), 0, M, 2, 1, 0); case('15 no scene', ask([]), 0, M, 1, 0, 0)
    nine = [[(9, 1_600_000_000, 1, 2), 1_000_000, 2_000_000]]; at = lambda *c, **k: ask([s], [(0, corners(*c, other=G))], nine, right=G // 4, up=G // 2, **k); g, g3 = G, 3 * G
    case('16', at(g, g3, g, g3), 0, 1, 0, 1, 1); case('16 upper left', at(g, g3, M, g3), 0, 2, 0, 1, 1); case('16 upper left, none', at(g, g3, M, g3, leave=0), 0, M, 2, 1, 0)
    case('16 side 2', at([g, g, g, 9 * g], g3, g, g3), 0, 2, 0, 1, 1); case('16 side 2, M', at([g, g, g, M], g3, g, g3), 0, 1, 0, 1, 1)
    twice = [(2, 5, 1, 1), 7]; case('two faults, tree', ask([s], trees=[twice], a=0), TREE)
def worked():
    """Answers that a mistake made in the definition, the second statement, the laws and model.py alike would change."""
    global group; group = 'worked'; leaf = lambda *v: [[x] for x in v]; at = lambda t, v=S: (t, v)
    # {2 The mean over the scenes}  The two trees give 1,000,000 and 1,200,000 for S, and 2,250,000 and 1,200,000 for T.
    case('three scenes', ask([at(0), at(1), at(2, T)], b=1), 0, 1_308_333, 0, 3, 3); case('a scene twice', ask([at(5), at(5), at(5, T)], b=1), 0, 1_308_333, 0, 3, 3)
    case('scenes in any order', ask([at(9, T), at(0)], b=1), 0, 1_412_500, 0, 2, 2); case('the scale is behind the mean', ask([at(0), at(1, T)], trees=[FIRST], a=1, b=1_500_000), 0, 1, 0, 2, 2)
    case('a counts', ask([at(0)], a=3, b=1), 0, 3_300_000, 0, 1, 1); case('three trees', ask([at(0)], trees=leaf(1, 1, 2), b=1), 0, 1, 0, 1, 1); case('three trees, 5/3', ask([at(0)], trees=leaf(1, 2, 2), b=1), 0, 2, 0, 1, 1)
    # Nothing is rounded before the figure: neither the mean of the trees, nor a scene, nor a number of a corner, nor a corner, nor a quantity.
    case('4/3 times 3', ask([at(0)], trees=leaf(1, 1, 2), a=3, b=1), 0, 4, 0, 1, 1); case('5/3 times 3', ask([at(0)], trees=leaf(1, 2, 2), a=3, b=1), 0, 5, 0, 1, 1)
    halves = [[(2, G // 2, 1, 2), 0, 1], [0]]; case('the mean of 0 and 1/2, times 4', ask([at(0), at(1, T)], trees=halves, a=4, b=1), 0, 1, 0, 2, 2); case('the mean of 1/2 and 1/2, times 2', ask([at(0, T), at(1, T)], trees=halves, a=2, b=1), 0, 1, 0, 2, 2)
    for v, w, n in ((1, 2, 2), (-1, 0, 0), (-3, 0, -1), (-1, -2, -1), (1, -2, 0), (3, 4, 4)): case(f'a half goes up, {v} {w}', ask([at(0)], trees=leaf(v, w), b=1), 0, n, 0, 1, 1)
    case('no scene with a value', ask([at(0, [M] + S[1:]), at(1, S[:7] + [M])]), 0, M, 2, 2, 0)
    for i in range(8):
        v = list(S); v[i] = M; case(f'number {i + 1} is M', ask([at(0, v), at(0, T)], b=1), 0, 1_725_000, 0, 2, 1)
    # {2 Windows}  A window has its first moment and not its last. A scene counts in each window that has it.
    for t, n in ((2 * DAY - 1, 0), (2 * DAY, 1), (5 * DAY - 1, 1), (5 * DAY, 0)): case(f'time {t}', ask([at(t)], [(t, ONES)], w=one(2, 5)), 0, *((1, 0, 1, 1) if n else (M, 1, 0, 0)))
    three = [at(0), at(20 * DAY, T), at(40 * DAY)]; w3 = [(t, ONES) for t, _ in three]
    case('months', ask(three, w3, w=[1, 1970, 1, 3, 0, 0], b=1), 0, 1_412_500, 0, 2, 2, 1_100_000, 0, 1, 1, M, 1, 0, 0); case('a year', ask(three, w3, w=[2, 1970, 0, 0, 0, 0]), 0, M, 1, 0, 0)
    case('the year before', ask([at(181 * DAY), at(181 * DAY - 1, T)], [(181 * DAY, ONES)], w=[2, 1970, 0, 0, 0, 0], b=1), 0, 1_100_000, 0, 1, 1)
    case('steps that overlap', ask(three, w3, w=steps(0, 45, 15, 30, 1), b=1), 0, 1_412_500, 0, 2, 2, 1_412_500, 0, 2, 2, 1_100_000, 0, 1, 1, M, 1, 0, 0)
    case('steps, cut', ask(three, w3, w=steps(0, 40, 20, 30), b=1), 0, 1_412_500, 0, 2, 2, 1_725_000, 0, 1, 1, M, 1, 0, 0); case('steps, fit', ask(three, w3, w=steps(0, 40, 20, 30, 2), b=1), 0, 1_412_500, 0, 2, 2); case('steps, none left', ask(three, w3, w=steps(0, 9, 20, 30, 2)), 0)
    case('one window without a day', ask([at(0)], w=one(0, 0)), 0, M, 1, 0, 0)
    # {2 The weather of a scene}  Feature 9 is the first quantity. Its limit parts the leaves 1 and 2.
    def by(limit, scenes, weather, **k): return ask(scenes, weather, [[(9, limit, 1, 2), 1, 2]], b=1, **k)
    q = lambda *c: corners(*(c * 4 if len(c) == 1 else c)); H12 = DAY // 2; t0 = 3 * DAY
    for d, there in ((-H12 - 1, 0), (-H12, 1), (0, 1), (H12 - 1, 1), (H12, 0)): case(f'weather {d} from the scene', by(0, [at(t0)], [(t0 + d, q(5))]), 0, *((2, 0, 1, 1) if there else (M, 2, 1, 0)))
    pair = [(t0, q(1)), (t0 + DAY, q(4))]; case('each scene has its own weather', by(2, [at(t0), at(t0 + DAY), at(t0 + DAY + 1)], pair), 0, 2, 0, 3, 3); case('one image for two scenes', by(2, [at(t0 - 5), at(t0 + 5)], pair[:1]), 0, 1, 0, 2, 2)
    for limit, n in ((2, 2), (3, 1)): case(f'the mean of 1 and 5 is above {limit}', by(limit, [at(t0)], [(t0, q(1)), (t0 + 1, q(5))]), 0, n, 0, 1, 1); case(f'with an image without a number, {limit}', by(limit, [at(t0)], [(t0 - 1, q(M)), (t0, q(1)), (t0 + 1, q(5))]), 0, n, 0, 1, 1)
    # A corner is the mean over the images, each with the mean of its numbers: (25/4 + 3) / 2 = 4.625. All five numbers have the mean 28 / 5 = 5.6, and for each number over the images first it would be (2 + 8 + 8 + 8) / 4 = 6.5.
    two = [(t0, q([1, 8, 8, 8])), (t0 + 1, q([3, M, M, M]))]
    for limit, n in ((4, 2), (5, 1)): case(f'the means of the images, {limit}', by(limit, [at(t0)], two), 0, n, 0, 1, 1); case(f'the means of the images, none, {limit}', by(limit, [at(t0)], two, leave=0), 0, n, 0, 1, 1)
    for name, w, k in (('the mean of two images', [(t0, q(0)), (t0 + 1, q(1))], {}), ('the mean of four numbers', [(t0, q([0, 0, 0, 1]))], {}), ('a quarter of a corner', [(t0, q(0, 0, 0, 1))], dict(right=G // 2, up=G // 2)), ('a small part of a corner', [(t0, q(0, 0, 0, 1))], dict(right=1, up=1))):
        for v, n in ((0, 2), (1, 1)): case(f'{name} is between 0 and 1, limit {v}', by(v, [at(t0)], w, **k), 0, n, 0, 1, 1)
        case(f'{name} is between 0 and -1', by(-1, [at(t0)], [(x, [[[None if z is None else -z for z in c] for c in l] for l in y]) for x, y in w], **k), 0, 2, 0, 1, 1)
    for side in (1, 2, 3, 4):
        n = side * side; case(f'side {side}, all M', by(5, [at(t0)], [(t0, q([M] * n))]), 0, M, 2, 1, 0)
        for j in range(n):
            l = [M] * n; l[j] = 9; case(f'side {side}, only number {j}', by(8, [at(t0)], [(t0, q(l))], leave=0), 0, 2, 0, 1, 1)
            l = [0] * n; l[j] = 10 * n
            for limit in (9, 10): case(f'side {side}, number {j}, limit {limit}', by(limit, [at(t0)], [(t0, q(l))]), 0, 2 if limit == 9 else 1, 0, 1, 1)
    # Each quantity and each corner is at its place: a corner with the whole weight has its number, and one with half of it half.
    for k in range(17):
        for c, (r, u) in enumerate(((0, 0), (G, 0), (0, G), (G, G))):
            l = [0] * 4; l[c] = 100
            for limit, n in ((99, 2), (100, 1)): case(f'quantity {k}, corner {c}, limit {limit}', ask([at(t0)], [(t0, corners(*l, k=k))], [[(9 + k, limit, 1, 2), 1, 2]], right=r, up=u, b=1), 0, n, 0, 1, 1)
            l[c] = M; case(f'quantity {k}, corner {c} is M', ask([at(t0)], [(t0, corners(*l, k=k))], [[1]], right=r, up=u, b=1), 0, M, 2, 1, 0); case(f'quantity {k}, corner {c} is M, and beside it', ask([at(t0)], [(t0, corners(*l, k=k))], [[1]], right=abs(r - 1), up=abs(u - 1), b=1), 0, 1, 0, 1, 1)
    for r, u, v in ((G // 4, 0, 1250), (0, G // 4, 1500), (G // 4, G // 2, 2250), (G // 10, G // 5, 1500)):  # corners 1000, 2000, 3000 and 4000
        for d, n in ((0, 1), (-1, 2)): case(f'the plane at {r} {u}, limit {v + d}', by(v + d, [at(t0)], [(t0, q(1000, 2000, 3000, 4000))], right=r, up=u), 0, n, 0, 1, 1)
    case('one corner with a small weight', by(0, [at(t0)], [(t0, q(M, M, M, 7))], right=1, up=1), 0, 2, 0, 1, 1); case('the same with none', by(0, [at(t0)], [(t0, q(M, M, M, 7))], right=1, up=1, leave=0), 0, M, 2, 1, 0)
    case('one scene without a value because of the weather', by(0, [at(t0), at(t0 + DAY)], [(t0, q(7)), (t0 + DAY, q(M))]), 0, 2, 0, 2, 1); case('and one without because of its numbers', by(0, [at(t0), at(t0 + DAY), (t0, [M] * 8)], [(t0, q(7)), (t0 + DAY, q(M))]), 0, 2, 0, 3, 1)
    # {2 The features}  B1 to B7 are 100, 200, 300, 10, 30, 70, 90 and T is 1000. The quantities are 1,000 to 1,016 units.
    p = [100, 200, 300, 10, 30, 70, 90, 1000]; own = [(t0, [[[1000 * G + k]] * 4 for k in range(17)])]
    for f, v in enumerate((662_942_505, -400_000_000, 500_000_000, 818_181_819, 740_740_741, 400_000_000, -500_000_000, 173_712_598_426, 152_418_020_000, *(1000 * G + k for k in range(17)))):
        for d, n in ((0, 1), (-1, 2)):
            case(f'feature {f}, limit {v + d}', ask([at(t0, p)], own, [[(f, v + d, 1, 2), 1, 2]], b=1), 0, n, 0, 1, 1); limit = f"{'-' * (v + d < 0)}{abs(v + d) // G}.{abs(v + d) % G:09d}"
            case(f'the name {NAMES[f]}, limit {v + d}', ask([at(t0, p)], own, [f'1) root 9 9 1 (9)\n  2) {NAMES[f]} <= {limit} 9 9 0.000001 *\n  3) {NAMES[f]} > {limit} 9 9 0.000002 *\n'], b=1), 0, n, 0, 1, 1)
    # {2 Numbers that look like no number}  A stored 0 and a stored 65,535 are numbers, and only M is missing. The one leaf is 7.
    for v in (0, 65_535):
        for i in range(8): l = list(S); l[i] = v; case(f'number {i + 1} is {v} and counts', ask([at(0, l)], trees=[[7]], b=1), 0, 7, 0, 1, 1)
        case(f'all eight numbers are {v}', ask([at(0, [v] * 8)], trees=[[7]], b=1), 0, 7, 0, 1, 1)
    # Each scene counts once, also two of one day: (1,000,000 + 1,000,000 + 2,250,000) / 3. The mean of the two days would be 1,625,000.
    case('two scenes of one day and one of the next', ask([at(0), at(1), at(DAY, T)], [(0, ONES), (DAY, ONES)], trees=[FIRST], b=1), 0, 1_416_667, 0, 3, 3)
    # With none a corner with a weight and no number leaves no value, for each quantity. One without a weight is not asked for: only 7 counts, and on the left edge the mean of 4 and 8.
    for k in range(17): case(f'none, quantity {k} has no number at one corner', ask([at(0)], [(0, corners(M, 1, 1, 1, k=k))], [[7]], right=G // 2, up=G // 2, leave=0, b=1), 0, M, 2, 1, 0)
    for c, (r, u) in enumerate(((0, 0), (G, 0), (0, G), (G, G))):
        l = [M] * 4; l[c] = 7
        for limit, n in ((6, 2), (7, 1)): case(f'none, only corner {c} and all the weight there, limit {limit}', by(limit, [at(t0)], [(t0, q(*l))], right=r, up=u, leave=0), 0, n, 0, 1, 1)
    for limit, n in ((5, 2), (6, 1)): case(f'none, on the left edge, limit {limit}', by(limit, [at(t0)], [(t0, q(4, M, 8, M))], up=G // 2, leave=0), 0, n, 0, 1, 1)
    # Each quantity has all numbers of its corners: the mean of 0, 0, 0 and 40 is 10. And each number is looked at.
    for k in range(17):
        for limit, n in ((9, 2), (10, 1)): case(f'quantity {k} with side 2, limit {limit}', ask([at(0)], [(0, corners(*[[0, 0, 0, 40]] * 4, k=k))], [[(9 + k, limit, 1, 2), 1, 2]], b=1), 0, n, 0, 1, 1)
        for c in range(4): case(f'the last number of corner {c} of quantity {k} is too large', ask([at(0)], [(0, corners(*[[1, 1, 1, E18 + 1] if i == c else 1 for i in range(4)], k=k))], [[7]], b=1), WEATHER)
def second():
    """Answers that a condition more would change: a least share of known numbers, a cap, an order, or two rare things together. The two trees and by() are as in worked()."""
    global group; group = 'conditions'; at = lambda t, v=S: (t, v); t0 = 3 * DAY; q = lambda *c: corners(*(c * 4 if len(c) == 1 else c)); lost = [M] + S[1:]
    def by(limit, scenes, weather, **k): return ask(scenes, weather, [[(9, limit, 1, 2), 1, 2]], b=1, **k)
    # Few known of many. One number of the 16 stands for the corner, one image of four for the number, one scene of five and two of nine for the month.
    for j in (0, 15): case(f'leave, only number {j} of 16', by(8, [at(t0)], [(t0, q([9 if i == j else M for i in range(16)]))]), 0, 2, 0, 1, 1)
    for side in (1, 2): case(f'one image of four has the number, side {side}', by(4, [at(t0)], [(t0 + i, q([5 if i == 2 else M] * side ** 2)) for i in range(4)]), 0, 2, 0, 1, 1)
    # Two images, the first with 0 and 30 in a corner, the second with 0 and a gap: the images have the means 15 and 0, so 7.5. For each number over the images first it would be 15.
    for side in (2, 4):
        two = [(t0, q([0, 30] + [M] * (side ** 2 - 2))), (t0 + 1, q([0] + [M] * (side ** 2 - 1)))]; three = [(t0, q([M] * (side ** 2 - 1) + [9])), (t0 + 1, q([0] * side ** 2)), (t0 + 2, q([M] * side ** 2))]
        for limit, n in ((7, 2), (8, 1)): case(f'a gap in one of two images, side {side}, limit {limit}', by(limit, [at(t0)], two), 0, n, 0, 1, 1)
        for limit, n in ((4, 2), (5, 1)): case(f'one number, all and none, side {side}, limit {limit}', by(limit, [at(t0)], three), 0, n, 0, 1, 1)
    case('one scene of five has a value', ask([at(0, lost)] * 4 + [at(1)], trees=[[7]], b=1), 0, 7, 0, 5, 1); case('two scenes of nine have a value', ask([at(0, lost)] * 7 + [at(1), at(2)], trees=[[7]], b=1), 0, 7, 0, 9, 2)
    # Four scenes: (3 x 1,000,000 + 2,250,000) / 4. Two of -3 and 1 have the mean -1. The same scene before and behind another: (1,000,000 + 2,250,000 + 1,000,000) / 3.
    case('four scenes', ask([at(0), at(1), at(2), at(3, T)], trees=[FIRST], b=1), 0, 1_312_500, 0, 4, 4); case('a scene below 0 beside one above', ask([at(0), at(1, T)], trees=[[(2, G // 2, 1, 2), -3, 1]], b=1), 0, -1, 0, 2, 2)
    case('a scene twice with another between', ask([at(5), at(5, T), at(5)], trees=[FIRST], b=1), 0, 1_416_667, 0, 3, 3)
    # A scene of day 2 in the windows 0 to 3, 1 to 4 and 2 to 5. April 1971, the 16th month, begins on day 455.
    case('a scene in three windows', ask([at(2 * DAY)], [(2 * DAY, ONES)], [[7]], w=steps(0, 2, 1, 3, 1), b=1), 0, *(7, 0, 1, 1) * 3)
    case('the 16th month', ask([at(455 * DAY)], [(455 * DAY, ONES)], [[7]], w=[1, 1970, 1, 16, 0, 0], b=1), 0, *(M, 1, 0, 0) * 15, 7, 0, 1, 1)
    # The images of a day: the mean of 0, 0 and 9 is 3, that of 0, 0, 0, 0 and 10 is 2, and that of eight images of 3 hours with 1 to 8 is 4.5, as in the code.
    case('three images', by(2, [at(t0)], [(t0 + i, q(v)) for i, v in enumerate((0, 0, 9))]), 0, 2, 0, 1, 1); case('five images, side 2', by(1, [at(t0)], [(t0 + i, q([v] * 4)) for i, v in enumerate((0, 0, 0, 0, 10))]), 0, 2, 0, 1, 1)
    for limit, n in ((4, 2), (5, 1)): case(f'eight images of 3 hours, side 4, limit {limit}', by(limit, [at(t0)], [(t0 - DAY // 2 + i * 3 * HOUR, q([i + 1] * 16)) for i in range(8)]), 0, n, 0, 1, 1)
    for side in (2, 3, 4):
        for d, there in ((-DAY // 2 - 1, 0), (-DAY // 2, 1), (DAY // 2 - 1, 1), (DAY // 2, 0)): case(f'side {side}, weather {d} from the scene', by(4, [at(t0)], [(t0 + d, q([5] * side ** 2))]), 0, *((2, 0, 1, 1) if there else (M, 2, 1, 0)))
    case('weather of the day before the window', by(4, [at(DAY)], [(DAY - HOUR, q(5))], w=one(1, 2)), 0, 2, 0, 1, 1)
    # Two corners on a diagonal: the mean of 4 and 8. And one corner with a quarter of the weight: 7.
    for name, c in (('a rising', (4, M, M, 8)), ('a falling', (M, 4, 8, M))):
        for limit, n in ((5, 2), (6, 1)): case(f'{name} diagonal is there, limit {limit}', by(limit, [at(t0)], [(t0, q(*c))], right=G // 2, up=G // 2), 0, n, 0, 1, 1)
    for side in (1, 2): case(f'a corner with a quarter of the weight, side {side}', by(6, [at(t0)], [(t0, q(*([v] * side ** 2 for v in (7, M, 7, M))))], right=3 * G // 4), 0, 2, 0, 1, 1)
    # Trees of one leaf count beside one that asks: (1,000,000 + 3,000,000 + 0) / 3. And no quantity is cut at 0.
    case('three trees, two of one leaf', ask([at(0)], trees=[FIRST, [3_000_000], [0]], b=1), 0, 1_333_333, 0, 1, 1)
    for k in range(17): case(f'quantity {k} is -5, limit -3', ask([at(0)], [(0, corners(-5, -5, -5, -5, k=k))], [[(9 + k, -3, 1, 2), 1, 2]], b=1), 0, 1, 0, 1, 1)
def leaf_text(v, tail=' *\n', k='1', i='(9)'): return f'{k}) root 9 9 {v} {i}{tail}'
def texts():
    global group; group = 'texts'; two = '1) root 9 9 1 (9)\n  2) NDVI <= 0.5 9 9 1 *\n  3) NDVI > 0.5 9 9 2.25 *\n'; put = lambda name, w, *a: case(name, ask([(0, S)], trees=[w], b=1), *a); ok = lambda n: (0, n, 0, 1, 1)
    put('two leaves', two, *ok(1_000_000)); case('a text and a list', ask([(1, T)], trees=[two, SECOND]), 0, 2, 0, 1, 1); case('two texts', ask([(1, T)], trees=[leaf_text('1.2'), two], b=1), 0, 1_725_000, 0, 1, 1)
    for v, n in (('1', 1_000_000), ('-0.0', 0), ('007.000001', 7_000_001), ('1000', G), ('-1000.000000', -G), ('0' * 40 + '3', 3_000_000)): put(f'leaf {v}', leaf_text(v), *ok(n))
    for v in ('', '.5', '5.', '1.0000000', '1e3', '--1', '1000.000001', '-1000.000001', '+1', '1,5'): put(f'leaf {v}', leaf_text(v), TREE)
    for v in ('9', '.5', '5.', '0' * 70, '-9', '-.5'): put(f'an unused V {v}', two.replace('9 9 1 (9)', f'9 9 {v} (9)'), *ok(1_000_000))
    for v in ('', '-', '.', '--9', '9-', '1..2'): put(f'an unused V {v}', two.replace('9 9 1 (9)', f'9 9 {v} (9)'), TREE)
    for a, b in (('(9)', '[9]'), ('(9)', '9'), ('(9)', '(9'), ('(9)', '9)'), ('(9)', '()'), ('<=', '=<'), ('<=', '<'), ('> ', '>= '), (' *', ' +'), ('1) root', '1] root'), ('root', 'Root'), ('  2)', ' 2)'), ('  2)', '  4)'), ('  3)', '  2)'), ('NDVI', 'ndvi'), ('NDVI >', 'NDWI >'), ('> 0.5', '> 0.50'),
                 ('0.5', '0.5000000000'), ('0.5', '.5'), ('\n', '\r\n'), ('\n', ''), ('1)', ' 1)'), ('9 9', '9  9'), ('2.25 *\n', '2.25 *'), ('2.25 *\n', '2.25 *\n\n'), ('2.25 *\n', '2.25 *\n# 1\n'), ('2.25 *\n', '2.25\n'), ('9 9 1 (9)\n', '9 9 1 (9) *\n')):
        put(f'{a!r} is {b!r}', two.replace(a, b, 1 if a != '0.5' else 2), TREE); case(f'{a!r} is {b!r}, no scene', ask([], (), [SECOND, two.replace(a, b, 1 if a != '0.5' else 2)]), TREE)
    put('no text', '', TREE); put('a newline', '\n', TREE); put('two trees in one text', two + two, TREE)
def ends():
    """Each number of the question at both ends of its range and beyond, where the answer depends on it."""
    global group; group = 'ends'; s = [(0, S)]; ok = (0, 1, 0, 1, 1)
    def put(name, bad, why, q, *want): case(name, q, *([why] if bad else want or ok))
    for i in range(8):
        for v, bad in ((-1, 1), (0, 0), (65_535, 0), (65_536, 1), (10 ** 30, 1)):
            l = list(S); l[i] = v; f = {0: 7, 1: 7, 2: 3, 3: 2, 4: 2, 5: 5, 6: 6, 7: 8}[i]; q = ask([(0, l)], trees=[[(f, {7: 60 * G, 8: 200 * G}.get(f, 0), 1, 2), 1, 2]], b=1); put(f'number {i + 1} of a scene is {v}', bad, SCENE, q, *([] if bad else model.month(q)))
    for t, bad in ((-1, 1), (0, 0), (84_004 * DAY, 0), (T13, 0), (T13 + 1, 1)):
        d = t // DAY; put(f'a scene at {t}', bad, TIME, ask([(t, S)], [(max(0, min(t, T13)), ONES)], w=one(max(0, min(d, 84_004)), 84_005)), *(ok if d <= 84_004 else (0, M, 1, 0, 0))); put(f'weather at {t}', bad, TIME, ask([(max(0, min(t, T13)), S)], [(t, ONES)], w=one(max(0, min(d, 84_004)), 84_005)), *(ok if d <= 84_004 else (0, M, 1, 0, 0)))
    for a, b, bad in ((5, 6, 0), (5, 5, 1), (6, 5, 1)): put(f'weather at {a} and {b}', bad, TIME, ask(s, [(a, ONES), (b, ONES)])); put(f'weather at 0, {a} and {b}', bad, TIME, ask(s, [(0, ONES), (a, ONES), (b, ONES)]))
    for v, bad in ((-E18 - 1, 1), (-E18, 0), (E18, 0), (E18 + 1, 1)):
        for c in range(4):
            for j in range(4): l = [[v] * 4 for _ in range(4)]; l[c][j] = v; l = [x if i == c else [0] * 4 for i, x in enumerate(l)]; l[c] = [v if i == j else M for i in range(4)]; put(f'number {j} of corner {c} is {v}', bad, WEATHER, ask(s, [(0, corners(*l))], [[(9, 0, 1, 2), 1, 2]], right=G * (c % 2), up=G * (c // 2), b=1), 0, 1 + (v > 0), 0, 1, 1)
        for k in range(17): put(f'quantity {k} is {v}', bad, WEATHER, ask(s, [(0, corners(v, v, v, v, k=k))], [[(9 + k, 0, 1, 2), 1, 2]], b=1), 0, 1 + (v > 0), 0, 1, 1)
        put(f'the last image has {v}', bad, WEATHER, ask(s, [(0, ONES), (DAY, corners(1, 1, 1, v, k=16))]))
    for v, bad in ((-1, 1), (0, 0), (G, 0), (G + 1, 1)):
        for n in ('right', 'up'): put(f'{n} is {v}', bad, PLACE, ask(s, [(0, corners(0, 10 * (n == 'right'), 10 * (n == 'up'), 10))], [[(9, 5, 1, 2), 1, 2]], b=1, **{n: v}), 0, 1 + (v == G), 0, 1, 1)
    for n in ('a', 'b'):
        for v, bad in ((-1, 1), (0, 1), (1, 0), (G, 0), (G + 1, 1)): put(f'{n} is {v}', bad, SCALE, ask(s, trees=[[3 * G // 10]], **({'a': 1, 'b': 1} | {n: v})), 0, {('a', 1): 3 * G // 10, ('a', G): 3 * G // 10 * G, ('b', 1): 3 * G // 10, ('b', G): 0}.get((n, v)), 0, 1, 1)
    for n, bad in ((399, 0), (400, 0), (401, 1)): put(f'{n} scenes', bad, SIZE, ask([(i, S) for i in range(n - 1)] + [(n, T)], trees=[[(2, G // 2, 1, 2), 0, G]], b=1), 0, (2 * G + n) // (2 * n), 0, n, n)
    for n, bad in ((4999, 0), (5000, 0), (5001, 1)): put(f'{n} weather images', bad, SIZE, ask(s, [(i, corners(v, v, v, v)) for i in range(n) for v in [10 ** 6 * (i == n - 1)]], [[(9, 200, 1, 2), 1, 2]], b=1), 0, 1 if n == 5000 else 2, 0, 1, 1)
    for n, bad in ((0, 1), (1, 0), (999, 0), (1000, 0), (1001, 1)): put(f'{n} trees', bad, TREE, ask(s, trees=[[n]] * (n - 1) + [[2 * n]] if n else [], b=1), 0, n + 1, 0, 1, 1)
    for n, bad in ((0, 1), (1, 0), (4, 0), (5, 1), (-1, 1), (-2, 1), (6, 1)):
        put(f'side {n}', bad, SIZE, ask(s, [(0, corners(*[[1] * (n * n)] * 4, other=1))] if n else [(0, [[[]] * 4] * 17)], side=n)); put(f'side {n} without weather', bad, SIZE, ask(s, (), side=n), 0, M, 2, 1, 0)
    for v, bad in ((-G - 1, 1), (-G, 0), (G, 0), (G + 1, 1)): put(f'a leaf of {v}', bad, TREE, ask(s, trees=[[v]], b=1), 0, v, 0, 1, 1)
    for t, bad in (([], 1), ([(2, 0, 1, 1), 7], 1), ([(2, 0, 1, 2), 7], 1), ([(2, 0, 1, 2), 7, 8, 9], 1), ([(2, 0, 0, 1), 7], 1), ([(26, 0, 1, 2), 7, 7], 1), ([(-1, 0, 1, 2), 7, 7], 1), ([(25, E18, 1, 2), 7, 8], 0), ([(25, E18 + 1, 1, 2), 7, 7], 1), ([(25, -E18, 1, 2), 8, 7], 0), ([(25, -E18 - 1, 1, 2), 7, 7], 1)): put(f'the tree {t}', bad, TREE, ask(s, trees=[t], b=1), 0, 7, 0, 1, 1)
    for w, bad, *want in ((one(0, 84_005), 0, *ok), (one(0, 84_006), 1), (one(-1, 1), 1), (one(1, 0), 1), ([1, 1970, 1, 1, 0, 0], 0, *ok), ([1, 1969, 12, 2, 0, 0], 1), ([1, 1970, 0, 1, 0, 0], 1), ([1, 1970, 13, 1, 0, 0], 1), ([1, 2199, 12, 1, 0, 0], 1), ([2, 1969, 0, 0, 0, 0], 1), ([2, 2199, 0, 0, 0, 0], 1), (steps(0, 9, 0, 1), 1),
                          (steps(0, 9, 10, 367), 1), (steps(0, 9, 10, 366, 1), 0, *ok)): put(f'windows {w}', bad, WINDOW, ask(s, w=w), *want)
    for n, bad in ((0, 1), (1, 0), (1000, 0), (1001, 1)): put(f'{n} months', bad, SIZE, ask(s, w=[1, 1970, 1, n, 0, 0]), *ok, *[M, 1, 0, 0] * (n - 1))
def refusals():
    """One fault with little else to look at, and two faults: each of a name beside each of every name behind it. A check that is left out where no figure is asked for would miss one."""
    global group; group = 'two faults'; s = (0, S); bad4 = corners(1, 1, 1, E18 + 1, k=16)
    names = [(WINDOW, dict(w=one(1, 0)), dict(w=[1, 1969, 1, 1, 0, 0]), dict(w=steps(0, 9, 0, 1))), (SIZE, dict(w=[1, 1970, 1, 0, 0, 0]), dict(w=steps(0, 1000, 1, 1)), dict(scenes=[s] * 401), dict(weather=[(i, ONES) for i in range(5001)]), dict(side=0, weather=()), dict(side=5, weather=()), dict(side=-1)),
        (SCENE, dict(scenes=[(0, S[:7] + [-1])]), dict(scenes=[(0, [65_536] + S[1:])]), dict(scenes=[s, (0, [M] * 7 + [65_536])])), (TIME, dict(scenes=[(-1, S)]), dict(scenes=[s, (T13 + 1, S)]), dict(weather=[(-1, ONES)]), dict(weather=[(T13 + 1, ONES)]), dict(weather=[(5, ONES), (5, ONES)])),
        (WEATHER, dict(weather=[(0, bad4)]), dict(weather=[(0, ONES), (9 * DAY, corners(-E18 - 1, 1, 1, 1))])), (PLACE, dict(right=-1), dict(right=G + 1), dict(up=-1), dict(up=G + 1)),
        (TREE, dict(trees=[]), dict(trees=[[1]] * 1001), dict(trees=[[(2, 5, 1, 1), 7]]), dict(trees=[FIRST, [G + 1]]), dict(trees=[FIRST, '1) root 9 9 1 (9)\n']), dict(trees=[[]])), (SCALE, dict(a=0), dict(a=G + 1), dict(b=0), dict(b=G + 1))]
    bare = {'': {}, 'no scene': dict(scenes=[]), 'no weather': dict(weather=()), 'no window': dict(w=steps(0, 9, 20, 30, 2)), 'a window without a day': dict(w=one(0, 0)), 'a scene without numbers': dict(scenes=[(0, [M] * 8)]), 'a scene on another day': dict(scenes=[(50 * DAY, S)]), 'neither scene nor weather': dict(scenes=[], weather=())}
    make = lambda k: ask(**({'scenes': [s]} | k | ({} if 'side' in k or k.get('weather') else {'side': 1})))
    for i, (x, *l) in enumerate(names):
        for u in l:
            for n, more in bare.items():
                if not u.keys() & more.keys(): case(f'{x} {list(u)} {l.index(u)}, {n}', make(u | more), x)
        for y, *r in names[i + 1:]:
            for (j, u), (k, z) in itertools.product(enumerate(l), enumerate(r)):
                for n, more in bare.items():
                    if not u.keys() & z.keys() and not more.keys() & {*u, *z} and not ('side' in u and 'weather' in z): case(f'{x} {list(u)} {j}, {y} {list(z)} {k}, {n}', make(z | u | more), x)
    # Two faults of one list.
    case('a scene with a bad number and a bad time', ask([(-1, S[:7] + [-1])]), SCENE); case('weather with a bad number and a bad time', ask([s], [(-1, bad4)]), TIME); case('401 scenes, the last with a bad number', ask([s] * 400 + [(0, [-1] * 8)]), SIZE)
    case('scenes: a bad time, and weather: a bad number', ask([(-1, S)], [(0, bad4)]), TIME); case('weather out of order, and a scene with a bad number', ask([(0, [-1] * 8)], [(5, ONES), (4, ONES)]), SCENE)
def forms():
    """Words that make no question."""
    global group; group = 'no question'; q = ask([(0, S)], trees=[FIRST, 'x']); n = len(q)
    case('nothing', [], NOTHING)
    for i in range(n): case(f'cut before {i}', q[:i], NOTHING)
    case('one word more', q + [0], NOTHING); case('one M more', q + [M], NOTHING); sevens = {i for i in range(14, 22)} | {i for i in range(24, 24 + 68)}
    for i in range(n):
        if i not in sevens: case(f'word {i} is M', q[:i] + [M] + q[i + 1:], NOTHING)
    for v in (-1, 2, G): case(f'leave is {v}', q[:8] + [v] + q[9:], NOTHING)
    for w in ([4, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, 31, 1, 0, 0], [0, 0, 31, 0, 1, 0], [0, 0, 31, 0, 0, 1], [1, 1970, 1, 1, 1, 0], [2, 1970, 1, 0, 0, 0], [3, 0, 9, 1, 1, 3]): case(f'windows {w}', w + q[6:], NOTHING); case(f'windows {w}, and a fault', w + [-1] + q[7:], NOTHING)
    i = len(q) - 3
    for v in (-2, 256, M): case(f'a character {v}', q[:-1] + [v], NOTHING)
    for v in (-1, 0, 2): case(f'{v} characters', q[:-2] + [v] + q[-1:], NOTHING)
    case('a text of the size -2', q[:i] + [-2] + q[i + 1:], NOTHING); j = 24 + 68; assert q[j] == 2 and q[j + 1] == 3
    for v in (-1, 0, 1, 3): case(f'{v} trees', q[:j] + [v] + q[j + 1:], NOTHING)
    for v in (-1, 2, 5): case(f'a node of the kind {v}', q[:j + 2] + [v] + q[j + 3:], NOTHING)

def by_chance(count, seed):
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    def grown(n):
        """A tree by chance: each split names the next node and one behind all of its first side."""
        if n == 1: return [pick((r.randint(-9, 30), r.randint(0, 3 * 10 ** 6)))]
        f = r.randint(0, 25) if r.random() < .5 else pick((2, 9, 12)); limit = {7: r.randint(0, 20 * G), 8: r.randint(149 * G, 150 * G)}.get(f, r.randint(-G, G) if f < 7 else r.randint(-4, 40)); k = r.randint(1, n - 1)
        a, b = grown(k), grown(n - k); up = lambda t, d: [x if isinstance(x, int) else (x[0], x[1], x[2] + d, x[3] + d) for x in t]; return [(f, limit, 1, 1 + len(a)), *up(a, 1), *up(b, 1 + len(a))]
    for i in range(count):
        side = pick((1, 1, 2, 3)); num = lambda: M if r.random() < gap else r.randint(-5, 40); gap = pick((0, .02, .3)); days = pick((1, 3))
        times = sorted(r.sample(range(0, days * 24, 3), r.randint(0, min(6, days * 8)))); weather = [(t * HOUR, [[[num() for _ in range(side * side)] for _ in range(4)] for _ in range(17)]) for t in times]
        scenes = [(r.randrange(0, days * 24) * HOUR, [M if r.random() < .02 else r.randint(0, 9) for _ in range(8)]) for _ in range(r.randint(0, 6))]; trees = [grown(r.randint(1, 6)) for _ in range(r.randint(1, 4))]
        if i % 3 == 0: trees = [model.forest.text_of(t, r) if pick((0, 1)) else t for t in trees]
        w = pick((one(0, days), one(1, 3), steps(0, 3, 1, 2, r.randint(0, 2)), [1, 1970, 1, 2, 0, 0])); q = ask(scenes, weather, trees, w, right=pick((0, G, r.randint(0, G), G // 2)), up=pick((0, G, r.randint(0, G), G // 2)), leave=r.randint(0, 1), a=pick((1, 7, 1000)), b=pick((1, 3, 10 ** 4)), side=side); same(f'{i}', q)
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, G + 1)); same(f'{i} with a change', q)

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def by_hand():
    """The answers that were worked out by hand."""
    asked.clear(); words(); worked(); second(); texts(); ends(); return [x for x in asked if x[0] != 'ends, model']
def answers(folder, questions, work, program='month'):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / f'image_chains_2_{program}'), file, out], check=True, stdout=subprocess.DEVNULL); return out.read_text().split('\n')[:-1]
def all_cases(count, seed): asked.clear(); words(); worked(); second(); texts(); ends(); refusals(); forms(); by_chance(count, seed); return asked
def main(folder, count=1500, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}; met = {}
    if len({(g, n) for g, n, _, _ in l}) != len(l): print('two examples have one name'); wrong += 1
    with tempfile.TemporaryDirectory() as t: got = answers(folder, [x[2] for x in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1; ours = model.month(q)
        if g == 'by chance': k = ours[0] if len(ours) < 2 else 'figures' if 0 in ours[2::4] else 'no figure'; met[k] = met.get(k, 0) + 1
        if text(want) != a or want != ours:
            wrong += 1
            if wrong < 25: print(g, '|', name, '\n  ', text(q)[:200], '\n   wanted', want[:16], 'got', a[:100], 'model', ours[:16])
    if count >= 1000 and not all(met.get(k, 0) >= 20 for k in ('figures', 'no figure', NOTHING)): print('too few of a kind by chance:', met); wrong += 1
    print(', '.join(f'{n} {g}' for g, n in tally.items()) + f'; {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
