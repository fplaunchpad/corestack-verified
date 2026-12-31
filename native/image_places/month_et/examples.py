"""The examples of section 6 of rule_11.md for a month of evapotranspiration and others at the ends of each range, with answers worked out from the words, and questions made
by chance with the answers of model.py. examples.py FOLDER [COUNT SEED] runs them all, for the program image_places_month_et in FOLDER, and examples.py model asks model.py
alone. Each stands as [h(name, question, answer)]; M is missing. The answer is 0 and for each window the figure, the reason, the scenes and those with a value, or a refusal."""
import math, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; G, E18, DAY = 10 ** 9, 10 ** 18, 86_400_000; HOUR = DAY // 24; T13 = 10 ** 13; asks = []; group = ''
NOTHING, WINDOW, SIZE, SCENE, TIME, POSITION, BLOCK, WEATHER, CELLS, TREE, SCALE = 2, 11, *range(13, 22)
def h(name, question, *answer): asks.append((group, name, list(question), list(answer)))

# {1 Questions}
def at(x, y): return round(F(x) * G), round(F(y) * G)
def one(f, t): return [0, f, t, 0, 0, 0]
def steps(a, b, s, l, end=0): return [3, a, b, s, l, end]
# The place 1/8, 1/8 is the centre of the cell 720, 359 of `quarter`, and 77.5, 12.5 that of the cell 257, 77 of `degree`, which stands on the cells from 1028, 308 on.
FINE, ONE = at('0.125', '0.125'), (720, 359, 1, 1); WHOLE, SIXTEEN = at('77.5', '12.5'), (1028, 308, 4, 4); INDIA, FOURS = at('78.05', '13.4'), (1028, 304, 8, 8); NEAR = (1031, 305, 2, 2)
S, T = [1, 1, 1, 1, 3, 1, 1, 1], [1, 1, 1, 1, 4, 1, 1, 1]                          # B5 is 3 and 4, so the feature 2 is 0.5 and 0.6
FIRST, SECOND = [(2, G // 2, 1, 2), 1_000_000, 2_250_000], [1_200_000]           # together 1,100,000 for S and 1,725,000 for T
def image(t, lists, size=1, other=G): return t, [list(lists.get(k, [other] * size)) for k in range(17)]
def every(t, l): return image(t, {k: l for k in range(17)}, len(l))
def tree(t): return [-1, len(t), *map(ord, t)] if isinstance(t, str) else [len(t), *(w for n in t for w in ([0, n] if isinstance(n, int) else [1, *n]))]
def ask(scenes=((0, S),), weather=None, trees=(FIRST, SECOND), w=(0, 0, 31, 0, 0, 0), spot=FINE, block=ONE, degree=0, leave=1, a=1, b=1):
    if weather is None: weather = [image(0, {}, max(0, block[2]) * max(0, block[3]))]
    return [*w, *spot, *block, degree, leave, a, b, len(scenes), *(x for t, v in scenes for x in (t, *v)), len(weather), *(v for t, l in weather for v in (t, *(x for q in l for x in q))), len(trees), *(x for t in trees for x in tree(t))]
def shows(k, limit):
    """Two trees that have the mean 2 when quantity [k] is at most [limit] billionths and above [limit] - 1, and else 6.5 or 50.5."""
    return dict(trees=[[(9 + k, limit, 1, 2), 1, 10], [(9 + k, limit - 1, 1, 2), 100, 3]], a=2)
def worth(name, value, spot, block, weather, k=0, **more):
    """Quantity [k] is [value] billionths of its unit. This is seen to the next whole number of billionths."""
    h(name, ask(weather=weather, spot=spot, block=block, **more, **shows(k, math.ceil(value))), 0, 4, 0, 1, 1)
def put(size, *there, other=M):
    l = [other] * size
    for i, v in there: l[i] = v
    return l
def blocks(*rows): return [v for row in rows for _ in range(4) for v in row for _ in range(4)]    # whole degrees as their 16 cells, row by row
def corner(low_left, low_right, up_left, up_right): return blocks((up_left, up_right), (low_left, low_right))
COAST = put(16, *((i, 10 * G) for i in (0, 1, 4, 5)), (2, 50 * G))    # four numbers of the north-west group and one of the north-east group

# {1 By hand}
def words():
    global group; group = 'of the rule'; s, t = (0, S), (DAY, T); two = [image(0, {}), image(DAY, {})]
    h('two scenes', ask([s, t], two), 0, 1_412_500, 0, 2, 2); h('two scenes in millimetres', ask([s, t], two, b=10 ** 6), 0, 1, 0, 2, 2); h('the second has no weather', ask([s, t]), 0, 1_100_000, 0, 2, 1)
    h('no scene', ask([]), 0, M, 1, 0, 0); h('no weather', ask(weather=[]), 0, M, 2, 1, 0); h('two months', ask([s, (40 * DAY, T)], [image(0, {}), image(40 * DAY, {})], w=[1, 1970, 1, 2, 0, 0]), 0, 1_100_000, 0, 1, 1, 1_725_000, 0, 1, 1)
    # The weather of the examples 8 to 11 of the rule: the same place, the same cells and the same numbers.
    worth('8', F(335, 100) * G, INDIA, FOURS, [every(0, corner(G, 2 * G, 3 * G, 4 * G))], degree=1); worth('9', F(9, 10) * G, INDIA, NEAR, [every(0, [2 * G, 3 * G, 0, G])])
    left = every(0, corner(100 * G, M, M, M)); worth('11', 100 * G, INDIA, FOURS, [left], degree=1); h('11 none', ask(weather=[left], spot=INDIA, block=FOURS, degree=1, leave=0), 0, M, 2, 1, 0)
    # At the coast. The five numbers count alike: (4 x 10 + 50) / 5 = 18. With the weights of `code` it is (255 x 10 + 64 x 50) / 319 = 18.025, and the tree goes the other way: 2 and not 1.
    sea = [every(0, COAST)]; worth('10 alike', 18 * G, WHOLE, SIXTEEN, sea, degree=1); h('the coast', ask(weather=sea, spot=WHOLE, block=SIXTEEN, degree=1, trees=[[(9, 18_010_000_000, 1, 2), 1, 2]]), 0, 1, 0, 1, 1)
    # The place is the centre of a cell, so the three others have the weight 0. That they are M changes nothing, also with `none`; that the cell itself is M does.
    for leave in (0, 1):
        k = dict(spot=FINE, block=(720, 359, 2, 2), leave=leave); h(f'cells with the weight 0 are M, {leave}', ask(weather=[every(0, [7 * G, M, M, M])], **k), 0, 1_100_000, 0, 1, 1)
        h(f'the cell with the weight 1 is M, {leave}', ask(weather=[every(0, [M, 7 * G, 7 * G, 7 * G])], **k), 0, M, 2, 1, 0); h(f'the others are not in the block, {leave}', ask(leave=leave), 0, 1_100_000, 0, 1, 1)
def place():
    """The place, and which cells it needs. A cell with the weight 0 is not needed."""
    global group; group = 'the place'; n = [G, 2 * G, 3 * G, 4 * G]
    # From one centre to the next: the weights are linear, and a billionth of a degree is 4 billionths of a cell of `quarter` and one of `degree`.
    for i, (x, v) in enumerate((('0.125', 1), ('0.1875', '1.25'), ('0.25', '1.5'), ('0.3125', '1.75'), ('0.375', 2))): worth(f'to the east {i}', F(v) * G, at(x, '0.125'), (720, 359, 3, 2), [every(0, [G, 2 * G, 3 * G, 0, 0, 0])])
    for i, (y, v) in enumerate((('0.125', 1), ('0.0625', '1.5'), ('0', 2), ('-0.0625', '2.5'), ('-0.125', 3))): worth(f'to the south {i}', F(v) * G, at('0.125', y), (720, 359, 2, 3), [every(0, [G, 0, 3 * G, 0, 5 * G, 0])])
    big = lambda *l: [every(0, [v * E18 for v in l])]
    worth('a billionth of a degree to the east', 4 * G, at('0.125000001', '0.125'), (720, 359, 2, 1), big(0, 1)); worth('to the west', 4 * G, at('0.124999999', '0.125'), (719, 359, 2, 1), big(1, 0))
    worth('to the south', 4 * G, at('0.125', '0.124999999'), (720, 359, 1, 2), big(0, 1)); worth('to the north', 4 * G, at('0.125', '0.125000001'), (720, 358, 1, 2), big(1, 0))
    for name, x, y, l in (('east', '77.500000001', '12.5', (0, 1, 0, 0)), ('south', '77.5', '12.499999999', (1, 0, 0, 0)), ('west', '78.499999999', '12.5', (0, 0, 1, 0)), ('north', '77.5', '11.500000001', (0, 0, 1, 0))):
        worth(f'whole degrees, a billionth to the {name}', G, at(x, y), (1028, 308, 8, 8), big(*blocks((l[2], l[3]) if name in ('west', 'north') else (l[2], l[1]), (l[0], 0))), degree=1)
    # The first and the last cell of the grid, and the sides beyond their centres, where a cell is needed that the grid does not have.
    ends = [('-179.875', '0.125', (0, 359)), ('179.875', '0.125', (1439, 359)), ('0.125', '-59.875', (720, 599)), ('0.125', '59.875', (720, 120)), ('-179.875', '-59.875', (0, 599)), ('179.875', '59.875', (1439, 120))]
    for x, y, c in ends: worth(f'the centre at {x} {y}', 7 * G, at(x, y), (*c, 1, 1), [every(0, [7 * G])])
    for x, y, b in (('-180', '0.125', (0, 359, 2, 1)), ('180', '0.125', (1438, 359, 2, 1)), ('-179.875000001', '0.125', (0, 359, 2, 1)), ('179.875000001', '0.125', (1438, 359, 2, 1)), ('0.125', '-60', (720, 598, 1, 2)), ('0.125', '-59.875000001', (720, 598, 1, 2))): h(f'no cell beyond {x} {y}', ask(spot=at(x, y), block=b), CELLS)
    worth('at 60 degrees north', 8 * G, at('0.125', '60'), (720, 119, 1, 2), [every(0, [7 * G, 9 * G])]); worth('whole degrees at 60 north', 8 * G, at('0.5', '60'), (720, 116, 4, 8), [every(0, [7 * G] * 16 + [9 * G] * 16)], degree=1)
    worth('whole degrees, the first cell', 7 * G, at('-179.5', '59.5'), (0, 120, 4, 4), [every(0, [7 * G] * 16)], degree=1); worth('whole degrees, the last cell', 7 * G, at('179.5', '-59.5'), (1436, 596, 4, 4), [every(0, [7 * G] * 16)], degree=1)
    for x, y in (('-179.500000001', '0.5'), ('179.500000001', '0.5'), ('0.5', '-59.500000001')): h(f'whole degrees, no cell beyond {x} {y}', ask(spot=at(x, y), block=(0, 400, 400, 200) if x[0] == '-' else (1040, 400, 400, 200) if x[0] == '1' else (720, 400, 8, 200), weather=[], degree=1), CELLS)
    # Four cells are needed, two of them, or one. Each is left out in its turn, with and without weather and scenes.
    needs = {'four': (INDIA, [(1031, 305), (1032, 305), (1031, 306), (1032, 306)]), 'two, east': (at('0.25', '0.125'), [(720, 359), (721, 359)]), 'two, south': (at('0.125', '0'), [(720, 359), (720, 360)]), 'one': (FINE, [(720, 359)]),
             'four, near the first': (at('0.125000001', '0.124999999'), [(720, 359), (721, 359), (720, 360), (721, 360)]), 'four, near the last': (at('0.374999999', '-0.124999999'), [(720, 359), (721, 359), (720, 360), (721, 360)])}
    empty = {'': {}, 'no image': dict(weather=[]), 'no scene': dict(scenes=[]), 'neither': dict(scenes=[], weather=[]), 'no window': dict(w=steps(0, 9, 20, 30, 2)), 'a scene without numbers': dict(scenes=[(0, [M] * 8)]), 'a scene outside the window': dict(scenes=[(40 * DAY, S)]), 'none': dict(leave=0), 'one leaf': dict(trees=[[5]])}
    said = {'': (0, 1_100_000, 0, 1, 1), 'no image': (0, M, 2, 1, 0), 'no scene': (0, M, 1, 0, 0), 'neither': (0, M, 1, 0, 0), 'no window': (0,), 'a scene without numbers': (0, M, 2, 1, 0), 'a scene outside the window': (0, M, 1, 0, 0), 'none': (0, 1_100_000, 0, 1, 1), 'one leaf': (0, 5, 0, 1, 1)}
    for name, (spot, cells) in needs.items():
        k, r = cells[0]; w = max(c for c, _ in cells) - k + 1; height = max(c for _, c in cells) - r + 1
        for what, more in empty.items():
            h(f'needs {name}, all there, {what}', ask(spot=spot, block=(k, r, w, height), **more), *said[what]); h(f'needs {name}, in a wide block, {what}', ask(spot=spot, block=(k - 1, r - 2, w + 3, height + 3), **more), *said[what])
            for side, b in (('west', (k + 1, r, w, height)), ('east', (k - 1, r, w, height)), ('north', (k, r + 1, w, height)), ('south', (k, r - 1, w, height))): h(f'needs {name}, not in the {side}, {what}', ask(spot=spot, block=b, **more), CELLS)
    for what, more in empty.items():    # 257 to 258 and 76 to 77: the cells 1028 to 1035 and 304 to 311
        h(f'whole degrees, all there, {what}', ask(spot=INDIA, block=FOURS, degree=1, **more), *said[what])
        for b in ((1029, 304, 8, 8), (1028, 305, 8, 8), (1028, 304, 7, 8), (1028, 304, 8, 7), (1031, 307, 2, 2)): h(f'whole degrees, block {b}, {what}', ask(spot=INDIA, block=b, degree=1, **more), CELLS)
        h(f'one whole degree, {what}', ask(spot=WHOLE, block=SIXTEEN, degree=1, **more), *said[what])
        for b in ((1029, 308, 4, 4), (1027, 308, 4, 4), (1028, 309, 4, 4), (1028, 307, 4, 4), (1028, 308, 3, 4), (1028, 308, 4, 3)): h(f'one whole degree, block {b}, {what}', ask(spot=WHOLE, block=b, degree=1, **more), CELLS)
        for (x, y), b in ((('78', '12.5'), (1028, 308, 8, 4)), (('77.5', '12'), (1028, 308, 4, 8))):
            h(f'two whole degrees {x} {y}, {what}', ask(spot=at(x, y), block=b, degree=1, **more), *said[what]); h(f'one of two whole degrees {x} {y}, {what}', ask(spot=at(x, y), block=SIXTEEN, degree=1, **more), CELLS)
def cells():
    """Each number of a block goes to its cell, its quantity, its image and its scene."""
    global group; group = 'cells'
    for k in range(17):
        for i, (c, v) in enumerate((((1031, 305), F(3, 100)), ((1032, 305), F(7, 100)), ((1031, 306), F(27, 100)), ((1032, 306), F(63, 100)))):
            b = (1030, 304, 5, 4); n = (c[1] - 304) * 5 + c[0] - 1030; l = put(20, (n, 100 * G), other=0); worth(f'quantity {k}, cell {i}', v * 100 * G, INDIA, b, [image(0, {k: l}, 20)], k)
            h(f'quantity {k}, cell {i} is M, none', ask(weather=[image(0, {k: put(20, (n, M), other=G)}, 20)], spot=INDIA, block=b, leave=0), 0, M, 2, 1, 0); worth(f'quantity {k}, cell {i} is M', 3 * G, INDIA, b, [image(0, {k: put(20, (n, M), other=3 * G)}, 20)], k)
        h(f'quantity {k} is M', ask(weather=[image(0, {k: [M]})]), 0, M, 2, 1, 0)
    for i in range(16):    # one whole degree in a wider block, and each of its 16 numbers alone
        b = (1027, 307, 6, 7); n = lambda j: (1 + j // 4) * 6 + 1 + j % 4
        worth(f'number {i} of 16', 9 * G, WHOLE, b, [every(0, put(42, (n(i), 9 * G)))], degree=1, k=i); worth(f'number {i} of 16 beside others', F(17 + 15 * 1, 16) * G, WHOLE, b, [every(0, put(42, (n(i), 17 * G), other=G))], degree=1, k=i)
        worth(f'number {i} of 16 is M', G, WHOLE, b, [every(0, put(42, (n(i), M), other=G))], degree=1, k=i, leave=0)
    for i in range(64):    # four whole degrees: the weights are 0.45 x 0.9 and 0.55 x 0.9 in the north, and 0.45 x 0.1 and 0.55 x 0.1 in the south
        east, south = i % 8 > 3, i // 8 > 3; worth(f'number {i} of 64', F(55 if east else 45, 100) * F(1 if south else 9, 10) * 100 * G, INDIA, FOURS, [every(0, put(64, (i, 1600 * G), other=0))], degree=1, k=i % 17)
    for i in range(64): worth(f'number {i} of 64 is M', 3 * G, INDIA, FOURS, [every(0, put(64, (i, M), other=3 * G))], degree=1, k=i % 17, leave=0)
    # The cells have 1, 2, 3 and 4 units, which make 0.045 + 0.11 + 1.215 + 1.98 = 3.35. One is left out with its weight.
    for name, l, v in (('south-west', (M, 2, 3, 4), F(3305, 955)), ('south-east', (1, M, 3, 4), F(3240, 945)), ('north-west', (1, 2, M, 4), F(2135, 595)), ('north-east', (1, 2, 3, M), F(1370, 505))):
        there = [every(0, corner(*(n and n * G for n in l)))]; worth(f'the {name} is M', v * G, INDIA, FOURS, there, degree=1); h(f'the {name} is M, none', ask(weather=there, spot=INDIA, block=FOURS, degree=1, leave=0), 0, M, 2, 1, 0)
    # The numbers of a cell that does not count change nothing, whatever they are, within their range.
    for v in (M, 0, E18, -E18): h(f'cells that do not count are {v}', ask(weather=[image(0, {k: put(9, (4, G), other=v) for k in range(17)}, 9)], block=(719, 358, 3, 3), leave=0), 0, 1_100_000, 0, 1, 1)
    for v in (E18 + 1, -E18 - 1): h(f'a cell that does not count is {v}', ask(weather=[image(0, {16: put(9, (8, v), other=G)}, 9)], block=(719, 358, 3, 3)), WEATHER)
    # Each image has the mean of its numbers of the cell, then the images have theirs, and then the weights count. With 1 and 3 in one image and 1 in the other it is (2 + 1) / 2 = 1.5, and
    # with 0 and 30, and 0 and a gap, (15 + 0) / 2 = 7.5. For each number over the images first it would be 2 and 15.
    two = lambda l, m: [every(-1 + DAY // 2, l), every(DAY // 2, m)]; noon = [(DAY // 2, S)]
    worth('the numbers of an image first', F(3, 2) * G, WHOLE, SIXTEEN, two(put(16, (0, G), (9, 3 * G)), put(16, (0, G))), scenes=noon, degree=1); worth('a gap in one of two images', F(15, 2) * G, WHOLE, SIXTEEN, two(put(16, (0, 0), (1, 30 * G)), put(16, (0, 0))), scenes=noon, degree=1); worth('two images of one number', 3 * G, FINE, ONE, two([G], [5 * G]), scenes=noon); worth('the second is M', G, FINE, ONE, two([G], [M]), scenes=noon)
def time():
    """Scenes, images and windows: which image counts for which scene, and that none is cut off."""
    global group; group = 'time'; noon = DAY // 2; t0 = 3 * DAY
    for d, there in ((-noon - 1, 0), (-noon, 1), (0, 1), (noon - 1, 1), (noon, 0)): h(f'weather {d} from the scene', ask([(t0, S)], [image(t0 + d, {})]), 0, *((1_100_000, 0, 1, 1) if there else (M, 2, 1, 0)))
    for t, n in ((2 * DAY - 1, 0), (2 * DAY, 1), (5 * DAY - 1, 1), (5 * DAY, 0)): h(f'a scene at {t}', ask([(t, S)], [image(t, {})], w=one(2, 5)), 0, *((1_100_000, 0, 1, 1) if n else (M, 1, 0, 0)))
    for n in (1, 2, 3, 9, 32, 33, 100, 399, 400):
        l = [(i, S) for i in range(n - 1)] + [(n, T)]; h(f'{n} scenes, the last is another', ask(l, b=10), 0, math.floor(F(1_100_000 * (n - 1) + 1_725_000, 10 * n) + F(1, 2)), 0, n, n); h(f'{n} scenes, the first is another', ask(l[::-1], b=10), 0, math.floor(F(1_100_000 * (n - 1) + 1_725_000, 10 * n) + F(1, 2)), 0, n, n)
    for n in (1, 2, 3, 9, 33, 100, 1000, 5000):
        l = [image(i, {}, other=0) for i in range(n - 1)] + [image(n, {}, other=n * G)]; worth(f'{n} images of one day, the last counts', G, FINE, ONE, l, k=n % 17); worth(f'{n} images of one day, the first counts', G, FINE, ONE, [image(0, {}, other=n * G), *(image(i, {}, other=0) for i in range(1, n))], k=n % 17)
        h(f'{n} images on their days, a scene on the last', ask([((n - 1) * DAY, S)], [image(i * DAY, {}) for i in range(n)], w=one(0, n)), 0, 1_100_000, 0, 1, 1)
    for i in range(8): v = list(S); v[i] = M; h(f'number {i + 1} of a scene is M', ask([(0, v), (0, T)]), 0, 1_725_000, 0, 2, 1)
    for n in (1, 2, 50, 1000): h(f'{n} trees', ask(trees=[[3]] * (n - 1) + [[3 + 2 * n]]), 0, 5, 0, 1, 1)
    # B1 to B7 are 100, 200, 300, 10, 30, 70 and 90 and T is 1000, so each of the features 0 to 8 shows whether these stand at their places.
    for f, v in enumerate((662_942_505, -400_000_000, 500_000_000, 818_181_819, 740_740_741, 400_000_000, -500_000_000, 173_712_598_426, 152_418_020_000)):
        for d, n in ((0, 1), (-1, 2)): h(f'feature {f}, limit {v + d}', ask([(0, [100, 200, 300, 10, 30, 70, 90, 1000])], trees=[[(f, v + d, 1, 2), 1, 2]]), 0, n, 0, 1, 1)
    h('a text for a tree', ask(trees=['1) root 9 9 1 (9)\n  2) NDVI <= 0.5 9 9 0.000001 *\n  3) NDVI > 0.5 9 9 0.000002 *\n'], scenes=[(0, S), (1, T)], b=1), 0, 2, 0, 2, 2); h('a half goes up', ask(trees=[[1], [2]]), 0, 2, 0, 1, 1); h('below 0 too', ask(trees=[[-1], [-2]]), 0, -1, 0, 1, 1)
    h('scale 3 / 2', ask(trees=[[5]], a=3, b=2), 0, 8, 0, 1, 1); h('scale 2 / 3', ask(trees=[[5]], a=2, b=3), 0, 3, 0, 1, 1); h('all scales', ask(trees=[[G]], a=G, b=1), 0, G * G, 0, 1, 1)
    three = [(0, S), (20 * DAY, T), (40 * DAY, S)]; w3 = [image(t, {}) for t, _ in three]
    h('steps that overlap', ask(three, w3, w=steps(0, 45, 15, 30, 1)), 0, 1_412_500, 0, 2, 2, 1_412_500, 0, 2, 2, 1_100_000, 0, 1, 1, M, 1, 0, 0); h('steps, cut', ask(three, w3, w=steps(0, 40, 20, 30)), 0, 1_412_500, 0, 2, 2, 1_725_000, 0, 1, 1, M, 1, 0, 0)
    h('steps, fit', ask(three, w3, w=steps(0, 40, 20, 30, 2)), 0, 1_412_500, 0, 2, 2); h('a year', ask([(181 * DAY, S), (181 * DAY - 1, T)], [image(181 * DAY, {})], w=[2, 1970, 0, 0, 0, 0]), 0, 1_100_000, 0, 1, 1); h('a year without a scene', ask(three, w3, w=[2, 1970, 0, 0, 0, 0]), 0, M, 1, 0, 0)
FAULTS = [(WINDOW, dict(w=one(1, 0)), dict(w=[1, 1969, 1, 1, 0, 0]), dict(w=steps(0, 9, 0, 1))), (SIZE, dict(w=[1, 1970, 1, 0, 0, 0]), dict(w=steps(0, 1000, 1, 1)), dict(scenes=[(0, S)] * 401), dict(weather=[image(i, {}) for i in range(5001)])),
    (SCENE, dict(scenes=[(0, S[:7] + [-1])]), dict(scenes=[(0, S), (0, [65_536] + S[1:])]), dict(scenes=[(40 * DAY, [M] * 7 + [65_536])])), (TIME, dict(scenes=[(-1, S)]), dict(scenes=[(0, S), (T13 + 1, S)]), dict(weather=[image(-1, {})]), dict(weather=[image(T13 + 1, {})]), dict(weather=[image(1, {}), image(1, {})]), dict(weather=[image(1, {}), image(2, {}), image(0, {})])),
    (POSITION, dict(spot=at('0.125', '60.000000001')), dict(spot=at('0.125', '-60.000000001')), dict(spot=at('180.000000001', '0.125')), dict(spot=at('-180.000000001', '0.125'))),
    (BLOCK, dict(block=(720, 359, 0, 1)), dict(block=(720, 359, 1, 0)), dict(block=(-1, 359, 1, 1)), dict(block=(720, -1, 1, 1)), dict(block=(1440, 359, 1, 1)), dict(block=(720, 600, 1, 1)), dict(block=(720, 359, 401, 1)), dict(block=(720, 199, 1, 401)), dict(block=(720, 359, -1, -1))),
    (WEATHER, dict(weather=[image(0, {16: [E18 + 1]})]), dict(weather=[image(0, {}), image(9 * DAY, {0: [-E18 - 1]})])), (CELLS, dict(spot=INDIA), dict(block=(0, 0, 1, 1)), dict(degree=1)),
    (TREE, dict(trees=[]), dict(trees=[[1]] * 1001), dict(trees=[[(2, 5, 1, 1), 7]]), dict(trees=[FIRST, [G + 1]]), dict(trees=[FIRST, '1) root 9 9 1 (9)\n']), dict(trees=[[]])), (SCALE, dict(a=0), dict(a=G + 1), dict(b=0), dict(b=G + 1), dict(a=-1))]
def refusals():
    """Each refusal beside each later one, and beside little else: a check that is left out where no figure is asked for would miss one."""
    global group; group = 'two faults'; bare = {'': {}, 'no scene': dict(scenes=[]), 'no weather': dict(weather=[]), 'neither': dict(scenes=[], weather=[]), 'no window': dict(w=steps(0, 9, 20, 30, 2)), 'a scene without numbers': dict(scenes=[(0, [M] * 8)]), 'a scene outside the window': dict(scenes=[(40 * DAY, S)]), 'none': dict(leave=0), 'a wide block': dict(block=(719, 358, 3, 3)), 'one leaf': dict(trees=[[5]])}
    for i, (x, *l) in enumerate(FAULTS):
        for u in l:
            for n, more in bare.items():
                sizes = 'block' in u and 'weather' in more or 'weather' in u and 'block' in more
                if not u.keys() & more.keys() and not (sizes and more.get('weather') != []): h(f'{x} {list(u)} {l.index(u)}, {n}', ask(**u, **more), x)
        for y, *r in FAULTS[i + 1:]:
            for j, u in enumerate(l):
                for k, z in enumerate(r):
                    if not u.keys() & z.keys() and not ('block' in u and 'weather' in z and u['block'][2:] != (1, 1)) and not ('weather' in u and 'block' in z and z['block'][2:] != (1, 1)):
                        for n in ('', 'no scene', 'no weather'):
                            if not bare[n].keys() & {*u, *z}: h(f'{x} {list(u)} {j}, {y} {list(z)} {k}, {n}', ask(**u, **z, **bare[n]), x)
    h('401 scenes, the last with a bad number', ask([(0, S)] * 400 + [(0, [-1] * 8)]), SIZE); h('a scene with a bad number and a bad time', ask([(-1, [-1] * 8)]), SCENE); h('an image with a bad number and a bad time', ask(weather=[image(-1, {0: [E18 + 1]})]), TIME)
def ends():
    global group; group = 'ends'; ok = 1_100_000, 0, 1, 1
    h('400 scenes', ask([(0, S)] * 400), 0, 1_100_000, 0, 400, 400); h('5,000 images', ask(weather=[image(i, {}) for i in range(5000)]), 0, *ok); h('1,000 trees', ask(trees=[[7]] * 1000), 0, 7, 0, 1, 1)
    h('the last moment', ask([(T13, S)], [image(T13, {})], w=one(115_740, 115_741)), WINDOW); h('a scene at the last moment', ask([(T13, S), (0, S)], [image(0, {}), image(T13, {})]), 0, *ok)
    for v in (0, 65_535): h(f'a scene of {v}', ask([(0, [v] * 8)], trees=[[7]]), 0, 7, 0, 1, 1)
    for v, n in ((E18, 2), (-E18, 1)): h(f'weather of {v}', ask(weather=[image(0, {}, other=v)], trees=[[(12, 0, 1, 2), 1, 2]]), 0, n, 0, 1, 1)
    for b in ((720, 359, 400, 1), (720, 200, 1, 400), (720, 359, 400, 40), (1040, 359, 400, 1)): h(f'a block {b}', ask(block=b, weather=[], spot=FINE if b[0] == 720 else at('179.875', '0.125')), 0, M, 2, 1, 0)
    for b in ((720, 359, 401, 1), (720, 199, 1, 401), (1041, 359, 400, 1), (720, 201, 1, 400)): h(f'no block {b}', ask(block=b, weather=[], spot=FINE if b[0] == 720 else at('179.875', '0.125')), BLOCK)
    for a, b, n in ((1, 1, 7), (G, G, 7), (1, G, 0), (G, 1, 7 * G)): h(f'scale {a} {b}', ask(trees=[[7]], a=a, b=b), 0, n, 0, 1, 1)
    # The NDVI is 1/2, and a limit is from -10^18 to 10^18 billionths.
    for v, *want in ((E18, 0, 10, 0, 1, 1), (-E18, 0, 20, 0, 1, 1), (E18 + 1, TREE), (-E18 - 1, TREE)): h(f'a limit of {v}', ask(trees=[[(2, v, 1, 2), 10, 20]]), *want)
    h('a limit of 10^18 + 1 in the last of two trees, no scene', ask((), trees=[[5], [(2, E18 + 1, 1, 2), 10, 20]]), TREE)
    # Each of the 17 lists has another number, k + 1 for quantity k, so the order of the lists on the line shows.
    lists = image(0, {k: [(k + 1) * G] for k in range(17)})
    for k in range(17): h(f'list {k} is quantity {k}', ask(weather=[lists], **shows(k, (k + 1) * G)), 0, 4, 0, 1, 1)
    for n, w in ((1, 0), (1000, 0)): h(f'{n} months', ask(w=[1, 1970, 1, n, 0, 0]), 0, *ok, *[M, 1, 0, 0] * (n - 1))
def forms():
    """Words that make no question."""
    global group; group = 'no question'; q = ask(block=(720, 359, 2, 1), weather=[image(0, {}, 2)], trees=[FIRST, 'x']); n = len(q); h('nothing', [], NOTHING); h('one word more', q + [0], NOTHING); h('one M more', q + [M], NOTHING); numbers = {*range(18, 26), *range(28, 62)}
    for i in range(n): h(f'cut before {i}', q[:i], NOTHING)
    for i in range(n):
        if i not in numbers: h(f'word {i} is M', q[:i] + [M] + q[i + 1:], NOTHING)
    for i in (12, 13):
        for v in (-1, 2, G): h(f'the flag {i} is {v}', q[:i] + [v] + q[i + 1:], NOTHING)
    for i, l in ((16, (-1, 0, 2)), (26, (-1, 0, 2)), (62, (-1, 0, 1, 3)), (63, (-2, 0, 2, 4)), (64, (-1, 2, 5)), (n - 2, (-1, 0, 2)), (n - 1, (-2, 256))):
        for v in l: h(f'word {i} is {v}', q[:i] + [v] + q[i + 1:], NOTHING)
    for c, why in ((-1, NOTHING), (0, TREE), (255, TREE)): h(f'a text of the character {c}', q[:-1] + [c], why)
    for l in ((120, 256), (-1, 120)): h(f'a text of the characters {l}', q[:-2] + [2, *l], NOTHING)
    for b in ((2, 2), (1, 1), (3, 1), (0, 1), (-2, -1), (-1, -2)): h(f'the lists are not of the size {b}', q[:10] + [*b] + q[12:], NOTHING)
    for w in ([4, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, 31, 1, 0, 0], [0, 0, 31, 0, 1, 0], [0, 0, 31, 0, 0, 1], [1, 1970, 1, 1, 1, 0], [2, 1970, 1, 0, 0, 0], [3, 0, 9, 1, 1, 3]): h(f'windows {w}', w + q[6:], NOTHING); h(f'windows {w}, 401 scenes', ask([(0, S)] * 401, w=w), NOTHING)

# {1 By chance}
def by_chance(count, seed):
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    def grown(n):
        """A tree by chance: each split names the next node and one behind all of its first side."""
        if n == 1: return [pick((r.randint(-9, 30), r.randint(0, 3 * 10 ** 6)))]
        f = r.randint(0, 25) if r.random() < .5 else pick((2, 9, 12)); limit = r.randint(-G, 20 * G) if f > 7 else r.randint(-G, G); k = r.randint(1, n - 1); a, b = grown(k), grown(n - k)
        up = lambda t, d: [x if isinstance(x, int) else (x[0], x[1], x[2] + d, x[3] + d) for x in t]; return [(f, limit, 1, 1 + len(a)), *up(a, 1), *up(b, 1 + len(a))]
    for i in range(count):
        degree = pick((0, 0, 1)); step = pick((1, 5, 25, 125, 10 ** 6, 1 << 60)); some = lambda low, high: round(F(r.randint(low * 1000, high * 1000), 1000) * G) if step == 1 else pick((low, high)) * G + (r.randint(0, 80) - 40) * G // 8 // (step if step < 200 else 1) + (r.randint(-3, 3) if step > 10 ** 9 else 0)
        x, y = some(-179, 179), some(-59, 59); per = 1 if degree else 4; c, l = math.floor(per * (180 + F(x, G)) - F(1, 2)), math.floor(per * (90 - F(y, G)) - F(1, 2)); e = 4 if degree else 1; k, d, u, v = r.choices((0, 1, 2), (6, 1, 1), k=4)
        block = (max(0, c * e - k), max(0, l * e - d), 2 * e + k + u - r.choices((0, 1), (9, 1))[0], 2 * e + d + v - r.choices((0, 1), (9, 1))[0]); size = max(0, block[2]) * max(0, block[3]); gap = pick((0, .02, .3, .8)); days = pick((1, 2))
        number = lambda: M if r.random() < gap else pick((r.randint(-5, 40) * G // 2, r.randint(-G, 20 * G))); times = sorted(r.sample(range(0, days * 24, 3), r.randint(0, 3))); weather = [(t * HOUR, [[number() for _ in range(size)] for _ in range(17)]) for t in times]
        scenes = [(r.randrange(0, days * 24) * HOUR, [M if r.random() < .02 else r.randint(0, 9) for _ in range(8)]) for _ in range(r.randint(0, 5))]; trees = [grown(r.randint(1, 6)) for _ in range(r.randint(1, 3))]
        if i % 3 == 0: trees = [model.month.forest.text_of(t, r) if pick((0, 1)) else t for t in trees]
        q = ask(scenes, weather, trees, pick((one(0, days), one(1, 3), steps(0, 3, 1, 2, r.randint(0, 2)), [1, 1970, 1, 2, 0, 0])), (x, y), block, degree, r.randint(0, 1), *pick(((1, 1), (3, 7), (1, 10 ** 6), (10 ** 6, 1)))); h(i, q, *model.et(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, G + 1)); h(f'{i} with a change', q, *model.et(q))

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def by_hand(): asks.clear(); words(); place(); cells(); time(); refusals(); ends(); forms(); return list(asks)
def answers(folder, questions, work, program='image_places_month_et'):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / program), file, out], check=True, stdout=subprocess.DEVNULL, timeout=3600); return out.read_text().splitlines()
def main(folder, count=1500, seed=1):
    by_hand(); hand = len(asks); by_chance(count if folder != 'model' else 0, seed); wrong = 0; tally = {}; met = {}
    if len({(g, n) for g, n, _, _ in asks}) != len(asks): print('two examples have one name'); wrong += 1
    if folder == 'model': got = [text(model.et(q)) for _, _, q, _ in asks]
    else:
        with tempfile.TemporaryDirectory(prefix='places-') as t: got = answers(folder, [q for _, _, q, _ in asks], pathlib.Path(t))
    if len(got) != len(asks): print(len(got), 'answers to', len(asks)); wrong += 1
    # The answers of model.py stand for the questions by chance and for the long lines, so it has to give those by hand too.
    if folder != 'model' and (other := [name for _, name, q, want in asks[:hand] if model.et(q) != list(want)]): print('model.py gives another answer to', len(other), other[:5]); wrong += len(other)
    for (g, name, q, want), a in zip(asks, got):
        tally[g] = tally.get(g, 0) + 1
        if g == 'by chance': k = want[0] if len(want) < 2 else 'figures' if 0 in want[2::4] else 'no figure'; met[k] = met.get(k, 0) + 1
        if text(want) != a:
            wrong += 1
            if wrong < 25: print('WRONG', g, '|', name, '\n  ', text(q)[:200], '\n   wanted', text(want)[:80], 'got', a[:80])
    if folder != 'model' and count >= 1000 and not all(met.get(k, 0) >= 20 for k in ('figures', 'no figure', NOTHING, CELLS)): print('too few of a kind by chance:', met); wrong += 1
    print(', '.join(f'{n} {g}' for g, n in tally.items())); print(f'{len(asks)} questions, {hand} of them by hand, {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
