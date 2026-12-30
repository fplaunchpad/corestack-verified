"""The examples of the rule and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all, for the program image_places_day in FOLDER, and examples.py model asks model.py alone. Each stands as [h(name, question,
answer)]; M is missing. The answer is 0, the figure, the reason and the zone, or a refusal."""
import math, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
from trees import forest
M = None; G, E15, E18 = 10 ** 9, 10 ** 15, 10 ** 18; HOUR = 3_600_000; T0 = 20_000 * 24 * HOUR + 12 * HOUR; asks = []; group = ''
NOTHING, SIZE, SCENE, TIME, POSITION, BLOCK, WEATHER, CELLS, OUTLINE, ZONE, TREE, SCALE = 2, *range(11, 22)
def h(name, question, *answer): asks.append(('day', group, name, list(question), list(answer)))

# {1 Questions}
def point(x, y, under=1): return [0, x, y, under]
def grid(west, north, size, under, column, row): return [1, west, north, size, under, column, row]
def outline(o): return [len(o), *(v for part in o for v in (len(part), *(w for ring in part for w in (len(ring), *(x for c in ring for x in c)))))]
def tree(t):
    if isinstance(t, str): return [-1, len(t), *map(ord, t)]
    return [len(t), *(v for n in t for v in ((1, *n) if isinstance(n, tuple) else (0, n)))]
def square(west, south, east, north): return [[[(x * E15, y * E15) for x, y in ((west, south), (east, south), (east, north), (west, north))]]]
AREA = square(0, 0, 10, 10); EIGHT = (8, square(2, 2, 40, 40)); FAR = square(20, 20, 30, 30)
# The longitude and latitude 1/8 are the centre of the cell 720, 359 of `quarter`, and 77.5 and 12.5 that of the cell 257, 77 of `degree`, which stands on the cells from 1028, 308 on.
FINE, ONE = point(1, 1, 8), (720, 359, 1, 1); WHOLE, SIXTEEN = point(155, 25, 2), (1028, 308, 4, 4); INDIA = point(7_805, 1_340, 100)
def image(t, lists, size=1, other=0): return (t, [lists.get(k, [other] * size) for k in range(17)])
LEAF = [(8, [[1_000]])]
def ask(spot=FINE, block=ONE, weather=None, *, bands=(1,) * 8, time=T0, degree=0, code=0, leave=0, a=1, b=1, area=AREA, zones=(EIGHT,), forests=LEAF):
    weather = [image(time, {}, max(0, block[2]) * max(0, block[3]))] if weather is None else weather
    return [time, *bands, *spot, *block, degree, code, leave, a, b, len(weather), *(v for t, l in weather for v in (t, *(x for v in l for x in v))), *outline(area),
            len(zones), *(v for n, o in zones for v in (n, *outline(o))), len(forests), *(v for z, l in forests for v in (z, len(l), *(x for t in l for x in tree(t))))]
def shows(feature, limit):
    """Two trees that give 4 together when the feature is at most [limit] billionths and above [limit] - 1, and else 13 or 101."""
    return dict(forests=[(8, [[(feature, limit, 1, 2), 1, 10], [(feature, limit - 1, 1, 2), 100, 3]])], a=2)
def worth(name, value, spot, block, weather, k=0, **more):
    """Quantity [k] is [value] billionths of its unit. This is seen to the next whole number of billionths."""
    h(name, ask(spot, block, weather, **more, **shows(9 + k, math.ceil(value))), 0, 4, 0, 8)
def put(size, *there, other=M):
    l = [other] * size
    for at, v in there: l[at] = v
    return l
def blocks(*rows):
    """The numbers of whole-degree cells as those of their 16 cells, row by row."""
    return [v for row in rows for _ in range(4) for v in row for _ in range(4)]
FOURS = 1028, 304, 8, 8

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'; now = lambda l, n: [image(T0, {k: l for k in range(17)}, n)]
    corner = lambda *l: blocks((l[2] * G, l[3] * G), (l[0] * G, l[1] * G)); worth('8', F(335, 100) * G, INDIA, FOURS, now(corner(1, 2, 3, 4), 64), degree=1); worth('9', F(9, 10) * G, INDIA, (1031, 305, 2, 2), now([2 * G, 3 * G, 0, G], 4))
    coast = put(16, *((i, 10 * G) for i in (0, 1, 4, 5)), (2, 50 * G))
    worth('10', F(5750, 319) * G, WHOLE, SIXTEEN, now(coast, 16), degree=1, code=1); worth('10 alike', 18 * G, WHOLE, SIXTEEN, now(coast, 16), degree=1); worth('10, two images', 19 * G, WHOLE, SIXTEEN, [image(T0 - 1, {k: coast for k in range(17)}), image(T0, {k: [20 * G] * 16 for k in range(17)})], degree=1)
    left = blocks((M, M), (100 * G, M)); worth('11', 100 * G, INDIA, FOURS, now(left, 64), degree=1, leave=1); h('11 none', ask(INDIA, FOURS, now(left, 64), degree=1), 0, M, 5, 8)
    three = lambda o: (3, o); touch = lambda *z: ask(zones=z, forests=[(3, [[3_000]]), (8, [[8_000]])], b=1000)
    corner_ = three(square(10, 10, 12, 12)); hole = three([[*square(-20, -20, 30, 30)[0], *square(-5, -5, 15, 15)[0]]])
    h('12', touch(corner_, EIGHT), 0, 3, 0, 3); h('12 in the other order', touch(EIGHT, corner_), 0, 8, 0, 8); h('12 from 11, 10', touch(three(square(11, 10, 12, 12)), EIGHT), 0, 8, 0, 8); h('12 with a hole', touch(hole), 0, M, 1, M)
    h('12 with a hole to 10', touch(three([[*square(-20, -20, 30, 30)[0], *square(-5, -5, 10, 15)[0]]])), 0, 3, 0, 3); h('12 inside', touch(three(square(4, 4, 5, 5))), 0, 3, 0, 3); h('12 around', touch(three(square(-9, -9, 19, 19))), 0, 3, 0, 3)
    h('12 a line', touch(three([[[(-5 * E15, 5 * E15), (15 * E15, 5 * E15)]]])), 0, 3, 0, 3)
    n = corner(1, 2, 3, 4); day = lambda limit=3_350_000_000, spot=INDIA, at=T0 - 6 * HOUR, last=n, **more: ask(spot, FOURS, [image(at, {k: n if k < 16 else last for k in range(17)}, 64)], degree=1, code=1, leave=1, b=10 ** 4, **{'forests': [(8, [[(9, limit, 1, 2), 1_000_000, 2_000_000]])], **more})
    h('13', day(), 0, 100, 0, 8); h('13 a lower limit', day(3_349_999_999), 0, 200, 0, 8); h('13 a billionth of a degree', day(spot=point(78_050_000_001, 13_400_000_000, G)), 0, 200, 0, 8)
    h('14 zone 3 first', day(zones=[corner_, EIGHT]), 0, M, 2, 3); h('14 no zone', day(zones=[]), 0, M, 1, M); h('14 T is missing', day(bands=[1] * 7 + [M]), 0, M, 3, 8)
    h('14 12 hours after', day(at=T0 + 12 * HOUR), 0, M, 4, 8); h('14 the last quantity', day(last=[M] * 64), 0, M, 5, 8); h('14 12 hours before', day(at=T0 - 12 * HOUR), 0, 100, 0, 8)

def groups():
    """The 16 cells of a whole degree: the place of each in the list, and the weight of each group."""
    global group; group = 'degree'; now = lambda l, k=0: [image(T0, {k: l}, 16)]
    for i in range(16):
        for code in (0, 1): worth(f'the number {i} of 16 alone, code {code}', 7 * G + i, WHOLE, SIXTEEN, now(put(16, (i, 7 * G + i))), degree=1, code=code)
        # With 1 more for one of 16 all are there, so each has 1/16 with both.
        for code in (0, 1): worth(f'one of 16 is 16 more, the number {i}, code {code}', 3 * G + 1, WHOLE, SIXTEEN, now(put(16, (i, 3 * G + 16), other=3 * G)), degree=1, code=code)
    # A full group of 0 in the north-west, and n numbers of 319 or so in another group: w / (255 + w) of it.
    for n, w in ((1, 64), (2, 128), (3, 191), (4, 255)):
        for name, first in (('north-east', 2), ('south-west', 8), ('south-east', 10)):
            some = [(first + i, 510 * G) for i in (0, 5, 1, 4)[:n]]; l = put(16, *((i, 0) for i in (0, 1, 4, 5)), *some)
            worth(f'{n} numbers in the {name}, code', F(510 * w, 255 + w) * G, WHOLE, SIXTEEN, now(l), degree=1, code=1); worth(f'{n} numbers in the {name}, alike', F(510 * n, 4 + n) * G, WHOLE, SIXTEEN, now(l), degree=1)
        l = put(16, *((i, 510 * G) for i in (0, 5, 1, 4)[:n]), *((i, 0) for i in (10, 11, 14, 15))); worth(f'{n} numbers in the north-west, code', F(510 * w, 255 + w) * G, WHOLE, SIXTEEN, now(l), degree=1, code=1)
    # The mean of a group is over the numbers that are there: 3 and 5 are 4, and beside it 10 alone: (128 * 4 + 64 * 10) / 192 = 6.
    worth('the mean of two', 6 * G, WHOLE, SIXTEEN, now(put(16, (0, 3 * G), (5, 5 * G), (15, 10 * G))), degree=1, code=1); worth('of three', F(191 * 5 + 64 * 9, 255) * G, WHOLE, SIXTEEN, now(put(16, (2, 3 * G), (3, 5 * G), (7, 7 * G), (12, 9 * G))), degree=1, code=1)
    # The four groups with 1, 2, 3 and 4 numbers, all of a group alike: 1, 10, 100 and 1000.
    l = put(16, (0, G), (2, 10 * G), (7, 10 * G), (8, 100 * G), (9, 100 * G), (13, 100 * G), *((i, 1000 * G) for i in (10, 11, 14, 15)))
    worth('groups of 1, 2, 3 and 4', F(64 + 1_280 + 19_100 + 255_000, 638) * G, WHOLE, SIXTEEN, now(l), degree=1, code=1); worth('and alike', F(1 + 20 + 300 + 4_000, 10) * G, WHOLE, SIXTEEN, now(l), degree=1)
    worth('below 0', F(-5750, 319) * G, WHOLE, SIXTEEN, now(put(16, *((i, -10 * G) for i in (0, 1, 4, 5)), (2, -50 * G))), degree=1, code=1)
    # A cell that stands on one number counts as one that stands on 16: the lower left has 1 of 16, the others all. Its weight is 0.45 * 0.1.
    n = blocks((0, 0), (0, 0)); n = n[:32] + [M if i % 8 < 4 else v for i, v in enumerate(n[32:])]; n[32 + 8 * 2 + 1] = 1000 * G
    for code in (0, 1): worth(f'a cell with one number counts as a full one, code {code}', 45 * G, INDIA, FOURS, [image(T0, {0: n}, 64)], degree=1, code=code)

def line_between():
    """The four cells, their weights, their places in the list, and which of them are needed."""
    global group; group = 'between four'; now = lambda l, k=0: [image(T0, {k: l}, len(l))]; two = (1031, 305, 2, 2)      # INDIA in `quarter`: 0.7 to the right and 0.9 down
    for i, w in enumerate((F(3, 100), F(7, 100), F(27, 100), F(63, 100))):
        worth(f'the number {i} of four', w * 100 * G, INDIA, two, now(put(4, (i, 100 * G), other=0))); worth(f'the number {i} is missing', 5 * G, INDIA, two, now(put(4, (i, M), other=5 * G)), leave=1)
        h(f'the number {i} is missing, none', ask(INDIA, two, now(put(4, (i, M), other=5 * G))), 0, M, 5, 8); worth(f'only the number {i}', 9 * G, INDIA, two, now(put(4, (i, 9 * G))), leave=1)
        l = [G, 10 * G, 100 * G, 1000 * G]; l[i] = M; v = (3, 7, 27, 63); worth(f'three of four without {i}', F(sum(a * b * G for j, (a, b) in enumerate(zip(v, (1, 10, 100, 1000))) if j != i), 100 - v[i]), INDIA, two, now(l), leave=1)
    # A block of 5 by 3 with the four cells in its rows 1 and 2 and its columns 3 and 4: 100 times the row and the column, so 190 + 3.7.
    wide = [(100 * j + i) * G for j in range(3) for i in range(5)]; worth('a wide block', F(1937, 10) * G, INDIA, (1028, 304, 5, 3), now(wide)); high = [(100 * j + i) * G for j in range(5) for i in range(3)]; worth('a high block', F(2917, 10) * G, INDIA, (1030, 303, 3, 5), now(high))
    for i in (0, 7, 10, 12): worth(f'one more number, {i}, is of no cell that counts', 0, INDIA, (1028, 304, 5, 3), now(put(15, (i, G), other=0)))
    # At 78 and 13 the pixel is on the corner of four cells of a degree: C = 257.5 and L = 76.5.
    worth('in the middle', F(1 + 2 + 3 + 4, 4) * G, point(78, 13), FOURS, now(blocks((G, 2 * G), (3 * G, 4 * G))), degree=1)
    for k in range(17): worth(f'quantity {k}', 5 * G + k, FINE, ONE, [image(T0, {k: [5 * G + k]}, 1)], k)
    # On the row of centres 12.5 and between two columns, and on a column. The other two cells are not needed, and are not looked at.
    row, column = point(156, 25, 2), point(155, 26, 2)
    worth('a row of centres', F(3, 2) * G, row, (1028, 308, 8, 4), now(blocks((G, 2 * G))), degree=1); worth('a column of centres', F(3, 2) * G, column, (1028, 304, 4, 8), now(blocks((G,), (2 * G,))), degree=1)
    h('a row of centres, the lower cells are missing', ask(row, FOURS[:1] + (308, 8, 8), now(blocks((G, G), (M, M))), degree=1), 0, 1_000, 0, 8); h('a column of centres, the right cells are missing', ask(column, FOURS, now(blocks((G, M), (G, M))), degree=1), 0, 1_000, 0, 8)
    h('only cells with weight 0 have a number', ask(WHOLE, (1028, 308, 8, 8), now(blocks((M, G), (G, G))), degree=1, leave=1), 0, M, 5, 8)
    for name, spot, block, good in (('a centre', WHOLE, SIXTEEN, 1), ('a centre and one column less', WHOLE, (1028, 308, 3, 4), 0), ('and one row less', WHOLE, (1028, 308, 4, 3), 0), ('and one to the east', WHOLE, (1029, 308, 4, 4), 0), ('and one to the south', WHOLE, (1028, 309, 4, 4), 0),
        ('a row of centres', row, (1028, 308, 8, 4), 1), ('its right cell is cut', row, (1028, 308, 7, 4), 0), ('a column of centres', column, (1028, 304, 4, 8), 1), ('its lower cell is cut', column, (1028, 304, 4, 7), 0), ('four cells', INDIA, FOURS, 1), ('four cells, one column less', INDIA, (1028, 304, 7, 8), 0), ('four cells, one row less', INDIA, (1028, 304, 8, 7), 0)):
        h(f'the block of {name}', ask(spot, block, degree=1), *((0, 1_000, 0, 8) if good else (CELLS,))); h(f'the block of {name}, without an image', ask(spot, block, [], degree=1), *((0, M, 4, 8) if good else (CELLS,)))
    for name, spot, block, good in (('of four', INDIA, two, 1), ('of four, no right', INDIA, (1031, 305, 1, 2), 0), ('of four, no lower', INDIA, (1031, 305, 2, 1), 0), ('of four, no left', INDIA, (1032, 305, 2, 2), 0), ('of four, no upper', INDIA, (1031, 306, 2, 2), 0), ('of one', FINE, ONE, 1), ('beside one', FINE, (721, 359, 1, 1), 0), ('below one', FINE, (720, 360, 1, 1), 0)): h(f'the block {name} in quarter', ask(spot, block), *((0, 1_000, 0, 8) if good else (CELLS,)))

def days():
    """The images of the 24 hours, and the mean over those that have a number."""
    global group; group = 'day'; H = 12 * HOUR; one = lambda *l: [image(t, {0: [v]}) for t, v in l]
    worth('the mean of two', F(13, 2) * G, FINE, ONE, one((T0 - 5, 3 * G), (T0 + 5, 10 * G))); worth('the first moment', 3 * G, FINE, ONE, one((T0 - H - 1, 9 * G), (T0 - H, 3 * G), (T0 + H, 9 * G))); worth('the last moment', 4 * G, FINE, ONE, one((T0 - H - 1, 9 * G), (T0 + H - 1, 4 * G), (T0 + H, 9 * G)))
    h('no image in the day', ask(weather=one((T0 - H - 1, 9), (T0 + H, 9))), 0, M, 4, 8); h('an image in the day without a number', ask(weather=one((T0, M))), 0, M, 5, 8); h('a number only outside the day', ask(weather=one((T0 - H - 1, 9), (T0, M))), 0, M, 5, 8)
    worth('one of two has a number', 3 * G, FINE, ONE, one((T0 - 5, M), (T0 + 5, 3 * G))); worth('the other one', 3 * G, FINE, ONE, one((T0 - 5, 3 * G), (T0 + 5, M)))
    n = 100; worth('100 images, the last decides', 7 * G, FINE, ONE, one(*((T0 + i, 700 * G if i == n - 1 else 0) for i in range(n)))); worth('100 images, one has a number', 7 * G, FINE, ONE, one(*((T0 + i, 7 * G if i == 60 else M) for i in range(n)))); worth('100 images, all count', F(99 * 100, 2) * G / 100, FINE, ONE, one(*((T0 + i, i * G) for i in range(n))))
    worth('100 images, the 65th has none', F(99 * 100 // 2 - 64, 99) * G, FINE, ONE, one(*((T0 + i, M if i == 64 else i * G) for i in range(n)))); worth('90 images of another day and the last', 7 * G, FINE, ONE, one(*((T0 - H - 200 + i, 0) for i in range(99)), (T0, 7 * G)))
    # Each cell has its own images: 0.7 to the right. The left cells have 0 and 10, the right one only 40, so 1.5 + 28.
    row = point(3, 1, 16)      # 3/16 and 1/16: C = 720.25 and L = 359.25
    worth('each cell has its own images', F(3, 4) * F(3, 4) * 5 * G + F(1, 4) * F(3, 4) * 40 * G, row, (720, 359, 2, 2), [image(T0, {0: [0, M, 0, 0]}, 4), image(T0 + 1, {0: [10 * G, 40 * G, 0, 0]}, 4)])
    # The number of a cell comes first, and then the mean over the images: 1 number of 16 in one image counts as 16 in the other.
    worth('each image of a cell counts alike', F(0 + 16, 2) * G, WHOLE, SIXTEEN, [image(T0, {0: put(16, (3, 16 * G))}, 16), image(T0 + 1, {0: [0] * 16}, 16)], degree=1)
    worth('three images of a cell', F(2 + 4 + 9, 3) * G, WHOLE, SIXTEEN, [image(T0 + i, {0: put(16, (i, v * G), (15 - i, v * G))}, 16) for i, v in enumerate((2, 4, 9))], degree=1, code=1)
    for t in (-10 ** 14, 10 ** 14): h(f'the time {t}', ask(time=t), 0, 1_000, 0, 8)
    h('the same time twice', ask(weather=one((T0, 1), (T0, 1))), TIME); h('a time before the last one', ask(weather=one((T0, 1), (T0 - 1, 1))), TIME); h('the last two of 100 change places', ask(weather=one(*((T0 + i, 1) for i in (*range(98), 99, 98)))), TIME)
    for t in (-10 ** 14 - 1, 10 ** 14 + 1): h(f'the time {t} of the pixel', ask(time=t, weather=[]), TIME); h(f'the time {t} of an image', ask(weather=one((t, 1))), TIME)
    h('the last of three images is later than 10^14', ask(weather=one((1, 1), (2, 1), (10 ** 14 + 1, 1))), TIME); h('an image at each end', ask(weather=one((-10 ** 14, 1), (10 ** 14, 1))), 0, M, 4, 8)

def positions():
    """Points and grids, and the ends of the grid of weather."""
    global group; group = 'places'; ok = 0, 1_000, 0, 8; now = lambda l: [image(T0, {0: l}, len(l))]
    # 0.7 to the right and 0.9 down, as INDIA: the corner is half a pixel to the north-west.
    worth('a pixel of a grid', F(9, 10) * G, grid(78_000, 13_510, 20, 1000, 2, 5), (1031, 305, 2, 2), now([2 * G, 3 * G, 0, G]))     # 78 + 2.5 of 0.02 and 13.51 - 5.5 of 0.02
    h('a pixel of a grid and one column less, without an image', ask(grid(78_000, 13_510, 20, 1000, 2, 5), (1031, 305, 1, 2), []), CELLS)
    worth('a grid with an odd size', F(9, 10) * G, grid(77_545, 13_905, 10, 1000, 50, 50), (1031, 305, 2, 2), now([2 * G, 3 * G, 0, G])); worth('a column and a row of 10^7', F(9, 10) * G, grid(2 * 7_805 - 2 * 10 ** 7 - 1, 2 * 1_340 + 2 * 10 ** 7 + 1, 2, 200, 10 ** 7, 10 ** 7), (1031, 305, 2, 2), now([2 * G, 3 * G, 0, G]))
    # South and west: -78.05 and -13.4 give C = 407.3 and L = 413.1.
    worth('south and west', (F(3, 10) + 2 * F(1, 10)) * G, point(-7_805, -1_340, 100), (407, 413, 2, 2), now([0, G, 2 * G, 3 * G])); worth('south and west in degree', (F(45, 100) + 2 * F(9, 10)) * G, point(-7_805, -1_340, 100), (404, 408, 8, 8), now(blocks((0, G), (2 * G, 3 * G))), degree=1)
    # The first and the last centre: -179.875 and 179.875, and in degree -179.5 and 179.5. Beside them a cell is outside the grid.
    for name, x, k in (('first', -1439, 0), ('last', 1439, 1439)): h(f'the {name} column', ask(point(x, 1, 8), (k, 359, 1, 1)), *ok); h(f'beside the {name} column', ask(point(10 * x + (1 if x > 0 else -1), 10, 80), (k, 359, 1, 1)), CELLS)
    for name, x, k in (('first', -359, 0), ('last', 359, 1436)): h(f'the {name} column in degree', ask(point(x, 25, 2), (k, 308, 4, 4), degree=1), *ok); h(f'beside the {name} column in degree', ask(point(10 * x + (1 if x > 0 else -1), 250, 20), (k, 308, 4, 4), degree=1), CELLS)
    # At -60 the last row of the weather is 599, with its centre at -59.875.
    h('the last row', ask(point(1, -479, 8), (720, 599, 1, 1)), *ok); h('beside the last row', ask(point(10, -4791, 80), (720, 599, 1, 1)), CELLS); h('60 north', ask(point(1, 480, 8), (720, 119, 1, 2)), *ok); h('60 north, one row', ask(point(1, 480, 8), (720, 119, 1, 1)), CELLS); h('60 south', ask(point(1, -480, 8), (720, 599, 1, 1)), CELLS)
    h('the last row in degree', ask(point(155, -119, 2), (1028, 596, 4, 4), degree=1), *ok); h('60 south in degree', ask(point(155, -120, 2), (1028, 596, 4, 4), degree=1), CELLS)
    for x in (180, -180): h(f'the meridian {x}', ask(point(8 * x, 1, 8), (0 if x < 0 else 1439, 359, 1, 1)), CELLS)
    for x, y in ((181, 0), (-181, 0), (0, 61), (0, -61)): h(f'outside at {x}, {y}', ask(point(x, y)), POSITION); h(f'a little outside at {x}, {y}', ask(point(*(10 ** 15 * (abs(v) - 1) * (v > 0 or -1) + (v > 0 or -1) if v else 0 for v in (x, y)), 10 ** 15)), POSITION)
    h('under 10^18', ask(point(E18 // 8, E18 // 8, E18)), *ok); h('size and under 10^18', ask(grid(E18 // 8 - E18 // 2, E18 // 8 + E18 // 2, E18, E18, 0, 0)), *ok)
    h('size and under 1', ask(grid(0, 1, 1, 1, 0, 0), (721, 357, 2, 2)), *ok)       # 1/2 and 1/2, so C = 721.5 and L = 357.5
    for u in (0, -1, E18 + 1): h(f'under {u}', ask(point(0, 0, u)), POSITION); h(f'under {u} of a grid', ask(grid(0, 0, 1, u, 0, 0)), POSITION); h(f'size {u}', ask(grid(0, 0, u, 1 if abs(u) < 2 else E18, 0, 0)), POSITION)
    for c in (-1, 10 ** 7 + 1): h(f'column {c}', ask(grid(-2 * c - 1, 1, 2, 16, c, 0)), POSITION); h(f'row {c}', ask(grid(-1, 2 * c + 1, 2, 16, 0, c)), POSITION)

def spans():
    """Which zone is taken."""
    global group; group = 'zones'; B = 5 * E15; forests = [(z, [[z]]) for z in range(1, 21)]; at = lambda *z, **m: ask(zones=z, forests=forests, **m)
    apart = lambda n: [(z, square(20 + z % 9, 20, 40, 30)) for z in range(1, n)]; ring = lambda *l: [[[(int(x * E15), int(y * E15)) for x, y in l]]]
    h('100 zones, the last touches', ask(zones=[*apart(100), (100, square(3, 3, 4, 4))], forests=[(100, [[7]])]), 0, 7, 0, 100); h('100 zones, none touches', ask(zones=[*apart(100), (100, FAR)]), 0, M, 1, M); h('100 zones, two touch', ask(zones=[*apart(60), (88, square(3, 3, 4, 4)), (70, square(3, 3, 4, 4)), *((z, FAR) for z in range(60, 70))], forests=[(88, [[8]]), (70, [[9]])]), 0, 8, 0, 88)
    # Outlines with 1,000 corners, 250 on each side of a square: a corner in common, all inside, all around, and beside.
    fine = lambda o: [[[(a + (c - a) * i // 250, b + (d - b) * i // 250) for (a, b), (c, d) in zip(r, r[1:] + r[:1]) for i in range(250)] for r in part] for part in o]; many_ = fine(AREA)
    for name, o, z in (('a corner in common', square(10, 10, 12, 12), 4), ('inside', square(4, 4, 5, 5), 4), ('around', square(-1, -1, 11, 11), 4), ('beside', square(11, 0, 12, 10), M)):
        more = (0, z, 0, z) if z else (0, M, 1, M); h(f'an area of 1,000 corners and a zone {name}', at((4, o), area=many_), *more); h(f'a zone of 1,000 corners and an area {name}', at((4, many_), area=o), *more); h(f'both have 1,000 corners, {name}', at((4, fine(o)), area=many_), *more)
    # Longitudes above 100 degrees: the area ends at 120 and the zone begins at 130, or at 120.
    h('beside, above 100 degrees', at((4, square(130, 0, 140, 10)), area=square(110, 0, 120, 10)), 0, M, 1, M); h('a side in common above 100 degrees', at((4, square(120, 0, 140, 10)), area=square(110, 0, 120, 10)), 0, 4, 0, 4)
    h('the first and not the lowest number', at((9, AREA), (2, AREA)), 0, 9, 0, 9); h('the first and not the larger shared area', at((2, square(10, 0, 12, 10)), (9, AREA)), 0, 2, 0, 2)
    h('the first that touches has no forest', ask(zones=[(9, AREA), EIGHT]), 0, M, 2, 9); h('no zone and no forest', ask(zones=[], forests=[]), 0, M, 1, M); h('no forest', ask(forests=[]), 0, M, 2, 8)
    for name, o in (('a side in common', square(10, 0, 12, 10)), ('a part of a side', square(10, 4, 12, 6)), ('a corner on a side', ring((10, 5), (12, 4), (12, 6))), ('a corner of the area on its side', ring((8, 12), (12, 8), (12, 12))), ('one point inside', ring((5, 5))), ('one point on the side', ring((10, 5))), ('one point on the corner', ring((0, 0))),
        ('sides cross and no corner is inside', ring((-1, 4), (11, 4), (11, 5), (-1, 5))), ('one corner inside', ring((9, 9), (20, 11), (20, 20))), ('all around', square(-1, -1, 11, 11)), ('the same', AREA), ('the other way round', [[AREA[0][0][::-1]]]), ('beside, west', square(-2, 0, 0, 10)), ('below', square(0, -2, 10, 0)),
        ('the last side of a ring', ring((12, 5), (20, 0), (20, 10), (12, 20), (5, 5)))): h(f'touches: {name}', at((4, o)), 0, 4, 0, 4); h(f'touches: {name}, exchanged', at((4, AREA), area=o), 0, 4, 0, 4)
    for name, o in (('10^-15 to the east', [[[(10 * E15 + 1, 0), (12 * E15, 0), (12 * E15, 10 * E15), (10 * E15 + 1, 10 * E15)]]]), ('to the north', [[[(0, 10 * E15 + 1), (10 * E15, 10 * E15 + 1), (5 * E15, 20 * E15)]]]), ('only in the rectangle around it', ring((9, 12), (12, 9), (12, 12))), ('without a corner', [[[]]]), ('without a ring', [[]]), ('without a part', []), ('one point outside', ring((10, 11))),
        ('beside, west', square(-3, 0, -1, 10)), ('below', square(0, -3, 10, -1)), ('a hole around it', [[*square(-9, -9, 19, 19)[0], *square(-1, -1, 11, 11)[0]]])): h(f'does not touch: {name}', at((4, o)), 0, M, 1, M); h(f'does not touch: {name}, exchanged', at((4, AREA), area=o), 0, M, 1, M)
    # One point beside a single side: on it, at its ends, on its line but behind its ends, and 10^-15 of a degree off the line.
    for a, b, on, off in (((2, 3), (8, 6), ((4, 4), (6, 5)), ((0, 2), (10, 7), (4, 5), (6, 4))), ((2, 6), (8, 3), ((4, 5), (6, 4)), ((0, 7), (10, 2), (4, 4), (6, 5))), ((2, 3), (8, 3), ((5, 3),), ((1, 3), (9, 3), (5, 4))), ((2, 3), (2, 8), ((2, 5),), ((2, 2), (2, 9), (3, 5))), ((-2, -3), (-8, -6), ((-4, -4),), ((0, -2), (-10, -7), (-4, -5)))):
        for c, d in ((a, b), (b, a)):
            for x in (*on, a, b): h(f'the point {x} on the side from {c} to {d}', at((4, ring(x)), area=ring(c, d)), 0, 4, 0, 4); h(f'the side from {c} to {d} over the point {x}', at((4, ring(c, d)), area=ring(x)), 0, 4, 0, 4)
            for x in off: h(f'the point {x} not on the side from {c} to {d}', at((4, ring(x)), area=ring(c, d)), 0, M, 1, M)
            x, y = on[0]; h(f'a little beside the side from {c} to {d}', at((4, [[[(x * E15 + (c[1] != d[1]), y * E15 + (c[1] == d[1]))]]]), area=ring(c, d)), 0, M, 1, M)
    for name, c, d, yes in (('cross', (3, 7), (7, 2), 1), ('end on it', (4, 4), (3, 9), 1), ('end before it', (4, 5), (3, 9), 0), ('would cross behind its end', (9, 5), (9, 9), 0), ('are on one line, apart', (10, 7), (12, 8), 0), ('are on one line and meet', (6, 5), (12, 8), 1), ('are parallel', (2, 4), (8, 7), 0)):
        for x in ((c, d), (d, c)): h(f'two sides {name}', at((4, ring(*x)), area=ring((2, 3), (8, 6))), 0, *((4, 0, 4) if yes else (M, 1, M)))
    # The smallest triangles: the point is in the rectangle of the side and not on it, with twice an area of 1.
    for x in ((1, 1), (1, 0)): h(f'10^-15 beside a side of 10^-15, {x}', at((4, [[[x]]]), area=[[[(0, 0), (2, 1)]]]), 0, M, 1, M)
    # Many parts, rings and corners, of which the last alone touches.
    far = [[[(20 * E15 + i, 20 * E15), (21 * E15, 21 * E15)]] for i in range(200)]; near = square(4, 4, 5, 5)[0]
    h('200 parts and one that touches', at((4, [*far, near])), 0, 4, 0, 4); h('and in the area', at((4, [near]), area=[*far, near]), 0, 4, 0, 4); h('200 rings and one that touches', at((4, [[*(r for p in far for r in p), *near]])), 0, 4, 0, 4); h('200 parts that do not', at((4, far)), 0, M, 1, M); h('one in front of 200', at((4, [near, *far])), 0, 4, 0, 4)
    zigzag = [(20 + i % 2, 20 + F(i, 20)) for i in range(200)]; h('200 corners and one that touches', at((4, ring(*zigzag, (5, 5)))), 0, 4, 0, 4); h('200 corners', at((4, ring(*zigzag))), 0, M, 1, M)
    h('a hole in a hole', at((4, [[*square(-20, -20, 30, 30)[0], *square(-9, -9, 19, 19)[0], *square(-1, -1, 11, 11)[0]]])), 0, 4, 0, 4); h('two parts, one over the hole of the other', at((4, [[*square(-20, -20, 30, 30)[0], *square(-1, -1, 11, 11)[0]], square(-2, -2, 12, 12)[0]])), 0, 4, 0, 4)

def trees():
    """The forest of the zone, the way through each tree, and the mean."""
    global group; group = 'trees'; f = lambda *t, **m: ask(forests=[(8, list(t))], **m); text = forest.text_of; both = [(9, 0, 1, 2), 5, 50]
    h('the mean of three', f([1], [1], [10]), 0, 4, 0, 8); h('a half goes up', f([1], [2]), 0, 2, 0, 8); h('a half below 0', f([-1], [-2]), 0, -1, 0, 8); h('a and b', f([7], a=5, b=2), 0, 18, 0, 8); h('the scale of a mean', f([1], [2], [2], a=30, b=1), 0, 50, 0, 8)
    h('1,000 trees, the last decides', f(*[[0]] * 999, [5_000]), 0, 5, 0, 8); h('1,000 trees, all count', f(*([i] for i in range(1000)), a=2), 0, 999, 0, 8); h('20 forests, the last is that of the zone', ask(forests=[*((z, [[z]]) for z in range(20, 39)), (8, [[7]])]), 0, 7, 0, 8); h('20 forests, the first', ask(forests=[(8, [[7]]), *((z, [[z]]) for z in range(20, 39))]), 0, 7, 0, 8)
    h('at the limit the first way', f(both), 0, 5, 0, 8); h('above it the second', f([(9, -1, 1, 2), 5, 50]), 0, 50, 0, 8); h('the first way is the later node', f([(9, 0, 2, 1), 5, 50]), 0, 50, 0, 8)
    n = 200; deep = [k for i in range(n) for k in ((9, -1, 2 * i + 1, 2 * i + 2), 5)] + [70]; h('200 steps deep', f(deep), 0, 70, 0, 8); h('200 steps deep, out at the third', f([(9, 0, *k[2:]) if i == 4 and isinstance(k, tuple) else 6 if i == 5 else k for i, k in enumerate(deep)]), 0, 6, 0, 8)
    h('a text', f(text(both)), 0, 5, 0, 8); h('a text and a list', f(text(both), [7]), 0, 6, 0, 8); h('a text of another form', f(text(both) + ' '), TREE); h('two texts, the second of another form', f(text(both), text(both)[1:]), TREE); h('an empty text', f(''), TREE)
    # The features, for numbers of which 5 : 4 is 1/2 and so on. The root of (2 B5 + 1)^2 - 8 (B5 - B4) and feature 7 are not whole numbers of billionths.
    bands = (1000, 1000, 2000, 1000, 3000, 2000, 1000, 40_000); root = math.isqrt((6001 ** 2 - 16_000) * 10 ** 40); values = [F(6001, 2) * G - F(root * G, 2 * 10 ** 20), F(1, 5) * G, F(1, 2) * G, -F(1, 5) * G, F(3000 * G, F(8001, 2)), -F(1, 5) * G, F(1, 2) * G, F(1532_982 * G, 1016), F(2857_208 * G, 10_000)]
    for i, v in enumerate(values): h(f'feature {i}', ask(bands=bands, **shows(i, math.ceil(v))), 0, 4, 0, 8)
    for i in range(8): h(f'band {i + 1 if i < 7 else "T"} is missing', ask(bands=[M if j == i else 1 for j in range(8)]), 0, M, 3, 8)
    h('all are missing', ask(bands=[M] * 8, weather=[]), 0, M, 3, 8); h('a feature is missing that no tree asks for', ask(weather=[image(T0, {16: [M]})]), 0, M, 5, 8); h('u + v is 0', ask(bands=(0,) * 8, forests=[(8, [[(1, 0, 1, 2), 5, 50], [(1, -1, 1, 2), 50, 5]])]), 0, 5, 0, 8)

def reasons():
    """The reasons in their order: each beside all the later ones."""
    global group; group = 'reasons'; dim = [1] * 7 + [M]
    h('1 before 2', ask(zones=[], forests=[]), 0, M, 1, M); h('1 before 3 to 5', ask(zones=[(8, FAR)], bands=dim, weather=[]), 0, M, 1, M); h('2 before 3 and 4', ask(forests=[], bands=dim, weather=[]), 0, M, 2, 8); h('3 before 4', ask(bands=dim, weather=[]), 0, M, 3, 8); h('3 before 5', ask(bands=dim, weather=[image(T0, {}, 1, M)]), 0, M, 3, 8)
    for leave in (0, 1): h(f'4, leave {leave}', ask(weather=[], leave=leave), 0, M, 4, 8); h(f'5, leave {leave}', ask(weather=[image(T0, {}, 1, M)], leave=leave), 0, M, 5, 8)
    for k in range(17):
        h(f'5 for quantity {k}', ask(weather=[image(T0, {k: [M]})], leave=1), 0, M, 5, 8)

def ends():
    """Both ends of each range, and one more."""
    global group; group = 'ends'; ok = 0, 1_000, 0, 8; big = lambda w, g: [image(T0, {}, w * g)]
    h('400 columns', ask(block=(600, 359, 400, 1)), *ok); h('401 columns', ask(block=(600, 359, 401, 1)), BLOCK); h('400 rows', ask(block=(720, 100, 1, 400)), *ok); h('401 rows', ask(block=(720, 100, 1, 401)), BLOCK)
    for b in ((720, 359, 0, 1), (720, 359, 1, 0), (720, 359, -1, 1), (720, 359, 1, -1), (720, 359, -1, -1)): h(f'a block {b[2:]} has no numbers', ask(block=b), BLOCK); h(f'a block {b[2:]} with numbers', ask(block=b, weather=[image(T0, {}, 1)]), NOTHING)
    for b in ((-1, 359, 1, 1), (1440, 359, 1, 1), (1439, 359, 2, 1), (720, -1, 1, 1), (720, 600, 1, 1), (720, 599, 1, 2)): h(f'a block outside at {b}', ask(block=b), BLOCK)
    for b in ((0, 0, 1, 1), (1439, 599, 1, 1), (1438, 598, 2, 2)): h(f'a block in the corner at {b}', ask(block=b), CELLS)
    for v in (0, 65_535): h(f'the band {v}', ask(bands=(v,) * 8), *ok)
    for i in range(8):
        for v in (-1, 65_536): h(f'the band {i} is {v}', ask(bands=[v if j == i else 1 for j in range(8)]), SCENE)
    worth('the number 10^18', E18, FINE, ONE, [image(T0, {0: [E18]})])
    for v, a in ((-E18, 5), (1 - E18, 50)): h(f'the number {v}', ask(weather=[image(T0, {0: [v]})], forests=[(8, [[(9, -E18, 1, 2), 5, 50]])]), 0, a, 0, 8)
    for v in (E18, -E18): h(f'one more than {v}', ask(weather=[image(T0, {16: [v + (v > 0 or -1)]})]), WEATHER)
    h('a number outside its range in a cell that does not count', ask(block=(720, 359, 2, 1), weather=[image(T0, {3: [0, E18 + 1]}, 2)]), WEATHER); h('in an image of another day', ask(weather=[image(T0, {}), image(T0 + 10 ** 9, {5: [-E18 - 1]})]), WEATHER)
    h('100 images', ask(weather=[image(T0 + i, {}) for i in range(100)]), *ok); h('101 images', ask(weather=[image(T0 + i, {}) for i in range(101)]), SIZE); h('101 zones', ask(zones=[(z, FAR) for z in range(1, 102)]), SIZE); h('20 forests', ask(forests=LEAF + [(z, [[1]]) for z in range(20, 39)]), *ok); h('21 forests', ask(forests=LEAF + [(z, [[1]]) for z in range(20, 40)]), SIZE)
    edge = lambda x, y: [[[(x, y), (x, 0), (0, 0)]]]; X, Y = 180 * E15, 60 * E15
    for x in (X, -X):
        for y in (Y, -Y):
            h(f'a corner at {x}, {y}', ask(zones=[(4, edge(x, y)), EIGHT], forests=[(4, [[3]])]), 0, 3, 0, 4)
            for name, o in (('east', edge(x + (x > 0 or -1), y)), ('north', edge(x, y + (y > 0 or -1)))): h(f'a zone 10^-15 of a degree outside to the {name}, {x}, {y}', ask(zones=[EIGHT, (4, o)]), OUTLINE); h(f'the area, {name}, {x}, {y}', ask(area=o), OUTLINE)
    many = [[[(E15, E15)] * 50, [(E15, E15)] * 50]] * 5; bad = [*many, [[(E15, E15)] * 40, [*[(E15, E15)] * 60, (X + 1, 0)]]]; h('one corner of many', ask(area=bad), OUTLINE); h('one corner of many in the last zone', ask(zones=[EIGHT, *((z, AREA) for z in range(20, 60)), (4, bad)]), OUTLINE); h('a corner of 10^30', ask(area=[[[(10 ** 30, 0)]]]), OUTLINE)
    for z in (0, -1, 101): h(f'the zone {z}', ask(zones=[EIGHT, (z, FAR)]), ZONE); h(f'the zone {z} of a forest', ask(forests=LEAF + [(z, [[1]])]), ZONE)
    for z in (1, 100): h(f'the zone {z}', ask(zones=[(z, AREA)], forests=[(z, [[3]])]), 0, 3, 0, z)
    h('a zone twice', ask(zones=[EIGHT, EIGHT]), ZONE); h('a zone twice, the first and the last of 60', ask(zones=[EIGHT, *((z, FAR) for z in range(20, 79)), EIGHT]), ZONE); h('a forest twice', ask(forests=LEAF * 2), ZONE); h('two forests of a zone that is not taken', ask(forests=LEAF + [(9, [[1]])] * 2), ZONE)
    for name, t in (('no nodes', []), ('a leaf above', [G + 1]), ('a leaf below', [-G - 1]), ('a node named twice', [(0, 0, 1, 1), 1]), ('a node that nobody names', [1, 2]), ('a way back', [(0, 0, 1, 2), (0, 0, 1, 2), 3]), ('feature 26', [(26, 0, 1, 2), 1, 2]), ('feature -1', [(-1, 0, 1, 2), 1, 2]), ('a limit above', [(9, E18 + 1, 1, 2), 1, 2]), ('a limit below', [(9, -E18 - 1, 1, 2), 1, 2]), ('a node behind the last', [(9, 0, 1, 3), 1, 2])):
        h(f'a tree with {name}', ask(forests=[(8, [t])]), TREE); h(f'the last of many trees with {name}, in the forest of another zone', ask(forests=[*LEAF, (9, [[1]] * 40 + [t])]), TREE)
    for v in (G, -G): h(f'a leaf of {v}', ask(forests=[(8, [[v]])]), 0, v, 0, 8)
    h('a forest without a tree', ask(forests=[(8, [])]), TREE); h('1,001 trees', ask(forests=[(8, [[1]] * 1001)]), TREE)
    for v in (0, -1, G + 1): h(f'a {v}', ask(a=v), SCALE); h(f'b {v}', ask(b=v), SCALE)
    h('a and b at the end', ask(a=G, b=G), *ok); h('a at the end', ask(a=G), 0, 1_000 * G, 0, 8); h('b at the end', ask(b=G), 0, 0, 0, 8)
    # The words of a line, which are its place in the format: time, eight numbers, place, block, three flags, scale, images.
    g = ask(); at = {'the way of the place': 9, 'cells': 17, 'parts': 18, 'short': 19}
    for name, i in at.items():
        for v in (2, -1, M): h(f'{name} is {v}', [*g[:i], v, *g[i + 1:]], NOTHING)
    for i in (0, *range(10, 24), 41, 42, 43, 44, 45, len(g) - 1, len(g) - 2, len(g) - 3, len(g) - 4, len(g) - 5): h(f'the word {i} is missing', [*g[:i], M, *g[i + 1:]], NOTHING)
    h('one word less', g[:-1], NOTHING); h('one more', [*g, 1], NOTHING); h('no words', [], NOTHING); z = ask(weather=[]); h('-1 images and nothing for them', [*z[:22], -1, *z[23:]], NOTHING); h('a word that is no number', [*g[:1], '?', *g[2:]], NOTHING); h('-1 images', [*g[:22], -1, *g[23:]], NOTHING); h('one image more is said', [*g[:22], 2, *g[23:]], NOTHING); h('a number for a larger block', ask(weather=[image(T0, {}, 2)]), NOTHING)
    s = ask(forests=[(8, [forest.text_of([5])])]); i = len(s) - s[::-1].index(-1) - 1; h('a text with a sign of 255', [*s[:i + 4], 255, *s[i + 5:]], TREE)
    h('a text with a sign of 0', [*s[:i + 4], 0, *s[i + 5:]], TREE)
    for v in (256, -1, M): h(f'a text with a sign of {v}', [*s[:i + 4], v, *s[i + 5:]], NOTHING)
    h('a tree with -2 nodes', [*g[:-3], -2, *g[-2:]], NOTHING); h('a node of kind 2', [*g[:-2], 2, 1], NOTHING); h('a node that is missing', [*g[:-2], 0, M], NOTHING)

def everywhere():
    """Each refusal in a question that has a reason, and no figure, already, and at the last place of a long list."""
    global group; group = 'everywhere'
    X = 181 * E15; bad = [[[(X, 0)]]]; empty = dict(zones=()); far = 10 ** 9; none = dict(weather=[])
    for name, more in (('without a zone', empty), ('without a forest', dict(forests=()))):
        h(f'Weather, {name}', ask(weather=[image(T0, {0: [E18 + 1]})], **more), WEATHER); h(f'Outline, {name}', ask(area=bad, **more), OUTLINE); h(f'Scale, {name}', ask(a=0, **more), SCALE)
        h(f'Time, {name}', ask(weather=[image(T0, {}), image(T0, {})], **more), TIME); h(f'Cells, {name}', ask(block=(0, 0, 1, 1), **more), CELLS)
    h('Tree, without a zone', ask(zones=(), forests=[(8, [[]])]), TREE); h('101 zones without a forest', ask(zones=[(z, FAR) for z in range(1, 102)], forests=()), SIZE)
    h('Block, without an image', ask(block=(-1, 359, 1, 1), **none), BLOCK); h('Cells, without an image', ask(block=(0, 0, 1, 1), **none), CELLS); h('Position, without an image', ask(point(181, 0), **none), POSITION)
    h('Cells, with a number of the pixel missing', ask(block=(0, 0, 1, 1), bands=(M,) * 8), CELLS); h('Weather, with a number of the pixel missing', ask(weather=[image(T0, {0: [E18 + 1]})], bands=(M,) * 8), WEATHER)
    for i in (1, 7): h(f'Scene, the number {i} behind a missing one', ask(bands=[M, *(65_536 if j == i else 1 for j in range(1, 8))]), SCENE)
    h('two images at one time on another day', ask(weather=[image(T0 + far, {}), image(T0 + far, {})]), TIME)
    h('Weather, the last number of 400 cells', ask(block=(600, 359, 400, 1), weather=[image(T0, {16: [0] * 399 + [E18 + 1]}, 400)]), WEATHER); h('Weather, the last of 100 images', ask(weather=[image(T0 + i, {16: [E18 + (i == 99)]}) for i in range(100)]), WEATHER)
    h('Tree, the last of 20 forests', ask(forests=LEAF + [(z, [[1] if z < 38 else []]) for z in range(20, 39)]), TREE)
    h('Outline, the last of 1,001 corners', ask(area=[[[(E15, E15)] * 1000 + [(X, 0)]]]), OUTLINE); h('Outline, the last of 5,001 corners of a zone', ask(zones=[(4, [[[(E15, E15)] * 5000 + [(X, 0)]]])]), OUTLINE)
    h('Outline, the last of 30 parts', ask(area=AREA * 29 + bad), OUTLINE); h('Outline, the last of 30 rings', ask(area=[AREA[0] * 29 + bad[0]]), OUTLINE)
    h('two zones with one number and no outline', ask(zones=[EIGHT, (5, []), (5, [])]), ZONE)
    # A place that is 4 * 10^-18 of a cell to the east of the centre of the cell 720: the cell 721 counts, and is not in the block.
    h('a cell with a weight of 4 * 10^-18', ask(point(E18 // 8 + 1, E18 // 8, E18)), CELLS); h('the same with the cell', ask(point(E18 // 8 + 1, E18 // 8, E18), (720, 359, 2, 1)), 0, 1_000, 0, 8)

def outlines():
    """The zone 4 has one ring or one part that touches the area, which has the corners 0, 0 and 10, 10, and others that do not."""
    global group; group = 'outlines'
    near, far = square(4, 4, 5, 5)[0][0], FAR[0][0]; at = lambda name, o, *more: h(name, ask(zones=[(4, o), EIGHT], forests=[(4, [[4]]), *LEAF], **more[0] if more else {}), 0, 4, 0, 4)
    at('a part without a ring before', [[], [near]]); at('an empty ring before', [[[], near]]); at('a part with an empty ring before', [[[]], [near]]); at('30 far parts before', [[far]] * 30 + [[near]]); at('30 far rings before', [[far] * 30 + [near]])
    line = [(4 * E15, 4 * E15), (5 * E15, 5 * E15)]; at('a second ring of two corners', [[far, line]]); at('a second ring of one corner', [[far, line[:1]]]); at('a ring of one corner behind an empty one', [[[], line[:1]]])
    for n in (999, 1_000, 1_001, 1_999, 3_999, 4_001, 5_001): at(f'the last of {n} corners', [[[(20 * E15 + i, 20 * E15) for i in range(n - 1)] + [(5 * E15, 5 * E15)]]])
    # The area is a part of a hole that ends on the side of the zone: this side belongs to the zone.
    hole = [[square(-20, -20, 30, 30)[0][0], square(0, 0, 10, 10)[0][0]]]; inside_ = lambda s: dict(area=square(*s))
    for side, s in (('west', (0, 2, 5, 5)), ('south', (2, 0, 5, 5)), ('east', (5, 5, 10, 8)), ('north', (5, 5, 8, 10))): at(f'an area in a hole, at its {side} side', hole, inside_(s))
    h('an area in a hole that has no side in common', ask(area=square(2, 2, 8, 8), zones=[(4, hole)], forests=[(4, [[4]])]), 0, M, 1, M)
    at('an area in two parts that lie on each other', [square(-5, -5, 30, 30)[0], square(-6, -6, 31, 31)[0]]); at('an area in two equal parts', [[square(-5, -5, 30, 30)[0][0]], [square(-5, -5, 30, 30)[0][0]]])

def two_faults():
    """Each refusal beside each later one: the first in the order of the rule is given."""
    global group; group = 'two faults'; X = 181 * E15
    parts = [(NOTHING, [dict(leave=2)]), (SIZE, [dict(zones=[(z, FAR) for z in range(1, 102)]), dict(weather=[image(T0 + i, {}) for i in range(101)])]), (SCENE, [dict(bands=[1] * 7 + [-1])]), (TIME, [dict(time=10 ** 14 + 1), dict(weather=[image(T0, {}), image(T0, {})])]), (POSITION, [dict(spot=point(0, 61))]), (BLOCK, [dict(block=(-1, 359, 1, 1))]),
        (WEATHER, [dict(weather=[image(T0, {9: [E18 + 1]})])]), (CELLS, [dict(block=(0, 0, 1, 1)), dict(spot=INDIA)]), (OUTLINE, [dict(area=[[[(X, 0)]]]), dict(zones=[(1, [[[(X, 0)]]])])]), (ZONE, [dict(zones=[EIGHT, EIGHT]), dict(forests=[(0, [[1]])])]), (TREE, [dict(forests=[(8, [[]])])]), (SCALE, [dict(b=0)])]
    for i, (why, l) in enumerate(parts):
        for x in l:
            h(f'{why} alone', ask(**x), why)
            for other, m in parts[i + 1:]:
                for y in m:
                    if not set(x) & set(y): h(f'{why} and {other}', ask(**x, **y), why)
    w = [[]]; h('181 degrees and a damaged tree', ask(point(181, 13), forests=[(8, w)]), POSITION); h('61 degrees and a block of width 0', ask(point(78, 61), (0, 0, 0, 1)), POSITION); h('a block that leaves the grid and a number of 10^19', ask(block=(1440, 0, 1, 1), weather=[image(T0, {0: [10 ** 19]})]), BLOCK)
    h('101 images of which one is out of its range and two are at one time', ask(weather=[image(T0 + min(i, 50), {0: [E18 + 1]}) for i in range(101)]), SIZE); h('a time and a number of one image', ask(weather=[image(10 ** 14 + 1, {0: [E18 + 1]})]), TIME)
    h('a zone with two faults', ask(zones=[(0, [[[(X, 0)]]])]), OUTLINE); h('a forest with two faults', ask(forests=[(0, [[]])]), ZONE)

# Each of the eight numbers alone is above 0, so that no two of them can change places. Feature 7 is (0.356 B1 + 0.130 B2 + 0.373 B3 + 0.085 B4 + 0.072 B5 - 0.018) / 1.016. With
# B1 = 10,160 alone it is (3616.96 - 0.018) / 1.016 = 3559.98228..., with B2 1299.98..., B3 3729.98..., B4 849.98... and B5 719.98... So a limit of 1,000 parts B1, B2 and B3 from B4 and B5,
# one of 3,000 B2 from B1 and B3, one of 3,650 B1 from B3, and one of 800 B4 from B5. B6 and B7 have no part in it: feature 5 is (B6 - B5) / (B6 + B5), and feature 6 (B5 - B7) / (B5 + B7).
def eight_numbers():
    global group; group = 'numbers'
    def one(k, limit, feature=7): return ask(bands=tuple(10_160 if i == k else 0 for i in range(8)), forests=[(8, [[(feature, limit * G, 1, 2), 100, 200]])])
    for k, above in ((0, (800, 1000, 3000)), (1, (800, 1000)), (2, (800, 1000, 3000, 3650)), (3, (800,)), (4, ()), (5, ()), (6, ()), (7, ())):
        for limit in (800, 1000, 3000, 3650): h(f'number {k + 1} alone, limit {limit}', one(k, limit), 0, 200 if limit in above else 100, 0, 8)
    # B4 alone is 849.98 and B5 719.98, which 800 parts. B5 to B7 and T alone: feature 5 is -1, 1, 0 and 0, and feature 6 is 1, 0, -1 and 0. Feature 8 is 0.00341802 * 10,160 + 149 = 183.7 for T, and else 149.
    for k, five, six, eight in ((4, 100, 200, 100), (5, 200, 100, 100), (6, 100, 100, 100), (7, 100, 100, 200)):
        for feature, limit, want in ((5, 0, five), (6, 0, six), (8, 150, eight)): h(f'number {k + 1} alone, feature {feature}', one(k, limit, feature), 0, want, 0, 8)
    h('number 7 alone, feature 6 at -1', one(6, -1, 6), 0, 100, 0, 8); h('number 6 alone, feature 6 at -1', one(5, -1, 6), 0, 200, 0, 8)
def replies():
    """What a reply shows alone: which name a refused question has, that a line is a question, that no forest, tree or zone is left out, and which list and which word is which."""
    global group; group = 'replies'
    h('one cell of the 16', ask(WHOLE, (1028, 308, 1, 1), degree=1), CELLS); h('the 16 cells and no other', ask(WHOLE, SIXTEEN, degree=1), 0, 1_000, 0, 8); h('the block has another cell', ask(block=(0, 0, 1, 1)), CELLS)
    h('three words', [1, 2, 3], NOTHING); h('a number that no cell may have, and no zone', ask(weather=[image(T0, {9: [E18 + 1]})], zones=[]), WEATHER)
    h('the 12th forest', ask(forests=[(z, [[z]]) for z in range(20, 31)] + [(8, [[1_000]])]), 0, 1_000, 0, 8); h('100 trees of 0 and one of 101,000', ask(forests=[(8, [[0]] * 100 + [[101_000]])]), 0, 1_000, 0, 8)
    h('the zone 7 has a forest too', ask(forests=[(7, [[1_000]]), (8, [[2_000]])]), 0, 2_000, 0, 8); h('no image', ask(weather=[]), 0, M, 4, 8)
    # Quantity 1 is 5 and quantity 2 is 7, so with the limit 6 feature 10 goes to 100 and feature 11 to 200.
    for feature, want in ((10, 100), (11, 200)): h(f'feature {feature} of 5 and 7', ask(weather=[image(T0, {1: [5 * G], 2: [7 * G]})], forests=[(8, [[(feature, 6 * G, 1, 2), 100, 200]])]), 0, want, 0, 8)
    h('50 far zones before the one that is touched', ask(zones=[(z, FAR) for z in range(9, 59)] + [EIGHT]), 0, 1_000, 0, 8); h('91 far zones before it', ask(zones=[(z, FAR) for z in range(9, 100)] + [EIGHT]), 0, 1_000, 0, 8)
    # One of the four cells is missing. With leave the others have the value, and with none there is no value.
    for leave, want in ((1, (0, 1_000, 0, 8)), (0, (0, M, 5, 8))): h(f'one cell of four is missing, leave {leave}', ask(INDIA, (1031, 305, 2, 2), [image(T0, {k: [M, 1, 1, 1] for k in range(17)})], leave=leave), *want)
    # (0.356 * 20,000 + 0.130 + 0.373 + 0.085 + 0.072 - 0.018) / 1.016 = 7,009..., and with B2 alone at 20,000 it is 2,559...
    for i, want in ((0, 200), (1, 100)): h(f'number {i + 1} is 20,000', ask(bands=[20_000 if j == i else 1 for j in range(8)], forests=[(8, [[(7, 5_000 * G, 1, 2), 100, 200]])]), 0, want, 0, 8)
    h('a half goes up', ask(forests=[(8, [[5]])], b=2), 0, 3, 0, 8); h('and up below 0', ask(forests=[(8, [[-5]])], b=2), 0, -2, 0, 8); h('a corner at 59.5 degrees', ask(zones=[(3, [[[(0, 595 * 10 ** 14)]]]), EIGHT]), 0, 1_000, 0, 8)


# {1 By chance}
def some_tree(r, k):
    """A tree with [k] splits, whose limits lie near the small numbers of [some]."""
    t = [r.randint(-9, 99)]; free = [0]
    for _ in range(k): i = free.pop(r.randrange(len(free))); n = len(t); t[i] = (r.choice([r.randint(0, 8), *[r.randint(9, 25)] * 3]), r.choice([0, r.randint(-3, 9), r.randint(-3 * G, 9 * G), r.randint(0, 300 * G)]), *r.choice([(n, n + 1), (n + 1, n)])); t += [r.randint(-9, 99), r.randint(-9, 99)]; free += [n, n + 1]
    return t
def some_outline(r):
    """Corners on a grid of 6 by 6, so that corners, sides and points in common are frequent."""
    return [[[(r.randint(0, 6) * E15, r.randint(0, 6) * E15) for _ in range(r.choice((0, 1, 2, 3, 3, 4, 5)))] for _ in range(r.choice((1, 1, 2)))] for _ in range(r.choice((0, 1, 1, 1, 2)))]
def some(r):
    """A question with numbers from small ranges, so that ties, gaps and equal numbers are frequent, and at times a fault."""
    pick = r.choice; degree = r.randint(0, 1); u = pick([2, 8, 16, 100, G, E18]); x = pick([r.randint(-179 * u, 179 * u), u * r.randint(-170, 170) + u // 2]); y = pick([r.randint(-59 * u, 59 * u), u * r.randint(-50, 50) + u // 2]); per = 1 if degree else 4; e = 4 if degree else 1
    k, row = math.floor(per * (180 + F(x, u)) - F(1, 2)) * e, math.floor(per * (90 - F(y, u)) - F(1, 2)) * e; more = r.randint(0, 2), r.randint(0, 2); block = max(0, k - more[0]), max(0, row - more[1]), 2 * e + more[0] + pick([0, 0, 1]), 2 * e + more[1]; size = block[2] * block[3]; gap = pick([0, .1, .5, .9]); small = pick([3, 9, 9 * G])
    weather = []; t = T0 - 12 * HOUR + pick([-1, 0, 5])
    for _ in range(pick([0, 1, 1, 2, 3])): weather.append((t, [[M if r.random() < gap else r.randint(-3, small) for _ in range(size)] for _ in range(17)])); t += pick([1, HOUR, 12 * HOUR, 24 * HOUR - 1])
    zones = [(z, some_outline(r)) for z in r.sample(range(1, 6), r.randint(0, 4))]; forests = [(z, [some_tree(r, r.randint(0, 6)) for _ in range(r.randint(1, 3))]) for z in r.sample(range(1, 6), pick([2, 4, 5]))]; forests = [(z, [forest.text_of(t) if r.random() < .2 else t for t in l]) for z, l in forests]
    q = ask(point(x, y, u), block, weather, bands=[M if r.random() < .01 else pick([0, 1, r.randint(0, 9), r.randint(0, 65_535)]) for _ in range(8)], degree=degree, code=r.randint(0, 1), leave=pick([0, 1, 1]), a=pick([1, 7, 1000]), b=pick([1, 2, 3]), area=some_outline(r) or AREA, zones=zones, forests=forests)
    if r.random() < .1: q[r.randrange(len(q))] = pick([M, -1, 0, 1, 2, 10 ** 7, 10 ** 19])
    return q
def by_chance(count, seed):
    global group; group = 'by chance'; r = random.Random(seed)
    for i in range(count): q = some(r); h(str(i), q, *model.day(q))

# {1 Running}
def text(q): return ' '.join('M' if v is None else str(v) for v in q)
def answers(folder, questions, work):
    """The answers of the program: one run for all lines."""
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'image_places_day'), str(file), str(out)], check=True, stdout=subprocess.DEVNULL, timeout=1800); return out.read_text().split('\n')[:-1]
HANDS = words, groups, line_between, days, positions, spans, trees, reasons, ends, two_faults, everywhere, outlines, eight_numbers, replies
def by_hand():
    """The questions whose answers were worked out by hand."""
    asks.clear()
    for f in HANDS: f()
    return list(asks)
def main(folder, count=3000, seed=1):
    by_hand(); by_chance(count, seed); l = asks; wrong = 0; tally = {}
    with tempfile.TemporaryDirectory(prefix='places-') as t: got = answers(folder, [x[3] for x in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (_, g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1
        if text(want) != a or text(model.day(q)) != a:
            wrong += 1
            if wrong < 25: print(g, name, '\n  ', text(q)[:300], '\n   wanted', text(want)[:200], '\n   got   ', a[:200], '\n   model ', text(model.day(q))[:200])
    print('; '.join(f'{g} {n}' for g, n in tally.items())); print(f'{len(l)} questions, {wrong} wrong'); return wrong
def of_model():
    """Whether model.py gives the answers that were worked out by hand. The others are its own, so a mistake in it shows here in an answer by hand alone."""
    for _, g, name, q, want in by_hand():
        if text(want) != text(model.day(q)): print('WRONG', g, name, want, model.day(q)); return 1
    print('model.py has the answers by hand'); return 0
if __name__ == '__main__': sys.exit(of_model() if sys.argv[1:] == ['model'] else main(sys.argv[1], *map(int, sys.argv[2:4])) > 0)
