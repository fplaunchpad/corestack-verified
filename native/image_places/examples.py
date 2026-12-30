"""The examples of the rule and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all, for the program image_places_pet in FOLDER, and examples.py model asks model.py alone. Each stands as [h(name, question,
answer)]; M is missing. Where the numbers of an answer were not worked out by hand, [same] takes those of model.py."""
import math, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; G, E18, MOST = 10 ** 9, 10 ** 18, 10 ** 6; asked = []; group = ''
NOTHING, WINDOW, SIZE, POSITION, BLOCK, IMAGE, VALUE, LEAST, SCALE, CELLS = 2, 11, *range(13, 21)
def case(program, name, question, *answer): asked.append((program, group, name, list(question), list(answer)))
def h(name, question, *answer): case('pet', name, question, *answer)
def same(name, question): h(name, question, *model.pet(question))

# {1 Questions}
def one(f, t): return [0, f, t, 0, 0, 0]
def steps(a, b, s, l, end=0): return [3, a, b, s, l, end]
def point(x, y, under=1): return [0, x, y, under]
def grid(west, north, size, under, column, row): return [1, west, north, size, under, column, row]
def ask(spot, block, *shots, w=(0, 0, 31, 0, 0, 0), lo=0, hi=32_700, leave=1, days=0, mean=1, least=1, a=1, b=1):
    return [*w, *spot, *block, lo, hi, leave, days, mean, least, a, b, len(shots), *(x for d, s, l in shots for x in (d, s, *l))]
# The place 0, 0 has C = 43,199.5 and L = 21,599.5, so all four parts are 1/4. INDIA has an irrational C, a little above 61,421.5377, and L = 18,383.5.
O, FOUR = point(0, 0), (43_199, 21_599, 2, 2); INDIA, HERE = point(7_805, 1_340, 100), (61_421, 18_383, 2, 2); LAST = 84_005
def put(size, at, v, other=M): l = [other] * size; l[at] = v; return l

def words():
    """The examples of the rule, by their numbers there. The answer is k, r, and for the window the figure, the reason, n and the days."""
    global group; group = 'of the rule'; k, r = 43_199, 21_599
    for name, spot in (('1', grid(78, 14, 1, 4, 0, 1)), ('1 as a point', point(157, 25, 8))): h(name, ask(spot, (47_902, 20_849, 2, 2)), 0, 47_902, 20_849, M, 1, 0, 0)
    h('2', ask(O, FOUR, (0, 8, [80, 160, 80, 160])), 0, k, r, 15, 0, 1, 8)
    h('3', ask(point(1, 28_800, 480), (k, 7_199, 2, 2), (0, 8, [80, 160, 80, 160])), 0, k, 7_199, 18, 0, 1, 8); h('3, the column is a whole number', ask(point(1, 0, 480), (43_200, r, 1, 2), (0, 8, [160, 160])), 0, 43_200, r, 20, 0, 1, 8)
    h('3, a cell is not there', ask(point(1, 0, 480), (43_200, r, 1, 1), (0, 8, [160])), CELLS); i = (0, 8, [0, 32_000, 0, 32_000])
    h('4', ask(INDIA, HERE, i, a=100), 0, *HERE[:2], 215_100, 0, 1, 8); h('4 at 10^8', ask(INDIA, HERE, i, a=10 ** 8), 0, *HERE[:2], 215_100_247_367, 0, 1, 8)
    five = (0, 8, [80, M, 80, 32_701]); h('5', ask(INDIA, HERE, five), 0, *HERE[:2], 10, 0, 1, 8); h('5 none', ask(INDIA, HERE, five, leave=0), 0, *HERE[:2], M, 2, 0, 0)
    h('5, all are missing', ask(INDIA, HERE, (0, 8, [M] * 4)), 0, *HERE[:2], M, 2, 0, 0); h('5, no image', ask(INDIA, HERE), 0, *HERE[:2], M, 1, 0, 0)
    h('6', ask(O, FOUR, (0, 8, [M, 160, 80, M])), 0, k, r, 15, 0, 1, 8); h('6, three cells', ask(O, FOUR, (0, 8, [M, 160, 80, 80])), 0, k, r, 13, 0, 1, 8)

def sums():
    """The images with all their cells are added at each bound first, and each image with a gap has its own two values."""
    global group; group = 'sums'; two = [(0, 8, [100, 180, 100, 180]), (8, 8, [180, 100, 180, 100])]
    # The two values grow and fall alike, so their sum is 280 at each place: 280 / 16 is 17.5, and 18 is the answer.
    h('two images whose sum is the same at each place', ask(INDIA, HERE, *two), 0, *HERE[:2], 18, 0, 2, 16); h('the same as a total', ask(INDIA, HERE, *two, mean=0, b=16), 0, *HERE[:2], 18, 0, 2, 16)
    h('the same below 0', ask(INDIA, HERE, *((d, s, [-v for v in l]) for d, s, l in two), lo=-200), 0, *HERE[:2], -17, 0, 2, 16)
    h('the same in three windows', ask(INDIA, HERE, *two, w=steps(0, 24, 8, 16, 2), mean=0, b=16), 0, *HERE[:2], 18, 0, 2, 16, *model.pet(ask(INDIA, HERE, *two, w=one(8, 24), mean=0, b=16))[3:])
    h('by days, with all days of both', ask(INDIA, HERE, *two, days=1, b=2), 0, *HERE[:2], 9, 0, 2, 16)
    # Latitude 45, longitude 1/120: C = 43,199.5 + sqrt 2, L = 10,799.5. The values are 8 sqrt 2 - 11 and 12 - 8 sqrt 2, so the sum is 1 and its half a tie. With a gap no bounds decide.
    root, at = point(1, 5_400, 120), (43_200, 10_799, 2, 2); gap, whole = (0, 8, [7, 0, M, 0]), (8, 8, [8, 0, 8, 0])
    h('a gap and a tie', ask(root, at, gap, whole, mean=0, b=2), 0, 43_200, 10_799, M, 5, 2, 16); h('the same as a mean', ask(root, at, gap, whole, a=8), 0, 43_200, 10_799, M, 5, 2, 16)
    h('the gap behind', ask(root, at, (0, 8, whole[2]), (8, 8, gap[2]), mean=0, b=2), 0, 43_200, 10_799, M, 5, 2, 16)
    h('twice the sum is no tie', ask(root, at, gap, whole, mean=0), 0, 43_200, 10_799, 1, 0, 2, 16); h('the gap alone', ask(root, at, gap, mean=0, a=1000), 0, 43_200, 10_799, 314, 0, 1, 8); h('the other alone', ask(root, at, whole, mean=0, a=1000), 0, 43_200, 10_799, 686, 0, 1, 8)
    h('open in one window and not in the next', ask(root, at, gap, whole, w=steps(0, 24, 8, 16, 2), mean=0, b=2), 0, 43_200, 10_799, M, 5, 2, 16, 0, 0, 1, 8)
    h('with none the gap does not count', ask(root, at, gap, whole, mean=0, b=2, leave=0), 0, 43_200, 10_799, 0, 0, 1, 8)
    # Two gaps whose values are x and 100 - x at each place: each has its own column, so their sum is open. The rule allows a figure here too.
    h('two gaps whose sum is the same at each place', ask(INDIA, HERE, (0, 8, [0, 100, M, 100]), (8, 8, [100, 0, M, 0]), mean=0, b=200), 0, *HERE[:2], M, 5, 2, 16)
    # Latitude 1/1440: L = 21,599 and a third. An image without the cells of one side has the same value at each bound, 1/3 or 2/3 here, and it is used as it is.
    third = point(78_050 * 1_440, 1_000, 1_440_000); s = (61_931, 21_599, 2, 2); low, up = [M, 0, M, 1], [M, 1, M, 0]; left = [0, M, 1, M]
    h('three thirds', ask(third, s, (0, 8, low), (8, 8, low), (16, 8, low), mean=0, b=2), 0, *s[:2], 1, 0, 3, 24); h('a third and two', ask(third, s, (0, 8, low), (8, 8, up), mean=0, b=2), 0, *s[:2], 1, 0, 2, 16)
    h('a third of the left side', ask(third, s, (0, 8, left), (8, 8, low), (16, 8, left), mean=0, b=2), 0, *s[:2], 1, 0, 3, 24); h('a third beside a whole image', ask(third, s, (0, 8, low), (8, 8, up), (16, 8, [2] * 4), mean=0, b=2), 0, *s[:2], 2, 0, 3, 24)
    h('two thirds of 3', ask(third, s, (0, 8, [M, 3, M, 0]), mean=0), 0, *s[:2], 2, 0, 1, 8)

def places():
    """Where the pixel is, which cells count, and at which place of the list their numbers stand."""
    global group; group = 'places'; r = 21_599
    for name, l, w in (('of the upper left', 0, F(1)), ('of the upper right', 1, 1), ('of the lower left', 2, 1), ('of the lower right', 3, 1)): h(f'the number {name} alone', ask(O, FOUR, (0, 8, put(4, l, 80))), 0, 43_199, r, 10, 0, 1, 8)
    wide = [100 * i + j for i in range(3) for j in range(5)]     # row i, column j. The four cells are the rows 1 and 2 and the columns 3 and 4.
    h('a wide block', ask(O, (43_196, 21_598, 5, 3), (0, 8, wide), b=1, a=8), 0, 43_199, r, 154, 0, 1, 8)                    # (103 + 104 + 203 + 204) / 4 = 153.5
    h('a high block', ask(O, (43_199, 21_597, 3, 5), (0, 8, [100 * i + j for i in range(5) for j in range(3)]), a=8), 0, 43_199, r, 251, 0, 1, 8)     # (200 + 201 + 300 + 301) / 4 = 250.5
    for name, at, v in (('the first', 0, 9), ('one below', 12, 9), ('the one before', 7, 9), ('the one after', 10, 9)): h(f'one more number, {name}, is of no cell that counts', ask(O, (43_196, 21_598, 5, 3), (0, 8, put(15, at, v))), 0, 43_199, r, M, 2, 0, 0)
    # A quarter to the right and three quarters down: longitude -1/960 and latitude -1/960 give C = 43,199.25 and L = 21,599.75.
    q = point(0, -1, 960); h('three quarters down', ask(q, FOUR, (0, 8, [0, 0, 32, 32])), 0, 43_199, r, 3, 0, 1, 8); h('the upper row', ask(q, FOUR, (0, 8, [32, 32, 0, 0])), 0, 43_199, r, 1, 0, 1, 8)
    e = point(-1, 0, 960); h('a quarter to the right', ask(e, FOUR, (0, 8, [0, 64, 0, 64])), 0, 43_199, r, 2, 0, 1, 8); h('the left column', ask(e, FOUR, (0, 8, [64, 0, 64, 0])), 0, 43_199, r, 6, 0, 1, 8)
    # A row that is a whole number, latitude 1/480: L = 21,599 exactly. Then the lower cells do not count.
    f = point(0, 1, 480); h('no lower cells', ask(f, (43_199, r, 2, 1), (0, 8, [80, 160])), 0, 43_199, r, 15, 0, 1, 8); h('a missing lower number is no gap', ask(f, FOUR, (0, 8, [80, 160, M, M]), leave=0), 0, 43_199, r, 15, 0, 1, 8)
    w = point(1, 0, 480); h('a missing right number is no gap', ask(w, (43_200, r, 2, 2), (0, 8, [80, M, 80, M]), leave=0), 0, 43_200, r, 10, 0, 1, 8)
    h('only the lower numbers that do not count', ask(f, FOUR, (0, 8, [M, M, 80, 160])), 0, 43_199, r, M, 2, 0, 0); h('only the right numbers that do not count', ask(w, (43_200, r, 2, 2), (0, 8, [M, 80, M, 80])), 0, 43_200, r, M, 2, 0, 0)
    # South and west, and the four ends. At 60 degrees the cosine is 1/2, at 0 it is 1.
    h('south and west', ask(point(-7_805, -1_340, 100), (24_977, 24_815, 2, 2), (0, 8, [16, 16, 8, 8])), 0, 24_977, 24_815, 2, 0, 1, 8)      # C = 86,399 - 61,421.54 and L = 21,599.5 + 3,216
    for x in (180, -180):
        for y in (60, -60): k, l = (64_799 if x > 0 else 21_599), (7_199 if y > 0 else 35_999); h(f'the corner {x}, {y}', ask(point(x, y), (k, l, 2, 2), (0, 8, [80, 160, 80, 160])), 0, k, l, 15, 0, 1, 8)
    h('the grid does not go round in the east', ask(point(180, 0), (86_399, r, 1, 2), (0, 8, [80, 80])), CELLS); h('nor in the west', ask(point(-180, 0), (0, r, 2, 2), (0, 8, [80] * 4)), CELLS)
    h('the first column', ask(point(1 - 480 * 180, 0, 480), (0, r, 1, 2), (0, 8, [80, 80])), 0, 0, r, 10, 0, 1, 8); h('the last column', ask(point(480 * 180 - 1, 0, 480), (86_399, r, 1, 2), (0, 8, [80, 80])), 0, 86_399, r, 10, 0, 1, 8)
    # Pixels of a grid: the centre is half a cell from the corner.
    h('a cell to the south-east', ask(grid(-3, 5, 2, 960, 1, 2), FOUR, (0, 8, [0, 0, 64, 64])), 0, 43_199, r, 4, 0, 1, 8)       # x = -3 + 3 = 0 and y = 5 - 5 = 0
    h('an odd size', ask(grid(-1, 0, 1, 480, 0, 0), FOUR, (0, 8, [0, 0, 32, 32])), 0, 43_199, r, 3, 0, 1, 8)                    # y = -1/960
    big = 10 ** 7; h('the largest column and row', ask(grid(-2 * big - 1, 2 * big + 1, 2, 1, big, big), FOUR, (0, 8, [80] * 4)), 0, 43_199, r, 10, 0, 1, 8)
    h('the largest size', ask(grid(-E18 // 2, E18 // 2, E18, E18, 0, 0), FOUR, (0, 8, [80] * 4)), 0, 43_199, r, 10, 0, 1, 8); h('the largest unit', ask(point(1, 0, E18), FOUR, (0, 8, [0, 80, 0, 80]), a=8), 0, 43_199, r, 40, 0, 1, 8)

def nearly():
    """At latitude 45 the row is 10,799 and the column is no fraction. These longitudes, with parts of nearly 10^-18 of a degree, were looked for: the column is within 10^-35 of a whole number, by the
    best fractions for (whole + 1/2) / 240 - 180 over the root of 1/2. The bounds of the program are about 5 10^-36 apart. The first two have the whole number between them, and the last two do not."""
    global group; group = 'nearly whole'; r = 10_799; at = lambda x, u: point(x, 45 * u, u); two = (0, 8, [80, 160, 80, 160]); NO = [M, 5, M, M]
    for m, x, u in ((61_068, 87_390_748_537_794_184_597, 829_991_427_202_632_080), (61_089, 99_178_399_732_161_161_223, 940_838_623_744_760_569)):
        h(f'the column is open at {m}', ask(at(x, u), (m - 1, r, 3, 2), (0, 8, [80] * 6)), 0, M, r, *NO); h(f'open at {m}, in three windows, and no cell is asked for', ask(at(x, u), (0, 0, 1, 1), w=steps(0, 24, 8, 8)), 0, M, r, *NO * 4)
    h('Scale stands before an open column', ask(at(x, u), (0, 0, 1, 1), b=0), SCALE)
    h('a whole number just below the bounds', ask(at(101_510_879_888_711_689_285, 920_563_634_170_255_666), (61_913, r, 2, 2), two), 0, 61_913, r, 10, 0, 1, 8); h('one just above them', ask(at(25_991_282_819_694_038_858, 228_773_473_719_578_617), (62_479, r, 2, 2), two), 0, 62_479, r, 20, 0, 1, 8)
    # Longitudes 1 and -1 are no exact places: C = 43,199.5 + 169.7056 and less.
    for x, k in ((1, 43_369), (-1, 43_029)): h(f'longitude {x}', ask(point(x, 45), (k, r, 2, 2), (0, 8, [0, 1000] * 2), mean=0), 0, k, r, 206 if x > 0 else 794, 0, 1, 8)

def spans():
    """The windows of native/images, by images of 8 days with the value 8 that lie half in and half out: each gives 4 to the total and 4 days. The days of the ends are counted by hand."""
    global group; group = 'windows'; k, r = FOUR[:2]
    def w(name, way, *ends): h(name, ask(O, FOUR, *((d, 8, [8] * 4) for d in dict.fromkeys(e - 4 for p in ends for e in p if e > 3)), w=way, days=1, mean=0), 0, k, r, *(v for f, t in ends for n in [(f > 3) + 1] for v in (4 * n, 0, n, 4 * n)))
    # December 2199 begins on day 83,975. The day behind it is 84,006, so it is no window.
    w('January of 1970', [1, 1970, 1, 1, 0, 0], (0, 31)); w('December of 1970 and January', [1, 1970, 12, 2, 0, 0], (334, 365), (365, 396)); w('the last month', [1, 2199, 11, 1, 0, 0], (83_945, 83_975))
    w('from July 1970', [2, 1970, 0, 0, 0, 0], (181, 546)); w('from July 1971, with a February of 29 days', [2, 1971, 0, 0, 0, 0], (546, 912)); w('from July 2198', [2, 2198, 0, 0, 0, 0], (83_457, 83_822)); h('1,000 months', ask(O, FOUR, w=[1, 1970, 1, 1000, 0, 0]), 0, k, r, *[M, 1, 0, 0] * 1000)
    for name, way in (('January of 2200', [1, 2200, 1, 1, 0, 0]), ('no months of 2200', [1, 2200, 1, 0, 0, 0]), ('December of 1969', [1, 1969, 12, 1, 0, 0]), ('December of 2199', [1, 2199, 12, 1, 0, 0]), ('month 0', [1, 1970, 0, 1, 0, 0]), ('past the last month', [1, 2199, 11, 2, 0, 0]), ('from July 2199', [2, 2199, 0, 0, 0, 0]), ('A below 0', steps(-1, 9, 5, 5)), ('B past the last day', steps(9, LAST + 1, 366, 1)),
        ('B before A', steps(9, 8, 5, 5)), ('a step of 367', steps(0, 9, 367, 5)), ('a length of 0', steps(0, 9, 5, 0)), ('a length of 367', steps(0, 9, 5, 367)), ('a whole window past the last day', steps(LAST - 5, LAST, 3, 3, 1))): h(name, ask(O, FOUR, w=way), WINDOW)
    h('no months, before the end is looked at', ask(O, FOUR, w=[1, 2199, 12, 0, 0, 0]), SIZE)
    w('steps that are cut', steps(0, 55, 20, 20), (0, 20), (20, 40), (40, 55)); w('that are whole', steps(0, 55, 20, 20, 1), (0, 20), (20, 40), (40, 60)); w('that fit', steps(0, 55, 20, 20, 2), (0, 20), (20, 40)); w('that just fit', steps(0, 60, 20, 20, 2), (0, 20), (20, 40), (40, 60)); w('the longest', steps(0, 366, 366, 366, 2), (0, 366))
    h('A is B', ask(O, FOUR, (0, 8, [8] * 4), w=steps(0, 0, 1, 1, 1), days=1, mean=0), 0, k, r, 1, 0, 1, 1); h('whole up to the last day', ask(O, FOUR, w=steps(LAST - 6, LAST - 2, 3, 3, 1)), 0, k, r, *[M, 1, 0, 0] * 2)
    h('1,000 steps', ask(O, FOUR, w=steps(0, 999, 1, 1)), 0, k, r, *[M, 1, 0, 0] * 1000)
    for name, way in (('a number behind one window', [0, 0, 9, 0, 1, 0]), ('an end for one window', [0, 0, 9, 0, 0, 1]), ('a number behind months', [1, 1970, 1, 1, 1, 0]), ('an end for months', [1, 1970, 1, 1, 0, 1]), ('a month for a year', [2, 1970, 1, 0, 0, 0]), ('a count for a year', [2, 1970, 0, 1, 0, 0]), ('an end of -1', steps(0, 9, 1, 1, -1))): h(name, ask(O, FOUR, w=way), NOTHING)

def lists():
    """Many of each list, and one known of many."""
    global group; group = 'lists'; k, r = FOUR[:2]; n = 60; level = [80] * 4
    for at in (0, 1, 29, n - 1): h(f'image {at} of {n} is the only one with numbers', ask(O, FOUR, *((8 * i, 8, level if i == at else [M] * 4) for i in range(n)), w=one(0, 480)), 0, k, r, 10, 0, 1, 8)
    for at in (0, 29, n - 1): h(f'image {at} of {n} is the only one without', ask(O, FOUR, *((8 * i, 8, level if i != at else [M] * 4) for i in range(n)), w=one(0, 480)), 0, k, r, 10, 0, n - 1, 8 * (n - 1))
    h('sixty equal images', ask(O, FOUR, *((8 * i, 8, level) for i in range(n)), w=one(0, 480), mean=0), 0, k, r, 80 * n, 0, n, 8 * n)
    h('each image has its own numbers', ask(O, FOUR, *((8 * i, 8, [i] * 4) for i in range(n)), w=one(0, 480), mean=0), 0, k, r, 1_770, 0, n, 8 * n)
    l = [(8 * i, 8, [8 * i] * 4) for i in range(40)]; h('forty windows', ask(O, FOUR, *l, w=steps(0, 319, 8, 8)), 0, k, r, *(x for i in range(40) for x in (i, 0, 1, 8)))
    h('windows with no image between', ask(O, FOUR, (0, 8, level), (32, 8, level), w=steps(0, 39, 8, 8)), 0, k, r, 10, 0, 1, 8, *[M, 1, 0, 0] * 3, 10, 0, 1, 8)
    side = 20; block = (k - 9, r - 9, side, side)
    for name, at in (('the first that counts', 9 * side + 9), ('the last that counts', 10 * side + 10)): h(f'a block of 400 with one number, {name}', ask(O, block, (0, 8, put(400, at, 80))), 0, k, r, 10, 0, 1, 8)
    h('a block of 400 with all numbers but the four', ask(O, block, (0, 8, [M if i in (189, 190, 209, 210) else 80 for i in range(400)])), 0, k, r, M, 2, 0, 0); h('a block of 400 numbers', ask(O, block, (0, 8, list(range(400))), a=8), 0, k, r, 200, 0, 1, 8)     # 199.5
    h('gaps and whole images in turn', ask(O, FOUR, *((8 * i, 8, [80, M, 80, 80] if i % 2 else level) for i in range(10)), w=one(0, 80)), 0, k, r, 10, 0, 10, 80); h('the same with none', ask(O, FOUR, *((8 * i, 8, [80, M, 80, 80] if i % 2 else level) for i in range(10)), w=one(0, 80), leave=0), 0, k, r, 10, 0, 5, 40)

def month():
    """The days that count, the reasons and the figure."""
    global group; group = 'month'; k, r = FOUR[:2]; A = lambda *l, **m: ask(O, FOUR, *((d, s, [v] * 4) for d, s, v in l), **m)
    h('by start the image before does not count', A((0, 8, 80), (8, 8, 160), w=one(4, 20)), 0, k, r, 20, 0, 1, 8); h('by days half of it does', A((0, 8, 80), (8, 8, 160), w=one(4, 20), days=1), 0, k, r, 17, 0, 2, 12)     # (40 + 160) / 12
    h('total by days', A((0, 8, 80), (8, 8, 160), w=one(4, 20), days=1, mean=0), 0, k, r, 200, 0, 2, 12); h('total by start', A((0, 8, 80), (8, 8, 160), w=one(0, 20), mean=0), 0, k, r, 240, 0, 2, 16)
    h('an image of 5 days by start', A((0, 5, 80)), 0, k, r, 10, 0, 1, 5); h('and by days', A((0, 5, 80), days=1), 0, k, r, 16, 0, 1, 5); h('an image longer than the window', A((0, 8, 80), w=one(3, 5), days=1, mean=0), 0, k, r, 20, 0, 1, 2)
    h('the first day of a window', A((7, 1, 80), w=one(7, 8)), 0, k, r, 10, 0, 1, 1); h('the day behind it', A((8, 1, 80), w=one(7, 8)), 0, k, r, M, 1, 0, 0); h('an empty window', A((7, 1, 80), w=one(7, 7)), 0, k, r, M, 1, 0, 0)
    for days, least, why in ((1, 8, 0), (1, 9, 3), (0, 9, 0)): h(f'least {least}, days {days}', A((0, 8, 80), days=days, least=least), 0, k, r, M if why else 10, why, 1, 8)
    h('least is above the days of the window', A((0, 8, 80), w=one(0, 8), days=1, least=9), 0, k, r, M, 3, 1, 8)
    h('no image meets it by days', A((0, 8, 80), (20, 8, 80), w=one(9, 19), days=1), 0, k, r, M, 1, 0, 0); h('one that does and one that does not', A((0, 8, 80), (12, 8, 80), w=one(9, 19), days=1, mean=0), 0, k, r, 70, 0, 1, 7)
    for m in (0, 1): h(f'half of an image with a gap, mean {m}', ask(O, FOUR, (0, 8, [80, M, 80, 80]), w=one(4, 20), days=1, mean=m), 0, k, r, 10 if m else 40, 0, 1, 4)
    h('least is for the days with a value', A((0, 8, 80), (8, 8, M), days=1, least=9), 0, k, r, M, 3, 1, 8); h('no value before too few days', A((0, 8, M), days=1, least=9), 0, k, r, M, 2, 0, 0)
    h('a half goes up', A((0, 8, 4)), 0, k, r, 1, 0, 1, 8); h('a half below 0 too', A((0, 8, -4), lo=-9), 0, k, r, 0, 0, 1, 8); h('less than half below 0', A((0, 8, -5), lo=-9), 0, k, r, -1, 0, 1, 8)
    h('lo and hi are valid', ask(O, FOUR, (0, 8, [8, 24, 7, 25]), lo=8, hi=24), 0, k, r, 2, 0, 1, 8); h('lo is hi', ask(O, FOUR, (0, 8, [8, 24, 7, 25]), lo=24, hi=24), 0, k, r, 3, 0, 1, 8)
    h('the scale', A((0, 8, 80), a=7, b=3), 0, k, r, 23, 0, 1, 8); h('the mean is over the images and not over each', A((0, 8, 12), (8, 8, 11)), 0, k, r, 1, 0, 2, 16)        # 23 / 16
    # February of 1972 is from day 761 to day 790, as 1970 and 1971 have 730 days and January 31, and it has 29 days.
    h('February of 1972', A((785, 8, 80), w=[1, 1972, 2, 1, 0, 0], days=1, mean=0), 0, k, r, 50, 0, 1, 5); h('a year from July', A((180, 8, 80), (546, 8, 160), w=[2, 1970, 0, 0, 0, 0], days=1, mean=0), 0, k, r, 70, 0, 1, 7)     # July 1970 begins on day 181, and July 1971 on day 546

def ends():
    """Both ends of each range, and one more."""
    global group; group = 'ends'; k, r = FOUR[:2]; ok = lambda v=10, n=1, d=8: [0, k, r, v, 0, n, d]; L = (0, 8, [80] * 4); q = lambda *s, **m: ask(O, FOUR, *s or (L,), **m)
    for u in (1, E18): h(f'under {u}', ask(point(0, 0, u), FOUR, L), *ok())
    for u in (0, -1, E18 + 1): h(f'under {u}', ask(point(0, 0, u), FOUR, L), POSITION); h(f'under {u} of a grid', ask(grid(-1, 1, 2, u, 0, 0), FOUR, L), POSITION)
    for s in (0, -1, E18 + 1): h(f'size {s}', ask(grid(-1, 1, s, 2, 0, 0), FOUR, L), POSITION)
    h('a size above 10^18 whose centre is on the grid', ask(grid(-1, 1, E18 + 1, E18, 0, 0), FOUR, L), POSITION)
    for c in (-1, 10 ** 7 + 1): h(f'column {c}', ask(grid(-2 * c - 1, 1, 2, 1, c, 0), FOUR, L), POSITION); h(f'row {c}', ask(grid(-1, 2 * c + 1, 2, 1, 0, c), FOUR, L), POSITION)
    for x, y in ((181, 0), (-181, 0), (0, 61), (0, -61)): h(f'outside at {x}, {y}', ask(point(x, y), FOUR, L), POSITION); h(f'a little outside at {x}, {y}', ask(point(*(E18 // 1000 * (abs(v) - 1) * (v > 0 or -1) + (v > 0 or -1) if v else 0 for v in (x, y)), E18 // 1000), FOUR, L), POSITION)
    h('a grid that ends outside', ask(grid(359, 1, 2, 2, 1, 0), FOUR, L), POSITION); h('a corner outside, and the centre at the end', ask(grid(359, 121, 2, 2, 0, 0), (64_799, 7_199, 2, 2), L), 0, 64_799, 7_199, 10, 0, 1, 8)
    big = lambda w, g, v=80: (0, 8, [v] * (w * g)); h('400 columns', ask(O, (43_000, r, 400, 2), big(400, 2)), *ok()); h('401 columns', ask(O, (43_000, r, 401, 2), big(401, 2)), BLOCK); h('400 rows', ask(O, (k, 21_300, 2, 400), big(2, 400)), *ok()); h('401 rows', ask(O, (k, 21_300, 2, 401), big(2, 401)), BLOCK)
    for b in ((k, r, 0, 2), (k, r, 2, 0), (k, r, -2, 2), (k, r, 2, -2), (k, r, -2, -2)): h(f'a block {b[2:]} has no numbers', ask(O, b, (0, 8, [])), BLOCK); h(f'a block {b[2:]} with numbers', ask(O, b, L), NOTHING)
    for b in ((-1, r, 2, 2), (86_399, r, 2, 2), (k, -1, 2, 2), (k, 43_199, 2, 2)): h(f'a block outside at {b[:2]}', ask(O, b, L), BLOCK)
    for b in ((0, 0, 2, 2), (86_398, 43_198, 2, 2)): h(f'a block in the corner at {b[:2]}', ask(O, b, L), CELLS)
    for b in ((k + 1, r, 2, 2), (k - 1, r, 2, 2), (k, r + 1, 2, 2), (k, r - 1, 2, 2)): h(f'a block one cell away at {b[:2]}', ask(O, b, L), CELLS)
    for d in (0, LAST): h(f'day {d}', q((d, 8, [80] * 4), w=one(d, d) if d else one(0, 9)), *(ok() if not d else [0, k, r, M, 1, 0, 0]))
    for s in ((-1, 8), (LAST + 1, 8), (0, 0), (0, 9), (0, -1)): h(f'an image {s}', q((*s, [80] * 4)), IMAGE)
    h('two images on one day', q(L, L), IMAGE); h('an image before the end of the last one', q(L, (7, 8, [80] * 4)), IMAGE); h('an image at its end', q(L, (8, 8, [80] * 4)), *ok(10, 2, 16)); h('two that lie one over the other, later', q((16, 8, [80] * 4), (20, 8, [80] * 4)), IMAGE); h('images in the wrong order', q((8, 8, [80] * 4), L), IMAGE)
    for v in (MOST, -MOST): h(f'the number {v}', q((0, 8, [v] * 4), lo=-G, hi=G), *ok(v // 8)); h(f'one number is {v + (v > 0 or -1)}', q((0, 8, [80, 80, 80, v + (v > 0 or -1)])), VALUE)
    h('a number outside the range where no cell counts', ask(O, (k, r, 3, 2), (0, 8, [80, 80, MOST + 1, 80, 80, 80])), VALUE); h('the last number of a block, where no cell counts', ask(O, (k, r, 3, 2), (0, 8, [80] * 5 + [-MOST - 1])), VALUE); h('in the last image, outside each window', q(L, (100, 8, [80, 80, 80, MOST + 1])), VALUE)
    for lo, hi in ((-G - 1, 9), (0, G + 1), (5, 4), (G + 1, G + 2)): h(f'lo {lo}, hi {hi}', q(lo=lo, hi=hi), VALUE)
    h('least 366', q(least=366), *ok()); h('least 366 by days', q(least=366, days=1), 0, k, r, M, 3, 1, 8)
    for v in (0, 367, -1): h(f'least {v}', q(least=v), LEAST)
    for v in (0, -1, G + 1): h(f'a {v}', q(a=v), SCALE); h(f'b {v}', q(b=v), SCALE)
    h('a and b at the end', q(a=G, b=G), *ok()); h('a at the end', q(a=G), *ok(10 * G)); h('b at the end', q(b=G), *ok(0))
    # The windows are those of native/images: their refusals come first.
    for name, w, why in (('to before from', one(9, 0), WINDOW), ('day -1', one(-1, 9), WINDOW), ('day 84,006', one(0, LAST + 1), WINDOW), ('month 13', [1, 1970, 13, 1, 0, 0], WINDOW), ('no months', [1, 1970, 1, 0, 0, 0], SIZE), ('1,001 months', [1, 1970, 1, 1001, 0, 0], SIZE), ('year 1969', [2, 1969, 0, 0, 0, 0], WINDOW),
        ('steps of 0', steps(0, 9, 0, 1), WINDOW), ('1,001 steps', steps(0, 1000, 1, 1), SIZE), ('way 4', [4, 0, 9, 0, 0, 0], NOTHING), ('way -1', [-1, 0, 9, 0, 0, 0], NOTHING), ('an end of 3', steps(0, 9, 1, 1, 3), NOTHING), ('a number that has to be 0', [0, 0, 9, 1, 0, 0], NOTHING)): h(name, q(w=w), why)
    n = [(i, 1, [80] * 4) for i in range(1001)]; h('1,000 images', q(*n[:1000], w=one(0, 1000), mean=0), *ok(80_000, 1000, 1000)); h('1,001 images', q(*n), SIZE)
    g = q(); at = {'leave': 16, 'days': 17, 'mean': 18}
    for name, i in at.items():
        for v in (2, -1, M): h(f'{name} is {v}', [*g[:i], v, *g[i + 1:]], NOTHING)
    for i in [*range(6), *range(6, 16), *range(19, 25)]: h(f'number {i} is missing', [*g[:i], M, *g[i + 1:]], NOTHING)
    h('the way of the place is 2', [*g[:6], 2, *g[7:]], NOTHING); h('one number less', g[:-1], NOTHING); h('one more', [*g, 1], NOTHING); h('one image too many is said', [*g[:22], 2, *g[23:]], NOTHING); h('-1 images', [*g[:22], -1], NOTHING); h('no words', [], NOTHING); h('a missing day', [*g[:23], M, *g[24:]], NOTHING)
    h('a number for a larger block', ask(O, FOUR, (0, 8, [80] * 6)), NOTHING)

def from_review():
    """What no answer above asks: one or two days of an image with a gap, Cells without an image, numbers at the end of the range by days, and a month as the source has it."""
    global group; group = 'from a review'; k, r = FOUR[:2]; L = [80] * 4; GAP = [80, M, 80, 80]
    h('one day of a gap',ask(O,FOUR,(0,8,GAP),w=one(7,9),days=1,mean=0),0,k,r,10,0,1,1)
    h('one day of a gap and a whole image',ask(O,FOUR,(0,8,GAP),(8,8,[160]*4),w=one(7,9),days=1),0,k,r,15,0,2,2)
    h('two days of a gap at the end',ask(O,FOUR,(0,8,GAP),w=one(0,2),days=1,mean=0),0,k,r,20,0,1,2)
    h('no image and no cell, by days, for the total',ask(O,(0,0,2,2),days=1,mean=0),CELLS)
    h('no image and no cell',ask(O,(0,0,2,2)),CELLS)
    h('no image and no cell, for a pixel of a grid',ask(grid(-1,1,2,480,0,0),(0,0,2,2)),CELLS)
    h('the largest valid number of the source, by days',ask(O,FOUR,(0,8,[32_700]*4),days=1,mean=0),0,k,r,32_700,0,1,8)
    h('a number below 0, by days',ask(O,FOUR,(0,8,[-80]*4),lo=-100,days=1,mean=0),0,k,r,-80,0,1,8)
    h('a total above 10^13',ask(O,FOUR,*((8*i,8,[MOST]*4) for i in range(20)),w=one(0,160),mean=0,lo=0,hi=MOST,a=G),0,k,r,2*10**16,0,20,160)
    h('zeros with none',ask(O,FOUR,(0,8,[0]*4),(8,8,[160]*4),leave=0),0,k,r,10,0,2,16)
    h('lo is hi in the second image',ask(O,FOUR,(0,8,[80]*4),(8,8,[80]*4),lo=80,hi=80),0,k,r,10,0,2,16)
    h('8 days behind an image without a value',ask(O,FOUR,(0,8,[M]*4),(8,8,L),(16,8,[160]*4),days=1,mean=0),0,k,r,240,0,2,16)
    h('the last row of a block of 20',ask(O,(43_190,21_581,20,20),(0,8,[M if i<380 else 80 for i in range(400)])),0,k,r,10,0,1,8)
    # A crop month of the real layer: composites begin on day 1, 9, ... of the year, the one of 27 December 2019 has 5 days. 18,257 is 27 December. By days 480 * 2 / 8 + 400 + 320 + 200 = 1,040 over 23 days.
    h('December 2019 by start',ask(O,FOUR,(18_233,8,[400]*4),(18_241,8,[320]*4),(18_249,8,[32_761]*4),(18_257,5,[200]*4),(18_262,8,[240]*4),w=[1,2019,12,1,0,0],a=100),0,k,r,3_833,0,3,21)
    h('December 2019 by days',ask(O,FOUR,(18_225,8,[480]*4),(18_233,8,[400]*4),(18_241,8,[320]*4),(18_249,8,[32_761]*4),(18_257,5,[200]*4),(18_262,8,[240]*4),w=[1,2019,12,1,0,0],a=100,days=1),0,k,r,4_522,0,4,23)

def everywhere():
    """Long windows, many images, and refusals in a question that has no image."""
    global group; group = 'everywhere'
    k, r = FOUR[:2]; full = [64] * 4; gap = [64, 64, 64, M]; run = lambda n, l=full: [(8 * i, 8, l) for i in range(n)]; far = one(0, 80_000)
    # 64 in 8 days are 8 for each day, however many days there are.
    for n in (45, 46, 47, 93, 125, 126, 1_000): h(f'the mean by days over {8 * n} days', ask(O, FOUR, *run(n), w=far, days=1), 0, k, r, 8, 0, n, 8 * n); h(f'the mean by start over {n} images', ask(O, FOUR, *run(n), w=far), 0, k, r, 8, 0, n, 8 * n)
    for n in (45, 400): h(f'{n} images with a gap and one without, by days', ask(O, FOUR, *run(n, gap), (8 * n, 8, full), w=far, days=1), 0, k, r, 8, 0, n + 1, 8 * n + 8)
    h('the largest total', ask(O, FOUR, *run(1_000, [MOST] * 4), w=far, hi=G, mean=0, a=G), 0, k, r, E18, 0, 1_000, 8_000); h('the smallest total', ask(O, FOUR, *run(1_000, [-MOST] * 4), w=far, lo=-G, mean=0, a=G), 0, k, r, -E18, 0, 1_000, 8_000)
    # Longitude 2001/960000 on the equator: the column is 43,200 + 1/4000, and the cell with 1/4000 of the weight is the only one with a number.
    h('a cell with a 4,000th of the weight alone', ask(point(1, 0, 480), (43_200, r, 1, 2), (0, 8, [72, 72])), 0, 43_200, r, 9, 0, 1, 8); h('the same place a little to the east, on the equator', ask(point(2_001, 0, 960_000), (43_200, r, 2, 2), (0, 8, [M, 72, M, 72])), 0, 43_200, r, 9, 0, 1, 8)
    for name, more in (('without an image', []), ('with 1,000 images', run(1_000))):
        h(f'lo above hi, {name}', ask(O, FOUR, *more, lo=2, hi=1), VALUE); h(f'Position, {name}', ask(point(0, 61), FOUR, *more), POSITION); h(f'Least, {name}', ask(O, FOUR, *more, least=0), LEAST); h(f'Scale, {name}', ask(O, FOUR, *more, b=0), SCALE)
        h(f'Block, {name}', ask(O, (-1, r, 2, 2), *more), BLOCK); h(f'Cells, {name}', ask(O, (0, 0, 2, 2), *more), CELLS)
    h('the last of 1,000 images begins too early', ask(O, FOUR, *run(999), (8 * 999 - 1, 8, full)), IMAGE); h('a number outside in the last of 1,000 images', ask(O, FOUR, *run(999), (8 * 999, 8, [64, 64, 64, MOST + 1])), VALUE)

def two_faults():
    """Each refusal beside each later one: the first in the order of the rule is given."""
    global group; group = 'two faults'; L = [80] * 4
    parts = [(NOTHING, dict(leave=2)), (WINDOW, dict(w=one(9, 0))), (SIZE, dict(shots=[(i, 1, L) for i in range(1001)])), (POSITION, dict(spot=point(0, 61))), (BLOCK, dict(block=(-1, 21_599, 2, 2))), (IMAGE, dict(shots=[(0, 9, L)])), (VALUE, dict(hi=-1)), (LEAST, dict(least=0)), (SCALE, dict(b=0)), (CELLS, dict(block=(0, 0, 2, 2)))]
    for i, (why, x) in enumerate(parts):
        h(f'{why} alone', make(x), why)
        for other, y in parts[i + 1:]:
            if not set(x) & set(y): h(f'{why} and {other}', make(x | y), why)
    h('a size of the windows and a window', ask(O, FOUR, w=[1, 1970, 13, 0, 0, 0]), WINDOW); h('Size of the windows and Position', ask(point(0, 61), FOUR, w=[1, 1970, 1, 0, 0, 0]), SIZE); h('61 degrees and a block of width 0', ask(point(0, 61), (0, 0, 0, 2)), POSITION)
    h('a stored 10^7 in a block without the cells', ask(O, (0, 0, 2, 2), (0, 8, [10 ** 7] * 4)), VALUE); h('a block that leaves the grid and a stored 10^7', ask(O, (86_399, 0, 2, 2), (0, 8, [10 ** 7] * 4)), BLOCK); h('an overlap and a stored 10^7', ask(O, FOUR, (0, 8, [10 ** 7] * 4), (7, 8, L)), IMAGE)
def make(x): x = dict(x); return ask(x.pop('spot', O), x.pop('block', FOUR), *x.pop('shots', [(0, 8, [80] * 4)]), **x)

def replies():
    """What a reply shows alone: that a refused question has its name and nothing else, that a line is a question, and which word is which."""
    global group; group = 'replies'; k, r = FOUR[:2]; E = [80] * 4; GAP = [80, M, 80, 80]
    h('three words', [1, 2, 3], NOTHING); h('one cell of the four alone', ask(O, (k, r, 1, 1), (0, 8, [80])), CELLS)
    h('301 images of 8 days', ask(O, FOUR, *((8 * i, 8, E) for i in range(301)), w=one(0, 8 * 301)), 0, k, r, 10, 0, 301, 2_408)
    h('one cell of the four is missing, leave', ask(O, FOUR, (0, 8, GAP)), 0, k, r, 10, 0, 1, 8); h('and none', ask(O, FOUR, (0, 8, GAP), leave=0), 0, k, r, M, 2, 0, 0)
    # 10 / 4 = 2.5 and -10 / 4 = -2.5.
    h('a half goes up', ask(O, FOUR, (0, 8, E), b=4), 0, k, r, 3, 0, 1, 8); h('and up below 0', ask(O, FOUR, (0, 8, [-80] * 4), lo=-100, b=4), 0, k, r, -2, 0, 1, 8)

# {1 By chance}
def some(r, reach=180):
    """A question with numbers from small ranges, so that ties, gaps and equal numbers are frequent, and at times a fault. [reach] is the largest longitude."""
    pick = r.choice; u = pick([1, 7, 480, 960, 1_440, 10 ** 6, E18]); x = pick([0, *[r.randint(-reach * u, reach * u)] * 9]); y = pick([0, 60 * u, -60 * u, *[r.randint(-60 * u, 60 * u)] * 12]); low, _ = model.bounds(F(x, u), F(y, u))
    k, row = math.floor(low), math.floor(240 * (90 - F(y, u)) - F(1, 2)); w, g = r.randint(2, 4), r.randint(2, 4); block = (max(0, k - r.randint(0, w - 2)), max(0, row - r.randint(0, g - 2)), w, g); shots = []; d = r.randint(0, 3); small = pick([4, 40, 30_000])
    for _ in range(pick([0, 1, 1, 2, 2, 3, 6])): s = r.randint(1, 8); shots.append((d, s, [M if r.random() < .15 else r.randint(-3, small) for _ in range(w * g)])); d += s + pick([0, 0, 1, 5])
    if r.random() < .5 and shots: v = shots[-1][2]; shots.append((d, 8, [M if z is None else small - z for z in v]))     # what one image grows by the next one falls by
    windows = pick([one(0, 40), one(3, 17), steps(0, 30, 7, 9, r.randint(0, 2)), [1, 1970, 1, 2, 0, 0]])
    q = ask([0, x, y, u], block, *shots, w=windows, lo=pick([-3, 0, 1]), hi=pick([small, small, 3]), leave=r.randint(0, 1), days=r.randint(0, 1), mean=r.randint(0, 1), least=pick([1, 1, 9, 16]), a=pick([1, 1, 8, 1000, G]), b=pick([1, 2, 3, 16]))
    if r.random() < .06: q[r.randrange(len(q))] = pick([M, -1, 0, 1, 10 ** 7])
    return q
def by_chance(count, seed):
    global group; group = 'by chance'; r = random.Random(seed)
    # A place a billionth of a degree beside INDIA, where a = 10^9 shows all digits, and a pixel of a grid with long numbers.
    same('a billionth of a degree', ask(point(7_805 * 10 ** 7 + 1, 1_340 * 10 ** 7, G), HERE, (0, 8, [0, 32_000] * 2), a=G)); same('a grid of 10^17', ask(grid(78 * 10 ** 17, 14 * 10 ** 17, 3 * 10 ** 13, 10 ** 17, 111, 222), (0, 0, 1, 1)))
    for i in range(count): same(str(i), some(r))

# {1 Running}
def text(q): return ' '.join('M' if v is None else str(v) for v in q)
def answers(folder, program, questions, work, name='image_places_pet'):
    """The answers of a program: one run for all lines."""
    file, out = work/'in', work/'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder)/name), file, out], check=True, stdout=subprocess.DEVNULL, timeout=1800); return out.read_text().split('\n')[:-1]
HANDS = words, sums, places, nearly, spans, lists, month, ends, two_faults, from_review, everywhere, replies
def by_hand():
    """The questions whose answers were worked out by hand, but for those that say [same]."""
    asked.clear()
    for f in HANDS: f()
    return list(asked)
def all_cases(count=4000, seed=1): by_hand(); by_chance(count, seed); return asked
def main(folder, count=4000, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}
    with tempfile.TemporaryDirectory() as t: got = answers(folder, 'pet', [x[3] for x in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (_, g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1
        if text(want) != a or text(model.pet(q)) != a:
            wrong += 1
            if wrong < 25: print(g, name, '\n  ', text(q)[:300], '\n   wanted', text(want)[:200], '\n   got   ', a[:200], '\n   model ', text(model.pet(q))[:200])
    print('; '.join(f'{g} {n}' for g, n in tally.items())); print(f'{len(l)} questions, {wrong} wrong'); return wrong
def of_model():
    """Whether model.py gives the answers that were worked out by hand. The others are its own, so a mistake in it shows here in an answer by hand alone."""
    for _, g, name, q, want in by_hand():
        if text(want) != text(model.pet(q)): print('WRONG', g, name); return 1
    print('model.py has the answers by hand'); return 0
if __name__ == '__main__': sys.exit(of_model() if sys.argv[1:] == ['model'] else main(sys.argv[1], *map(int, sys.argv[2:4])) > 0)
