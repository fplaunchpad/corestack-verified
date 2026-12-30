"""The examples of the rule and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of
model.py. examples.py FOLDER [COUNT SEED] runs them all, for the programs image_chains_dates, image_chains_values and image_chains_cells in FOLDER, and
examples.py model asks model.py alone. Each stands as [case(program, name, question, answer)]; M is missing. Where the numbers of an answer were not worked out
by hand, [same] takes those of model.py."""
import itertools, pathlib, random, struct, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; G = 10 ** 9; T12, T16 = 10 ** 12, 10 ** 16; DAY = 86_400_000; asked = []; group = ''
NOTHING, WINDOW, ZONE, SIZE, SENSOR, TIME, QUALITY, VALUE, SCALE = 2, *range(11, 19)
PLACE, IMAGE, NUMBER, LEAST = 14, 15, 16, 17
def case(program, name, question, *answer): asked.append((program, group, name, list(question), list(answer)))
def same(program, name, question): case(program, name, question, *getattr(model, program)(question))
def flat(l): return [v for x in l for v in x]

# {1 Sections 4 and 5}
MEANS, MIDDLE, AVERAGE, KERNEL = 1, 2, 3, 4
def one(f, t): return [0, f, t, 0, 0, 0]
def steps(a, b, s, l, end=0): return [3, a, b, s, l, end]
def forth(m, c, d): return [0, m, c, d]
def back(m, c, d): return [1, m, c, d]
def sensor(masks=(), p=(), q=(), lim=None): return [len(masks), *masks, len(p), *flat(p), len(q), *flat(q), *([0] if lim is None else [1, *lim])]
PLAIN = sensor()
def shot(p, q, t=0, by=1, marks=()):
    """[p] and [q] are whole numbers, M, or pairs of a decimal."""
    pair = lambda v: v if isinstance(v, tuple) else (v, 0)
    return [t, by, len(marks), *marks, *pair(p), *pair(q)]
def ask(what, *shots, w=(0, 0, 1, 0, 0, 0), zone=0, below=0, zero=0, a=10 ** 6, b=1, sensors=(PLAIN,)):
    return [what, *w, zone, below, zero, a, b, len(sensors), *flat(sensors), len(shots), *flat(s if isinstance(s, list) else shot(*s) for s in shots)]
def v(name, question, *answer): case('values', name, question, *answer)
REFLECT = forth(275, -2 * 10 ** 6, 10 ** 7); UNIT4 = forth(1, 0, 10_000); O_RED, O_NEAR = (101_991, -210, 100_000), (114_061, -1630, 100_000); S_RED, S_NEAR = (105_681, -240, 100_000), (100_450, -760, 100_000)

# {1 Section 6}
def cell(*shots, w=(0, 0, 31, 0, 0, 0), right=250_000_000, up=500_000_000, lo=0, hi=32_700, leave=1, days=0, mean=1, least=1, a=1, b=1):
    return [*w, right, up, lo, hi, leave, days, mean, least, a, b, len(shots), *(x for d, s, l in shots for x in (d, s, *l))]
def c(name, question, *answer): case('cells', name, question, *answer)

# {1 Section 3}
N = model.M; A0 = 17_348; T13 = 10 ** 13
def dated(weights, maps, shots, lists=((8, 9, 10, 11),), A=A0, length=364, lo=-T13, hi=T13, least=0, a=1, b=1, unit=(1, 1)):
    """[maps] has a year and the classes, [shots] a day and the values."""
    n = lambda l: [N if x is None else x for x in l]
    return [5, A, length, 3, len(maps), *unit, 1, len(weights), len(lists), len(shots), lo, hi, least, a, b, *(-1 if l is None else len(l) for l in lists), *(x for l in lists for x in l or ()), *weights, *(x for _, m in maps for x in n(m)), *(x for _, s in shots for x in n(s)), *(y for y, _ in maps), *(d for d, _ in shots)]
def d(name, question, *answer): case('dates', name, question, *answer)
def told(years, shots, W=4, heads=((0, 2, 4, 10 ** 6, 4), (0, 1, 1, 250_000, 1)), n=2): return [0, *years, n, W, *flat(heads), *flat(shots)]
TWO = [(2017, (8, 8)), (2018, (6, 8))]

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'
    v('1', ask(MIDDLE, (3, 1), (2, 1)), 0, 416_667, 0, 2, 2); v('1 a = 1', ask(MIDDLE, (3, 1), (2, 1), a=1), 0, 0, 0, 2, 2); v('2', ask(AVERAGE, (3, 1), (3, 1), (1, 1), a=1), 0, 0, 0, 3, 3)
    five = [(3, 1), (M, 1), (-1, 3), (0, 0), (2, 1)]; v('3', ask(MIDDLE, *five), 0, 416_667, 0, 5, 2); v('3 zero', ask(MIDDLE, *five, zero=1), 0, 333_333, 0, 5, 3)
    v('3 mask', ask(MIDDLE, *(shot(*x, marks=[k]) for x, k in zip(((3, 1), (2, 1), (2, 1), (1, 1)), (0, 16, M, 8))), sensors=[sensor([16])]), 0, 250_000, 0, 4, 2)
    v('3 no image', ask(MIDDLE), 0, M, 1, 0, 0); v('3 no index', ask(MIDDLE, (M, 1), (1, -1)), 0, M, 2, 2, 0)
    v('3 steps', ask(MIDDLE, *((*x, k * DAY) for x, k in (((3, 1), 0), ((2, 1), 16), ((1, 1), 32))), w=steps(0, 32, 16, 16)), 0, 500_000, 0, 1, 1, 333_333, 0, 1, 1, M, 1, 0, 0)
    v('4', ask(MIDDLE, ((10_066_330, 25), (13_421_773, 27)), sensors=[sensor((), [back(*O_NEAR)], [back(*O_RED)])]), 0, 469_513, 0, 1, 1)
    v('4 unit4', ask(MIDDLE, (3000, 500), sensors=[sensor((), [UNIT4, back(*S_NEAR)], [UNIT4, back(*S_RED)])]), 0, 721_290, 0, 1, 1); v('4 the code', ask(MIDDLE, (3000, 500), sensors=[sensor((), [back(*S_NEAR)], [back(*S_RED)])]), 0, 726_493, 0, 1, 1)
    l = [(9000, 64, 0), (7272, 64, 0), (9000, 72, 0), (9000, 64, 8), (9000, 64, 4)]; v('5', ask(AVERAGE, *(shot(20_000, q, marks=k) for q, *k in l), sensors=[sensor([63, 2072], [REFLECT], [REFLECT], (0, 1, 1))]), 0, 761_006, 0, 5, 2)
    v('6', ask(MEANS, (2, 1), (1, 1)), 0, 200_000, 0, 2, 2, 2); v('6 a = 10', ask(MEANS, (2, 1), (1, 1), a=10), 0, 2, 0, 2, 2, 2); v('7', ask(MEANS, (M, 1), (3, 1)), 0, 500_000, 0, 2, 1, 2); v('7 below 0 once', ask(MEANS, (-1, 1), (3, 1)), 0, 0, 0, 2, 2, 2)
    v('7 below 0', ask(MEANS, (3, -1)), 0, M, 3, 1, 1, 1); v('7 both 0', ask(MEANS, (0, 0)), 0, M, 4, 1, 1, 1); v('7 zero', ask(MEANS, (0, 0), zero=1), 0, 0, 4, 1, 1, 1); v('7 none', ask(MEANS), 0, M, 1, 0, 0, 0); v('7 no p', ask(MEANS, (M, 1)), 0, M, 2, 1, 0, 1)
    v('7 masks', ask(MEANS, shot(3, 1, marks=(32, 0)), shot(9, 1, marks=(16, 0)), shot(9, 1, marks=(0, 1)), sensors=[sensor([31, 65_535])]), 0, 500_000, 0, 3, 1, 1)
    v('8', ask(KERNEL, (3, 1)), 0, 244_919, 0, 1, 1); v('8 a = 10', ask(KERNEL, (1, 0), (2, 1), a=10), 0, 4, 0, 2, 2); l = [(1, 4), (2, 1), (3, 1)]; v('9', ask(KERNEL, *l), 0, 244_919, 0, 3, 3)
    v('9 the median itself', ask(KERNEL, (2, 1)), 0, 110_656, 0, 1, 1); v('9 zero', ask(KERNEL, (1, 1), (2, 2)), 0, 0, 0, 2, 2); v('9 no index', ask(KERNEL, (M, 1)), 0, M, 2, 1, 0); v('9 none', ask(KERNEL), 0, M, 1, 0, 0)
    v('9 reflect', ask(KERNEL, shot(20_000, 9000, marks=[0]), sensors=[sensor([24], [REFLECT, forth(*O_NEAR)], [REFLECT, forth(*O_RED)])]), 0, 547_469, 0, 1, 1)
    q = (80, 160, 80, 160); c('10', cell((0, 8, q)), 0, 13, 0, 1, 8)
    for x in (M, 32_701): c(f'10 upper right {x}', cell((0, 8, (80, 160, 80, x))), 0, 11, 0, 1, 8); c(f'10 upper right {x}, none', cell((0, 8, (80, 160, 80, x)), leave=0), 0, M, 2, 0, 0)
    c('10 the corner', cell((0, 8, (80, M, M, M)), right=0, up=0, leave=0), 0, 10, 0, 1, 8); c('10 all M', cell((0, 8, (M,) * 4)), 0, M, 2, 0, 0); c('10 day 31', cell((31, 8, q)), 0, M, 1, 0, 0)
    two = [(0, 8, (10, M, 10, M)), (8, 8, (20, 40, 20, 40))]; c('11', cell(*two, right=500_000_000, up=0, a=8), 0, 20, 0, 2, 16); c('11 none', cell(*two, right=500_000_000, up=0, a=8, leave=0), 0, 30, 0, 1, 8)
    c('12', cell((0, 8, (12,) * 4), (8, 8, (11,) * 4)), 0, 1, 0, 2, 16)
    for k, w in ((dict(mean=0), (50, 0, 1, 4)), ({}, (13, 0, 1, 4)), (dict(least=5), (M, 3, 1, 4))): c(f'13 {k}', cell((27, 8, q), days=1, **k), 0, *w)
    A = A0; D1, D2 = [(13, 0, 2, 4, 10 ** 6)] * 2, [(20, 0, 1, 1, 10 ** 6)] * 2
    d('17', dated((3, 1), TWO, [(A + k, (10, 20)) for k in (0, 364, 365, 728)]), *told((2017, 2017, 2018, 2018), D1 + D2)); d('17 day 729', dated((3, 1), TWO, [(A + 729, (10, 20))]), 18); d('17 day -1', dated((3, 1), TWO, [(A - 1, (10, 20))]), 20)
    d('18', dated((3, 1), TWO, [(A, (M, 20))]), *told((2017,), [(20, 0, 1, 1, 250_000)])); d('18 none', dated((3, 1), TWO, [(A, (M, M))]), *told((2017,), [(M, 3, 0, 0, 0)]))
    d('18 no field', dated((3, 1), [(2017, (M, 6)), TWO[1]], [(A, (10, 20))]), *told((2017,), [(M, 2, 0, 0, M)], heads=((3, 0, 0, 0, 0), (0, 1, 1, 250_000, 1)))); d('18 least', dated((3, 1), TWO, [(A, (M, 20))], least=250_001), *told((2017,), [(M, 4, 1, 1, 250_000)]))
    d('19', dated((1, 1), [(2017, (8, 8))], [(A, (5, 4))], b=10), *told((2017,), [(0, 0, 2, 2, 10 ** 6)], W=2, heads=((0, 2, 2, 10 ** 6, 2),)))
    b0 = [forth(0, 0, 1)]; v('two faults, window', ask(MIDDLE, w=one(1, 0), sensors=[sensor((), b0)]), WINDOW); v('two faults, sensor', ask(MIDDLE, (1, 1, -1), sensors=[sensor((), b0)]), SENSOR); v('two faults, time', ask(MIDDLE, shot((1, 150), 1, -1)), TIME)
    v('two faults, quality', ask(MIDDLE, shot((1, 150), 1, marks=[65_536]), sensors=[sensor([1])]), QUALITY); v('two faults, value', ask(MIDDLE, shot((1, 150), 1, 99 * DAY), a=0), VALUE)
    c('two faults, place', cell((0, 9, q), up=G + 1), PLACE); c('two faults, image', cell((0, 8, (10 ** 7,) * 4), (7, 8, q)), IMAGE); c('two faults, value', cell((0, 8, (10 ** 7, 1, 1, 1)), least=0), NUMBER)

def hand_overs():
    """Hand-overs that no other answer by hand shows. Each answer is worked out beside it, and none is that of model.py."""
    global group; group = 'hand-overs'; one_ = lambda x: (x,) * 4
    # P is 3/2 over two images and Q is 1 over one of them: (1/2) / (5/2).
    v('q is missing in one', ask(MEANS, (1, M), (2, 1)), 0, 200_000, 0, 2, 2, 1)
    v('the mean of p alone is below 0', ask(MEANS, (-1, 3)), 0, M, 3, 1, 1, 1)
    # 5 is above the limit 4 and its q stays: P = 3, Q = (3 + 1) / 2.
    v('a band outside its limits, means', ask(MEANS, (5, 3), (3, 1), sensors=[sensor(lim=(0, 4, 1))]), 0, 200_000, 0, 2, 1, 2)
    # The second sensor has its own line for q, 2 / 2, for p, 2 / 2, and its own limit.
    v('the line of q of sensor 2', ask(MIDDLE, (3, 2, 0, 2), sensors=[PLAIN, sensor(q=[forth(1, 0, 2)])]), 0, 500_000, 0, 1, 1)
    v('the line of p of sensor 2', ask(MIDDLE, (2, 1, 0, 2), sensors=[PLAIN, sensor(p=[forth(1, 0, 2)])]), 0, 0, 0, 1, 1)
    v('the limits of sensor 2', ask(MIDDLE, (5, 1, 0, 2), sensors=[PLAIN, sensor(lim=(0, 4, 1))]), 0, M, 2, 1, 0)
    # 5 / 10 + 1 = 3/2 is above 1, and 1/2 behind the first line is not.
    v('the limits behind the last line', ask(MIDDLE, (5, 1), sensors=[sensor(p=[forth(1, 0, 10), forth(1, 1, 1)], lim=(0, 1, 1))]), 0, M, 2, 1, 0)
    v('an index above 1', ask(MIDDLE, (3, -1), below=1), 0, 2_000_000, 0, 1, 1); v('an index below -1', ask(AVERAGE, (-1, 3), below=1), 0, -2_000_000, 0, 1, 1)
    c('start, mean, 5 days: 40 / 8', cell((0, 5, one_(40))), 0, 5, 0, 1, 5); c('start, total, 4 days', cell((0, 4, one_(40)), mean=0), 0, 40, 0, 1, 4)
    c('start, an image that began before the window', cell((0, 8, one_(80)), w=one(4, 31)), 0, M, 1, 0, 0); c('a number at lo', cell((0, 8, one_(0))), 0, 0, 0, 1, 8); c('a number at hi', cell((0, 8, one_(80)), hi=80), 0, 10, 0, 1, 8)
    c('days, mean, beside an image without a number: 40 / 4', cell((0, 4, one_(40)), (4, 4, one_(M)), days=1), 0, 10, 0, 1, 4)
    # 2017 stands behind 2018, with both pixels: (3 10 + 20) / 4 = 12.5.
    field, all_ = (0, 1, 1, 250_000, 1), (0, 2, 4, 10 ** 6, 4)
    d('the maps are in no order', dated((3, 1), [(2018, (6, 8)), (2017, (8, 8)), (2019, (6, 8))], [(A0, (10, 20)), (A0 + 365, (10, 20))]), *told((2017, 2018), [(13, 0, 2, 4, 10 ** 6), (20, 0, 1, 1, 10 ** 6)], heads=(field, all_, field)))

def each_step():
    """For each step and each limit of the rule an answer by hand in which it shows. None is that of model.py."""
    global group; group = 'each step'; ok = (0, 500_000, 0, 1, 1); far = [3, 0, 84_005]
    # Windows. (3, 1) is 1/2, (2, 1) is 1/3 and (1, 1) is 0. 1 January 2000 is day 10,957, 1 January 2017 day 17,167 and 1 July 2017 day 17,348.
    on = lambda w, *l, **k: ask(AVERAGE, *((*x, n * DAY) for x, n in l), w=w, **k); A, B, Z = (3, 1), (2, 1), (1, 1); none = (M, 1, 0, 0)
    v('February and March 2000', on([1, 2000, 2, 2, 0, 0], (A, 10_987), (B, 10_988), (A, 11_016), (Z, 11_017), (A, 11_047), (B, 11_048)), 0, 416_667, 0, 2, 2, 250_000, 0, 2, 2)
    v('December 2016 and January', on([1, 2016, 12, 2, 0, 0], (Z, 17_135), (A, 17_136), (B, 17_166), (Z, 17_167), (A, 17_197), (B, 17_198)), 0, 416_667, 0, 2, 2, 250_000, 0, 2, 2)
    v('the year from July 2017', on([2, 2017, 0, 0, 0, 0], (Z, 17_347), (A, 17_348), (B, 17_712), (Z, 17_713)), 0, 416_667, 0, 2, 2)
    l = (A, 5), (B, 11), (Z, 16)
    for end, w in enumerate(((500_000, 0, 1, 1, 500_000, 0, 1, 1, *none), (500_000, 0, 1, 1, 416_667, 0, 2, 2, 166_667, 0, 2, 2), (500_000, 0, 1, 1))): v(f'steps of 5 with 7 days, end {end}', on(steps(0, 10, 5, 7, end), *l), 0, *w)
    v('a window that ends with the last day', on(steps(0, 7, 5, 7, 2), *l), 0, 500_000, 0, 1, 1); v('from is to', on(steps(5, 5, 1, 1, 1), *l), 0, *ok[1:]); v('steps of 366', on(steps(0, 366, 366, 366, 2), *l), 0, 166_667 + 111_111, 0, 3, 3)
    for w, no in ((one(0, 84_005), 0), (one(0, 84_006), WINDOW), (steps(0, 0, 9, 5), 0), ([1, 2199, 11, 1, 0, 0], 0), ([1, 2199, 12, 1, 0, 0], WINDOW), ([1, 2199, 10, 2, 0, 0], 0), ([1, 2199, 11, 2, 0, 0], WINDOW), ([1, 2199, 12, 0, 0, 0], SIZE), ([1, 1970, 1, 1, 0, 0], 0), ([1, 1969, 12, 1, 0, 0], WINDOW), ([1, 2200, 1, 0, 0, 0], WINDOW), ([1, 2000, 0, 1, 0, 0], WINDOW), ([1, 2000, 12, 1, 0, 0], 0), ([1, 2000, 13, 1, 0, 0], WINDOW),
                  ([1, 2000, 1, -1, 0, 0], SIZE), ([1, 2000, 1, 1001, 0, 0], SIZE), ([2, 1969, 0, 0, 0, 0], WINDOW), ([2, 1970, 0, 0, 0, 0], 0), ([2, 2198, 0, 0, 0, 0], 0), ([2, 2199, 0, 0, 0, 0], WINDOW), (steps(-1, 5, 9, 5), WINDOW), (steps(0, 5, 9, 5), 0), (steps(5, 4, 9, 5), WINDOW), (steps(0, 5, 0, 5), WINDOW), (steps(0, 5, 367, 5), WINDOW), (steps(0, 5, 9, 0), WINDOW),
                  (steps(0, 5, 9, 367), WINDOW), (steps(84_000, 84_005, 9, 5), 0), (steps(84_000, 84_006, 9, 5), WINDOW), (steps(84_000, 84_005, 9, 6, 1), WINDOW), (steps(84_000, 84_005, 9, 5, 1), 0), (steps(84_006, 84_006, 9, 5), WINDOW), ([4, 0, 5, 5, 5, 0], NOTHING), ([4, 0, 5, 0, 0, 0], NOTHING), ([-1, 0, 5, 0, 0, 0], NOTHING), (steps(0, 5, 9, 5, 3), NOTHING), (steps(0, 5, 9, 5, -1), NOTHING),
                  ([0, 0, 5, 1, 0, 0], NOTHING), ([0, 0, 5, 0, 1, 0], NOTHING), ([0, 0, 5, 0, 0, 1], NOTHING), ([2, 2000, 1, 0, 0, 0], NOTHING), ([2, 2000, 0, 1, 0, 0], NOTHING), ([1, 2000, 1, 1, 1, 0], NOTHING), ([1, 2000, 1, 1, 0, 1], NOTHING)):
        l = [0, *none * (2 if w == [1, 2199, 10, 2, 0, 0] else 1)]; v(f'windows {w}', ask(MIDDLE, w=w), *([no] if no else l)); c(f'windows {w}', cell(w=w), *([no] if no else l))
    for w in ([1, 2000, 1, 1, 0, 0], [2, 2000, 0, 0, 0, 0], steps(9, 12, 5, 5)):
        for z, no in ((-721, 1), (-720, 0), (840, 0), (841, 1)): v(f'windows {w}, zone {z}', ask(MIDDLE, w=w, zone=z), *([ZONE] if no else [0, *none]))
    v('1,000 months', ask(MIDDLE, w=[1, 1970, 1, 1000, 0, 0]), 0, *none * 1000); v('1,000 steps', ask(MIDDLE, w=steps(0, 999, 1, 1, 1)), 0, *none * 1000); v('1,001 steps', ask(MIDDLE, w=steps(0, 1000, 1, 1)), SIZE)
    # Values. 2 / 2 and 2 / 0 are more than 1, 0 / 2 has no index, and b divides.
    v('b = 2', ask(MIDDLE, A, b=2), 0, 250_000, 0, 1, 1); v('b = 2, means', ask(MEANS, A, b=2), 0, 250_000, 0, 1, 1, 1); v('b = 2, kernel: 122,459.3', ask(KERNEL, A, b=2), 0, 122_459, 0, 1, 1)
    v('p below 0', ask(MIDDLE, (-1, 3)), 0, M, 2, 1, 0); v('q below 0', ask(MIDDLE, (3, -1)), 0, M, 2, 1, 0); v('no p', ask(MIDDLE, (0, 1)), 0, -10 ** 6, 0, 1, 1); v('no q', ask(MIDDLE, (1, 0)), 0, 10 ** 6, 0, 1, 1); v('no p, means', ask(MEANS, (0, 1)), 0, -10 ** 6, 0, 1, 1, 1); v('no q, means', ask(MEANS, (1, 0)), 0, 10 ** 6, 0, 1, 1, 1)
    v('q is missing at all times', ask(MEANS, (1, M)), 0, M, 2, 1, 1, 0); v('p below 0, means, use', ask(MEANS, (-1, 3), below=1), 0, -2 * 10 ** 6, 0, 1, 1, 1); v('q below 0, means, use', ask(MEANS, (3, -1), below=1), 0, 2 * 10 ** 6, 0, 1, 1, 1); v('1 and -1, means', ask(MEANS, (1, -1), below=1), 0, M, 4, 1, 1, 1); v('1 and -1', ask(MIDDLE, (1, -1), below=1), 0, M, 2, 1, 0)
    v('1 and -1, zero', ask(MIDDLE, (1, -1), below=1, zero=1), 0, 0, 0, 1, 1); v('e = 149', ask(MIDDLE, shot((3, 149), (1, 149))), *ok); v('lo is hi', ask(MIDDLE, (4, 4), sensors=[sensor(lim=(4, 4, 1))]), 0, 0, 0, 1, 1); v('slopes of 10^9', ask(MIDDLE, A, sensors=[sensor([], [forth(G, 0, G)], [back(G, 0, G)])]), *ok); v('shifts of 10^12', ask(MIDDLE, A, sensors=[sensor([], [forth(1, T12, 1), forth(1, -T12, 1)], [back(1, T12, 1), back(1, -T12, 1)])]), *ok)
    v('10^16', ask(MIDDLE, (T16, T16)), 0, 0, 0, 1, 1); v('scale 10^9 / 10^9', ask(MIDDLE, (1, 0), a=G, b=G), 0, 1, 0, 1, 1); v('scale 1 / 10^9', ask(MIDDLE, (1, 0), a=1, b=G), 0, 0, 0, 1, 1)
    # Cells of 80 or 40 for 8 days, so 10 or 5 a day.
    q = one_ = (80,) * 4; five = (40,) * 4; on = lambda *l, **k: cell(*l, **k)
    c('b = 2', on((0, 8, q), b=2), 0, 5, 0, 1, 8); c('a = 3', on((0, 8, q), a=3), 0, 30, 0, 1, 8); c('total', on((0, 8, q), mean=0), 0, 80, 0, 1, 8)
    c('days, over both ends: 20 and 15', on((0, 8, q), (8, 8, five), w=one(6, 11), days=1, mean=0), 0, 35, 0, 2, 5); c('start, over both ends', on((0, 8, q), (8, 8, five), w=one(6, 11), mean=0), 0, 40, 0, 1, 8); c('days, that end on the first day', on((0, 8, q), w=one(8, 11), days=1), 0, M, 1, 0, 0); c('days, that begin on the last', on((8, 8, q), w=one(0, 8), days=1), 0, M, 1, 0, 0)
    c('start, on the last day', on((8, 8, q), w=one(0, 8)), 0, M, 1, 0, 0); c('days, no number', on((0, 8, (M,) * 4), days=1), 0, M, 2, 0, 0); c('days, one is enough', on((0, 5, five), days=1, least=5), 0, 8, 0, 1, 5); c('days, one is too few', on((0, 5, five), days=1, least=6), 0, M, 3, 1, 5); c('start, least has no effect', on((0, 5, five), least=366), 0, 5, 0, 1, 5); c('days, one day', on((0, 1, (7,) * 4), days=1, least=1), 0, 7, 0, 1, 1); c('days, least 366', on((0, 8, q), days=1, least=366), 0, M, 3, 1, 8)
    c('lo is hi', on((0, 8, q), lo=80, hi=80), 0, 10, 0, 1, 8); c('numbers of 10^6', on((0, 8, (10 ** 6,) * 4), hi=10 ** 6), 0, 125_000, 0, 1, 8); c('numbers of -10^6', on((0, 8, (-10 ** 6,) * 4), lo=-10 ** 6), 0, -125_000, 0, 1, 8); c('10^6 + 1', on((0, 8, (80, 80, 80, 10 ** 6 + 1))), NUMBER); c('-10^6 - 1', on((0, 8, (80, 80, 80, -10 ** 6 - 1))), NUMBER)
    c('1,000 images', on(*((i, 1, five) for i in range(1000)), w=one(0, 5), days=1), 0, 40, 0, 5, 5); c('1,001 images', on(*((i, 1, five) for i in range(1001))), SIZE); c('least 367', on((0, 8, q), least=367), LEAST); c('scale 10^9 / 10^9', on((0, 8, q), a=G, b=G), 0, 10, 0, 1, 8); c('the last day', on((84_005, 8, q)), 0, M, 1, 0, 0)
    # Class maps: weights 3 and 1 with 10 and 20 give 50 / 4. The last number of an image is a share of the weight of the group.
    f = lambda w=(3, 1), s=(10, 20), maps=TWO, shots=None, **k: dated(w, maps, shots or [(A0, s)], **k); t = lambda *x, **k: told((2017,), [x], **k); full = (13, 0, 2, 4, 10 ** 6)
    d('a = 2', f(a=2), *t(25, *full[1:])); d('b = 10', f(b=10), *t(1, *full[1:])); d('a = b = 10^9', f(a=G, b=G), *t(*full)); d('b = 10^12', f(b=T12), *t(0, *full[1:])); d('b = 10^12 + 1', f(b=T12 + 1), 17); d('a = 10^9 + 1', f(a=G + 1), 17); d('b = 0', f(b=0), 17)
    d('an area of 3', f(unit=(3, 1)), *t(*full, heads=((0, 2, 4, 10 ** 6, 12), (0, 1, 1, 250_000, 3)))); d('an area of 3 / 2', f(unit=(3, 2)), *t(*full, heads=((0, 2, 4, 10 ** 6, 6), (0, 1, 1, 250_000, 2)))); d('an area of 1 / 10^12', f(unit=(1, T12)), *t(*full, heads=((0, 2, 4, 10 ** 6, 0), (0, 1, 1, 250_000, 0)))); d('unit, b = 10^12 + 1', f(unit=(1, T12 + 1)), 19)
    d('both on a limit', f(lo=10, hi=20), *t(*full)); d('one below lo', f(lo=11, hi=20), *t(20, 0, 1, 1, 250_000)); d('one above hi', f(lo=10, hi=19), *t(10, 0, 1, 3, 750_000)); d('lo is hi', f(lo=20, hi=20), *t(20, 0, 1, 1, 250_000)); d('no value', f(lo=1, hi=2), *t(M, 3, 0, 0, 0)); d('lo is above hi', f(lo=2, hi=1), 14); d('lo is too low', f(lo=-T13 - 1), 14); d('hi is too high', f(hi=T13 + 1), 14); d('lo is too high', f(lo=T13 + 1, hi=T13 + 1), 14); d('hi is too low', f(lo=-T13 - 1, hi=-T13 - 1), 14)
    d('least is met', f(s=(M, 20), least=250_000), *t(20, 0, 1, 1, 250_000)); d('least is 1', f(least=10 ** 6), *t(*full)); d('least is 1 and one is missing', f(s=(10, M), least=10 ** 6), *t(M, 4, 1, 3, 750_000)); d('least below 0', f(least=-1), 16)
    d('weights of 10^12', f((T12, T12)), *t(15, 0, 2, 2 * T12, 10 ** 6, W=2 * T12, heads=((0, 2, 2 * T12, 10 ** 6, 2 * T12), (0, 1, T12, 500_000, T12)))); d('a weight of 10^12 + 1', f((T12 + 1, 1)), 12); d('values of 10^13', f(s=(T13, T13)), *t(T13, *full[1:])); d('values of -10^13', f(s=(-T13, -T13)), *t(-T13, *full[1:]))
    for x, no in ((-1, 1), (0, 0), (255, 0), (256, 1)):
        m = [(2017, (x, 9)), (2018, (9, 9))]; h = ((0, 1, 3, 750_000, 3), (0, 0, 0, 0, 0)); d(f'class {x}', f(maps=m, lists=((x,),)), *([13] if no else t(10, 0, 1, 3, 10 ** 6, heads=h))); d(f'class {x} in a list alone', f(lists=((8, x),)), *([13] if no else t(*full, heads=((0, 2, 4, 10 ** 6, 4), (0, 1, 1, 250_000, 1))))); d(f'class {x} in a map alone', f(maps=m, lists=((9,),)), *([13] if no else t(20, 0, 1, 1, 10 ** 6, heads=((0, 1, 1, 250_000, 1), (0, 2, 4, 10 ** 6, 4)))))
    # `all` has also the pixel without a class, and a group of classes has it not.
    d('all, and the fields', f(maps=[(2017, (M, 8))], lists=(None, (8,))), 0, 2017, 2, 4, 3, 2, 4, 10 ** 6, 4, 1, 1, 250_000, 1, *full, 20, 0, 1, 1, 10 ** 6); d('no pixel', f((), (), maps=[(2017, ())]), 0, 2017, 0, 0, 0, 0, 0, M, 0, M, 1, 0, 0, M); d('no image', dated((3, 1), TWO, []), *told((), []))
    # Sizes: a file that has its first 16 numbers alone is refused by 11 when a size is outside its limits, and else by 2.
    head = lambda C=1, n=1, g=1, I=1: [5, A0, 364, 3, C, 1, 1, 1, n, g, I, 0, 1, 0, 1, 1]
    for k, no in ((dict(n=-1), 11), (dict(n=0), 2), (dict(n=10 ** 7), 2), (dict(n=10 ** 7 + 1), 11), (dict(C=0), 11), (dict(C=1000), 2), (dict(C=1001), 11), (dict(C=100, n=10 ** 7), 2), (dict(C=101, n=10 ** 7), 11), (dict(g=0), 11), (dict(g=300), 2), (dict(g=301), 11), (dict(I=-1), 11), (dict(I=0), 2), (dict(I=1000), 2), (dict(I=1001), 11), (dict(I=100, n=10 ** 7), 2), (dict(I=101, n=10 ** 7), 11)): d(f'the first numbers with {k}', head(**k), no)
    d('15 numbers', head()[:-1], 1); [d(f'a list of {k}', head() + [k], no) for k, no in ((-2, 11), (-1, 2), (0, 11), (1, 2), (256, 2), (257, 11))]; d('a list of 256 classes', f(lists=([8] * 256,)), *t(*full)); d('a list is short by one', f(lists=((8, 9),))[:-1], 2)
    # 31 December 2199 is the last day.
    d('the first day', dated((3, 1), [(1970, (8, 8))], [(0, (10, 20))], A=0, length=366), *told((1970,), [full], heads=((0, 2, 4, 10 ** 6, 4),))); d('the last day', dated((3, 1), [(2199, (8, 8))], [(84_005, (10, 20))], A=84_005, length=1), *told((2199,), [full], heads=((0, 2, 4, 10 ** 6, 4),))); d('the year 1969', f(maps=[(1969, (8, 8)), *TWO]), 20); d('the year 2200', f(maps=[(2200, (8, 8)), *TWO]), 20); d('length 367', f(length=367), 20); d('length 0', f(length=0), 20)

def ends_values():
    global group; group = 'ends, values'; g = lambda *l, **k: ask(MIDDLE, *l, **k); ok = (0, 500_000, 0, 1, 1); s = lambda **k: g((3, 1), sensors=[sensor(**k)])
    for x, w in ((-1, WINDOW), (0, None), (84_004, None), (84_005, None), (84_006, WINDOW)): v(f'from {x}', g((3, 1, max(0, min(x, 84_005)) * DAY), w=one(x, max(x, min(x + 1, 84_005)))), *([w] if w else (0, M, 1, 0, 0) if x == 84_005 else ok))
    v('from after to', g(w=one(1, 0)), WINDOW); v('an empty window', g((3, 1), w=one(0, 0)), 0, M, 1, 0, 0)
    for x, w in ((-721, 1), (-720, 0), (-719, 0), (839, 0), (840, 0), (841, 1)): v(f'zone {x}', g((3, 1, 2 * DAY), w=one(0, 9), zone=x), *([ZONE] if w else ok))
    # An image counts for a window from its first moment on, and its last moment is behind it. Each limit stands alone.
    for z in (0, 330, -330):
        for t, inside in ((2 * DAY - z * 60_000 - 1, 0), (2 * DAY - z * 60_000, 1), (3 * DAY - z * 60_000 - 1, 1), (3 * DAY - z * 60_000, 0)): v(f'moment {t}, zone {z}', g((3, 1, t), w=one(2, 3), zone=z), *(ok if inside else (0, M, 1, 0, 0)))
    for x, w in ((-1, 1), (0, 0), (1, 0), (10 ** 13 - 1, 0), (10 ** 13, 0), (10 ** 13 + 1, 1)): v(f'time {x}', g((3, 1, x), w=one(0, 1)), *([TIME] if w else ok if x < 2 else (0, M, 1, 0, 0)))
    for n in (0, 1, 2, 8, 9): v(f'{n} sensors', g(sensors=[PLAIN] * n), *([SIZE] if n in (0, 9) else (0, M, 1, 0, 0)))
    for n in (9999, 10_000, 10_001): v(f'{n} images', ask(AVERAGE, *[(3, 1)] * n), *([SIZE] if n > 10_000 else (0, 500_000, 0, n, n)))
    for n in (0, 1, 2, 3, 4, 5): v(f'{n} masks', g(shot(3, 1, marks=[0] * n), sensors=[sensor([1] * n)]), *([SIZE] if n == 5 else ok))
    for n in (0, 1, 2, 3, 4): k = [forth(1, 0, 1)] * n; [v(f'{n} lines of {x}', s(**{x: k}), *([SIZE] if n == 4 else ok)) for x in 'pq']
    for x in (-1, 0, 1, 65_534, 65_535, 65_536):
        bad = x in (-1, 65_536); v(f'mask {x}', g(shot(3, 1, marks=[0]), sensors=[sensor([x])]), *([SENSOR] if bad else ok)); v(f'quality {x}', g(shot(3, 1, marks=[x]), sensors=[sensor([0])]), *([QUALITY] if bad else ok))
    for i, l in enumerate(((0, 1, 2, G - 1, G, G + 1), (-T12 - 1, -T12, -T12 + 1, 0, T12 - 1, T12, T12 + 1), (0, 1, 2, G - 1, G, G + 1))):
        for x, (kind, f), band in itertools.product(l, (('forth', forth), ('back', back)), 'pq'):
            k = [1, 0, 1]; k[i] = x; q = g((3, 1), below=1, sensors=[sensor(**{band: [f(*k)]})]); bad = x in (l[0], l[-1])
            if bad: v(f'{kind} {"mcd"[i]} {x} of {band}', q, SENSOR)
            else: same('values', f'{kind} {"mcd"[i]} {x} of {band}', q)
    for name, lim, bad in (('lo', (-T12 - 1, 9, 1), 1), ('lo', (-T12, 9, 1), 0), ('lo', (T12, T12, 1), 0), ('hi', (0, T12 + 1, 1), 1), ('hi', (0, T12, 1), 0), ('hi', (0, T12 - 1, 1), 0), ('hi', (-T12, -T12, 1), 0), ('hi', (-T12 - 1, -T12 - 1, 1), 1), ('lo', (T12 + 1, T12 + 1, 1), 1), ('under', (0, 9, 0), 1), ('under', (0, 9, 1), 0), ('under', (0, 9 * G, G), 0), ('under', (0, 9 * G, G + 1), 1), ('lo > hi', (1, 0, 1), 1), ('lo = hi', (3, 3, 1), 0)):
        if bad: v(f'limits {name} {lim}', s(lim=lim), SENSOR)
        else: same('values', f'limits {name} {lim}', s(lim=lim))
    # Each limit alone, and a value on a limit stays.
    for p, w in ((29, (M, 2)), (30, (500_000, 0)), (60, (714_286, 0)), (61, (M, 2))): x = (10, 60, 1) if p > 30 else (30, 300, 10); same('values', f'p = {p} beside {x}', g((p, 10), sensors=[sensor(lim=x)]))
    for p, w in ((2, (M, 2, 1, 0)), (3, (500_000, 0, 1, 1)), (6, (714_286, 0, 1, 1)), (7, (M, 2, 1, 0))): v(f'p = {p} from 3/10 to 6/10', g((p, 1), sensors=[sensor(p=[forth(1, 0, 10)], q=[forth(3, 0, 10)] if p < 6 else [forth(3, 0, 10)], lim=(3, 6, 10))]), 0, *((0, 0, 1, 1) if p == 3 else (333_333, 0, 1, 1) if p == 6 else w))
    for x, w in ((0, SENSOR), (1, None), (2, None), (3, SENSOR), (-1, SENSOR)): v(f'sensor {x} of 2', g((3, 1, 0, x), sensors=[PLAIN, PLAIN]), *([w] if w else ok))
    for band in 'pq':
        for x, bad in ((-T16 - 1, 1), (-T16, 0), (T16, 0), (T16 + 1, 1)): z = (x, 1) if band == 'p' else (1, x); v(f'{band} = {x}', ask(MEANS, z), *([VALUE] if bad else model.values(ask(MEANS, z))))
        for e, n in itertools.product((-1, 0, 1, 148, 149, 150), (3, M)):
            z = shot((n, e), 1) if band == 'p' else shot(1, (n, e))
            if e in (-1, 150): v(f'e {e} of {band} {n}', g(z), VALUE)
            else: same('values', f'e {e} of {band} {n}', g(z))
    for k in 'ab':
        for x in (0, 1, 2, G - 1, G, G + 1): q = g((3, 1), **{k: x}); v(f'{k} = {x}', q, *([SCALE] if x in (0, G + 1) else model.values(q)))
    for x in (0, 1, 2, 3, 4, 5): q = ask(x, (3, 1), (2, 1), (5, 1)); v(f'what {x}', q, *([NOTHING] if x in (0, 5) else model.values(q)))
    for i in (8, 9):
        for x in (-1, 0, 1, 2, M): q = g((0, 0), (-1, 3), (5, 1)); q[i] = x; v(f'place {i} is {x}', q, *([NOTHING] if x not in (0, 1) else model.values(q)))
    # A half goes up, and a tie stands alone on each side of 0.
    for p, q, w in ((3, 1, 1), (1, 3, 0), (4, 2, 0), (2, 1, 0)): v(f'half of ({p}, {q})', ask(MEANS, (p, q), a=1), 0, w, 0, 1, 1, 1); v(f'half of ({p}, {q}), index', g((p, q), a=1), 0, w, 0, 1, 1)
    v('a half below 0', g((1, 7), a=2), 0, -1, 0, 1, 1); v('just below a half', g((3 * 10 ** 15 - 1, 10 ** 15), a=1), 0, 0, 0, 1, 1); v('-3/2', g((1, 7), a=2, b=1), 0, -1, 0, 1, 1)
    # Means over different images, and a band below 0 in each place.
    for l in ([(-3, 1), (1, 1)], [(1, -3), (1, 1)], [(-3, -3), (1, 1)], [(-1, 1), (1, 1)], [(1, -1), (1, 1)], [(-1, 1)], [(1, -1)], [(5, -3), (M, 1)]):
        for below, zero, what in itertools.product((0, 1), (0, 1), (1, 2, 3, 4)): same('values', f'{l}, below {below}, zero {zero}, what {what}', ask(what, *l, below=below, zero=zero))
    # Each count of indices up to 6, in orders in which the first, the last or one in between is the middle.
    x = [(9, 1), (1, 9), (3, 1), (1, 1), (2, 1), (5, 4)]
    for n in range(7):
        for r in (x[:n], x[:n][::-1], sorted(x[:n])): [same('values', f'{n} images {r}, what {what}', ask(what, *r)) for what in (1, 2, 3, 4)]
    # The two bands are never changed for one another, and each has its own lines.
    same('values', 'lines of p alone', g((3, 1), sensors=[sensor(p=[forth(7, 1, 2)])])); same('values', 'lines of q alone', g((3, 1), sensors=[sensor(q=[forth(7, 1, 2)])]))
    same('values', 'three lines in order', g((3, 1), sensors=[sensor(p=[forth(2, 1, 1), back(3, 1, 1), forth(1, 5, 7)], q=[back(2, -9, 1), forth(3, 1, 1), forth(1, 1, 2)])]))
    # Each sensor has its own masks, lines and limits, and each image is taken by its own.
    three = [sensor([1]), sensor((), [forth(2, 0, 1)]), sensor((), (), [forth(2, 0, 1)], (0, 4, 1))]
    for by in (1, 2, 3): same('values', f'made by {by}', g(shot(4, 2, 0, by, [2] if by == 1 else []), sensors=three))
    same('values', 'made by all', ask(AVERAGE, *(shot(4, 2, 0, by, [2] if by == 1 else []) for by in (3, 1, 2)), sensors=three))
    for i in range(16): v(f'bit {i} set', g(shot(3, 1, marks=[2 ** i]), sensors=[sensor([2 ** i])]), 0, M, 2, 1, 0); v(f'bit {i} set, others in the mask', g(shot(3, 1, marks=[2 ** i]), sensors=[sensor([65_535 - 2 ** i])]), *ok)
    for i in range(4):
        for x in (1, M): v(f'mark {i} of 4 is {x}', g(shot(3, 1, marks=[x if j == i else 0 for j in range(4)]), sensors=[sensor([1] * 4)]), 0, M, 2, 1, 0)
    v('a missing mark with the mask 0', g(shot(3, 1, marks=[M]), sensors=[sensor([0])]), 0, M, 2, 1, 0)
    # Each window has its own images, and an image of two windows counts in both.
    l = [(k + 2, 1, k * DAY) for k in range(20)]
    for what, end in itertools.product((1, 2, 3, 4), (0, 1, 2)): same('values', f'steps that overlap, what {what}, end {end}', ask(what, *l, w=steps(0, 17, 4, 7, end)))
    for w in ([1, 1970, 1, 3, 0, 0], [2, 1970, 0, 0, 0, 0], [1, 2199, 11, 1, 0, 0]): same('values', f'windows {w}', g(*((k + 2, 1, k * 29 * DAY) for k in range(20)), w=w))
    for n in (0, 1, 1000, 1001): q = g(w=[1, 1970, 1, n, 0, 0]); v(f'{n} months', q, *([SIZE] if n in (0, 1001) else model.values(q))); v(f'{n} months, no sensor', g(w=[1, 1970, 1, n, 0, 0], sensors=[]), SIZE)
    # An empty list of windows is no refusal.
    v('no window', g((3, 1), w=steps(0, 3, 4, 9, 2)), 0)

def ends_kernel():
    global group; group = 'kernel'
    # D^2 beside 64 and 16, where the bounds change. (n - m, n + m) has D = m / n turned round, so (9, -7) has D = 8.
    far = lambda n, m: (n + m, m - n)
    for n, m in ((8, 1), (7999, 1000), (8001, 1000), (4, 1), (3999, 1000), (4001, 1000), (20, 1), (10 ** 6, 1), (11, 2), (6, 1), (5, 2)):
        for a, b in ((G, 1), (10 ** 6, 1), (1, 1), (3, 7)):
            same('values', f'D = {n}/{m}, {a}/{b}', ask(KERNEL, far(n, m), below=1, a=a, b=b))
            for l in ([(1, 1)], [(2, 1)], [far(5, 1)], [far(9, 1)], [far(9, 1), (2, 1), (3, 1)]): same('values', f'D = {n}/{m} beside {l}, {a}/{b}', ask(KERNEL, far(n, m), *l, below=1, a=a, b=b))
    # From 64 on the half sum is below its bound, so a bound on a half is no open one. Beside a D of 0 the other bound is above 0, and the figure is open.
    v('far, scale 1/2', ask(KERNEL, far(9, 1), below=1, a=1, b=2), 0, 0, 0, 1, 1); v('far, scale 5/2', ask(KERNEL, far(9, 1), below=1, a=5, b=2), 0, 2, 0, 1, 1); same('values', '0 and far, scale 1', ask(KERNEL, (1, 1), far(9, 1), below=1, a=1))
    same('values', '0 and far, scale 3', ask(KERNEL, (1, 1), far(9, 1), below=1, a=3)); v('0', ask(KERNEL, (1, 1), a=G), 0, 0, 0, 1, 1)
    # The order is that of the squares: of -0.6, 1/3 and 1/2 and others, the sign of any one changed.
    l = [(1, 4), (2, 1), (3, 1), (5, 4), (9, 1)]
    for n in range(1, 6):
        for turned in range(2 ** n): r = [x if turned >> i & 1 else x[::-1] for i, x in enumerate(l[:n])]; same('values', f'signs {r}', ask(KERNEL, *r))
    # Equal squares with other lower numbers, and with other signs.
    for r in ([(2, 1), (4, 2)], [(2, 1), (1, 2)], [(4, 2), (1, 2), (3, 1)], [(1, 2), (4, 2), (6, 3), (1, 1)], [(3, 1), (1, 3), (6, 2)]): [same('values', f'ties {r}, what {what}', ask(what, *r)) for what in (2, 3, 4)]
    # A half that is closer than 10^-30: tanh x and tanh y with their sum beside 1. Reason 5 is allowed there and nowhere else.
    for a in (1, 2, 9, 10, G - 1, G): same('values', f'two images, scale {a}', ask(KERNEL, (3, 1), (7, 2), a=a)); same('values', f'one image, scale {a}', ask(KERNEL, (3, 1), a=a))

def ends_cells():
    global group; group = 'ends, cells'; q = (80, 160, 40, 320); ok = lambda **k: cell((0, 8, q), **k)
    def ends(name, k, l, no):
        for i, x in enumerate(l): z = ok(**{k: x}); c(f'{name} {x}', z, *([no] if i < 1 or i >= len(l) - 1 else model.cells(z)))
    ends('right', 'right', (-1, 0, 1, G - 1, G, G + 1), PLACE); ends('up', 'up', (-1, 0, 1, G - 1, G, G + 1), PLACE); ends('least', 'least', (0, 1, 2, 365, 366, 367), LEAST); ends('a', 'a', (0, 1, 2, G - 1, G, G + 1), SCALE); ends('b', 'b', (0, 1, 2, G - 1, G, G + 1), SCALE)
    for days in (0, 1):
        for x in (1, 4, 8, 9, 366): same('cells', f'least {x}, days {days}', ok(least=x, days=days))
    for lo, hi, bad in ((-G - 1, 9, 1), (-G, 100, 0), (100, G, 0), (100, G + 1, 1), (G + 1, G + 1, 1), (-G - 1, -G - 1, 1), (81, 80, 1), (80, 80, 0), (G, G, 0), (-G, -G, 0)): z = ok(lo=lo, hi=hi); c(f'limits {lo} {hi}', z, *([NUMBER] if bad else model.cells(z)))
    # A number on a limit is used and one beside it is not, for each cell alone.
    for i, x in itertools.product(range(4), (-10 ** 6 - 1, -10 ** 6, -1, 0, 1, 99, 100, 101, 10 ** 6, 10 ** 6 + 1, M)):
        l = list(q); l[i] = x; out = x is not None and abs(x) > 10 ** 6
        for k in (dict(lo=0, hi=100), dict(lo=-10 ** 6, hi=10 ** 6), dict(lo=1, hi=99, leave=0)): z = cell((0, 8, l), a=G, right=300_000_000, up=600_000_000, **k); c(f'cell {i} is {x}, {k}', z, *([NUMBER] if out else model.cells(z)))
    # The place at each corner, side and inside, with every set of cells that has a number.
    for (r, u), k, leave in itertools.product(((0, 0), (G, 0), (0, G), (G, G), (0, 1), (G, 1), (1, 0), (1, G), (400_000_000, 700_000_000)), range(16), (0, 1)):
        same('cells', f'place {r} {u}, cells {k}, leave {leave}', cell((0, 8, [q[i] if k >> i & 1 else M for i in range(4)]), right=r, up=u, leave=leave, a=1000))
    for x, bad in ((-1, 1), (0, 0), (84_004, 0), (84_005, 0), (84_006, 1)): z = cell((x, 1, q)); c(f'day {x}', z, *([IMAGE] if bad else model.cells(z)))
    for x in range(10): z = cell((0, x, q)); c(f'span {x}', z, *([IMAGE] if x in (0, 9) else model.cells(z)))
    for x in (7, 8, 9): z = cell((0, 8, q), (x, 8, q)); c(f'the next image on day {x}', z, *([IMAGE] if x == 7 else model.cells(z)))
    c('an image before the one in front', cell((8, 8, q), (0, 8, q)), IMAGE); c('the last two overlap', cell((0, 8, q), (8, 8, q), (15, 8, q)), IMAGE)
    # How many days of each image count: at both ends of a window, and in one that is shorter than the image.
    for first, span, f, t, days in itertools.product((9, 10, 11), (1, 2, 8), (8, 10, 11, 12), (12, 13, 19), (0, 1)): same('cells', f'image {first} {span}, window {f} {t}, days {days}', cell((first, span, q), w=one(f, t), days=days, a=1000))
    l = [(8 * i, 8, [20 * i + j if (i + j) % 5 else M for j in range(4)]) for i in range(12)]
    for days, mean, leave, w in itertools.product((0, 1), (0, 1), (0, 1), ([1, 1970, 1, 4, 0, 0], one(5, 77), [2, 1970, 0, 0, 0, 0], steps(0, 90, 15, 20, 2))): same('cells', f'twelve images, {days} {mean} {leave} {w}', cell(*l, w=w, days=days, mean=mean, leave=leave, a=1000))
    for x, w in ((M, 1), (2, NOTHING), (-1, NOTHING)):
        for i in (10, 11, 12): z = ok(); z[i] = x; c(f'place {i} is {x}', z, NOTHING)
    for i in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18): z = ok(); z[i] = M; c(f'place {i} is M', z, NOTHING)
    for i in range(1, len(ok()) + 1): c(f'{i} words fewer', ok()[:-i], NOTHING)
    c('a word more', ok() + [1], NOTHING); c('no image', cell(), 0, M, 1, 0, 0)
    for lo, k in itertools.product((-32_700, 0), range(4)): z = [80, 80, 80, 80]; z[k] = -5; same('cells', f'cell {k} below 0, lo {lo}', cell((0, 8, z), lo=lo, a=1000))
    # Halves on both sides of 0, and one just beside.
    for x in (4, 12, -4, -12, 3, -5): same('cells', f'half of {x}', cell((0, 8, (x,) * 4), lo=-99))

def ends_dates():
    global group; group = 'ends, dates'; A = A0; good = dict(weights=(3, 1), maps=TWO, shots=[(A, (10, 20))]); q = lambda **k: dated(**(good | k))
    def ends(name, k, l, no, make=lambda x: x):
        for i, x in enumerate(l): z = q(**{k: make(x)}); d(f'{name} {x}', z, *([no] if i in (0, len(l) - 1) else model.dates(z)))
    for x in (-1, 0, 1, 84_004, 84_005, 84_006): z = q(A=x, shots=[(max(0, min(x, 84_005)), (10, 20))], maps=[((model.EPOCH + model.datetime.timedelta(max(0, x))).year, (8, 8))]); d(f'A {x}', z, *([20] if x in (-1, 84_006) else model.dates(z)))
    ends('length', 'length', (0, 1, 2, 365, 366, 367), 20); ends('year', 'maps', (1969, 1970, 1971, 2198, 2199, 2200), 20, lambda y: [(y, (6, 8)), (2017, (8, 8))])
    for i in range(3): y = [2017, 2018, 2019]; y[i] = y[i - 1]; d(f'two years are equal, {i}', q(maps=[(x, (8, 8)) for x in y]), 20)
    # Days beside the ends of windows, and windows on both sides of 1 January.
    for A, length in ((A0, 364), (A0, 365), (A0, 366), (17_166, 1), (17_167, 30), (0, 366)):
        first = (model.EPOCH + model.datetime.timedelta(A)).year; ys = [(first + i, (8, 6 + i)) for i in range(5)]
        for x in (0, 1, length - 1, length, length + 1, 2 * length, 2 * length + 1, 3 * length, 3 * length + 1): same('dates', f'day {x} from {A}, length {length}', q(A=A, length=length, maps=ys, shots=[(A + x, (10, 20))]))
    # A leap year has its day 366, 2000 is one and 2100 is none.
    for y in (1970, 1971, 1972, 1999, 2000, 2001, 2099, 2100, 2101, 2199):
        x = (model.datetime.date(y, 12, 31) - model.EPOCH).days
        for k in (0, 1, -1):
            if 0 <= x + k <= 84_005: same('dates', f'day {x + k} at the end of {y}', q(A=x + k, maps=[(z, (z % 9, 8)) for z in (y - 1, y, y + 1) if 1970 <= z <= 2199], shots=[(x + k, (10, 20))]))
    # The map is that of its year wherever it stands, and never that of its place.
    for l in itertools.permutations(((2017, (8, 6)), (2018, (6, 8)), (2019, (8, 8)))): same('dates', f'maps {[y for y, _ in l]}', q(maps=l, shots=[(A0 + k, (10 + k, 20)) for k in (800, 0, 364, 365, 729)]))
    for i in range(3): ds = [A0, A0 + 1, A0 + 2]; ds[i] = A0 - 1; d(f'day {i} before A', q(shots=[(x, (10, 20)) for x in ds]), 20); ds[i] = 84_006; d(f'day {i} behind the last', q(shots=[(x, (10, 20)) for x in ds]), 20); ds[i] = A0 + 729; d(f'day {i} without a map', q(shots=[(x, (10, 20)) for x in ds]), 18)
    # Refusals: each alone, and each with every one behind it.
    faults = {12: lambda k: k.update(weights=(0, 1)), 13: lambda k: k.update(maps=[(2017, (256, 8)), TWO[1]]), 14: lambda k: k.update(lo=1, hi=0), 15: lambda k: k['shots'].append((A0, (T13 + 1, 1))), 16: lambda k: k.update(least=10 ** 6 + 1), 17: lambda k: k.update(a=0), 19: lambda k: k.update(unit=(0, 1)), 20: lambda k: k.update(length=0), 18: lambda k: k['shots'].append((A0 + 800, (1, 1)))}
    order = list(faults)
    for i, x in enumerate(order):
        for y in order[i:]: k = good | {'shots': [(A0, (10, 20))]}; faults[y](k); faults[x](k); d(f'refusals {x} and {y}', dated(**k), x)
    for name, k in (('A', dict(A=-1)), ('length', dict(length=0)), ('year', dict(maps=[(1969, (8, 8)), TWO[1]])), ('two years', dict(maps=[TWO[0]] * 2)), ('day', dict(shots=[(A0 - 1, (1, 1))]))):
        d(f'{name} beside a day without a map', q(**({'shots': [(A0 + 800, (1, 1))]} | (k if name != 'day' else {'shots': [(A0 + 800, (1, 1)), (A0 - 1, (1, 1))]}))), 20); d(f'{name} beside a wrong unit', q(**k, unit=(1, 0)), 19)
    z = q(); d('nothing', [], 1); d('a number too few', z[:-1], 2); d('a number too many', z + [1], 2)
    for i in (0, 3, 7): y = list(z); y[i] += 1; d(f'number {i} is another kind', y, 1)
    d('C = 0', dated((3, 1), [], []), 11); d('C = 1', q(maps=TWO[:1]), *model.dates(q(maps=TWO[:1]))); d('no image', q(shots=[]), *model.dates(q(shots=[])))
    for n in (0, 1, 3): same('dates', f'{n} pixels', dated((1, 2, 3)[:n], [(2017, (8, 9, 10)[:n]), (2018, (6, 8, 8)[:n])], [(A0, (1, 2, 4)[:n]), (A0 + 365, (5, 7, 9)[:n])], lists=((8,), None, (9, 10))))
    # A series whose steps come from the maps: each image is seen with each of three groups.
    same('dates', 'three groups', dated((5, 1, 2), [(2018, (8, 9, M)), (2017, (9, 9, 8)), (2019, (1, 8, 8))], [(A0 + 91 * i, (10 * i, M if i % 3 else 7, 5 - i)) for i in range(12)], lists=((8,), (9, 1), None), lo=-5, hi=90, least=300_000, a=100, b=3, unit=(1, 10)))

def refusals():
    """Two faults in one question: each fault of a name beside each fault of every name behind it."""
    global group; group = 'two faults'; f = lambda x: [forth(*x)]
    names = [(WINDOW, dict(w=one(1, 0)), dict(w=one(-1, 0)), dict(w=[2, 2199, 0, 0, 0, 0]), dict(w=steps(0, 9, 0, 1))), (ZONE, dict(zone=841), dict(zone=-721)), (SIZE, dict(w=[1, 1970, 1, 1001, 0, 0]), dict(n=0), dict(n=9), dict(masks=5), dict(p=[forth(1, 0, 1)] * 4), dict(q=[forth(1, 0, 1)] * 4)),
        (SENSOR, dict(mask=65_536), dict(mask=-1), dict(p=f((0, 0, 1))), dict(q=f((1, T12 + 1, 1))), dict(q=f((1, 0, 0))), dict(lim=(1, 0, 1)), dict(lim=(0, 1, 0)), dict(by=2), dict(by=0)), (TIME, dict(t=-1), dict(t=10 ** 13 + 1)), (QUALITY, dict(mark=65_536), dict(mark=-1)), (VALUE, dict(x=(T16 + 1, 0)), dict(x=(1, 150)), dict(y=(M, -1)), dict(y=(-T16 - 1, 0))), (SCALE, dict(a=0), dict(b=G + 1))]
    def make(what, **k):
        m = k.get('masks', 1); marks = [k.get('mark', 0)] * m; s = sensor([k.get('mask', 1)] * m, k.get('p', []), k.get('q', []), k.get('lim')); n = k.get('n', 1)
        shots = [shot((3, 0), (1, 0), 0, 1, [0] * m if n else [0]), shot(k.get('x', (3, 0)), k.get('y', (1, 0)), k.get('t', 0), k.get('by', 1), marks), shot((3, 0), (1, 0), 0, 1, [0] * m)]
        return ask(what, *shots, sensors=[s] * n, w=k.get('w', one(0, 1)), zone=k.get('zone', 0), a=k.get('a', 1), b=k.get('b', 1))
    for i, (x, *l) in enumerate(names):
        for y, *r in names[i:]:
            for j, (u, z) in enumerate(itertools.product(l, r)):
                if x == y or not u.keys() & z.keys() and not ('n' in u and 'by' in z): v(f'{x} {u}, {y} {z}', make(1 + j % 4, **(z | u)), x)
    # An image with another number of marks than its sensor has masks makes no question, and it is the first of all.
    for x, *l in names:
        for u in l:
            if not u.keys() & {'n', 'masks', 'by', 'mark'}: v(f'uneven, {x} {u}', ask(2, shot(3, 1, marks=[0, 0]), sensors=[sensor([1])], w=u.get('w', one(0, 1)), zone=u.get('zone', 0), a=u.get('a', 1), b=u.get('b', 1)), NOTHING)
    v('uneven beside an image without a sensor', ask(2, (3, 1, 0, 2), shot(3, 1, marks=[0])), NOTHING); v('marks without a sensor', ask(2, shot(3, 1, 0, 2, [0])), SENSOR)
    q = (1, 2, 3, 4); big = [(0, 8, q)]
    cells = [(WINDOW, dict(w=one(1, 0)), dict(w=[1, 1969, 1, 1, 0, 0])), (SIZE, dict(w=[1, 1970, 1, 0, 0, 0]), dict(shots=[(i, 1, q) for i in range(1001)])), (PLACE, dict(right=-1), dict(right=G + 1), dict(up=-1), dict(up=G + 1)), (IMAGE, dict(shots=[(0, 9, q)]), dict(shots=[(0, 0, q)]), dict(shots=[(84_006, 1, q)]), dict(shots=[(0, 8, q), (7, 1, q)])),
        (NUMBER, dict(cell_=10 ** 6 + 1), dict(cell_=-10 ** 6 - 1), dict(lo=1, hi=0), dict(hi=G + 1), dict(lo=-G - 1)), (LEAST, dict(least=0), dict(least=367)), (SCALE, dict(a=0), dict(a=G + 1), dict(b=0), dict(b=G + 1))]
    def made(**k):
        shots = k.pop('shots', big); x = k.pop('cell_', None)
        if x is not None: shots = [*shots[:-1], (*shots[-1][:2], (1, 2, x, 4))]
        return cell(*shots, **k)
    for i, (x, *l) in enumerate(cells):
        for y, *r in cells[i:]:
            for u, z in itertools.product(l, r):
                if x == y or not u.keys() & z.keys(): c(f'{x} {u}, {y} {z}', made(**(z | u)), x)

def many_and_few():
    """Mistakes that show only with many images, sensors or maps, with few known ones, with several images at one time, or with two parts of a rule at once. Each answer is
    worked out beside it, and none is that of model.py."""
    global group; group = 'many and few'; one_ = lambda x: (x,) * 4
    # One index of eleven is there.
    v('one known of eleven', ask(MIDDLE, (3, 1), *[(M, 1)] * 10), 0, 500_000, 0, 11, 1); v('one known of eleven, mean', ask(AVERAGE, (3, 1), *[(M, 1)] * 10), 0, 500_000, 0, 11, 1)
    # 2^53 + 1 is no number of 64 bits. (2^53 + 1) / 10^9 10^5 - 900,719,925,474 = 0.0993, and q is 993 / 10^4.
    v('2^53 + 1', ask(MIDDLE, (2 ** 53 + 1, 993), sensors=[sensor(p=[forth(1, 0, G), forth(10 ** 5, -900_719_925_474, 1)], q=[UNIT4])]), 0, 0, 0, 1, 1)
    v('the line of sensor 8', ask(MIDDLE, (3, 2, 0, 8), sensors=[PLAIN] * 7 + [sensor(q=[forth(1, 0, 2)])]), 0, 500_000, 0, 1, 1)
    # 1/2 and 0 at one time, by two sensors.
    v('two sensors at one time', ask(MIDDLE, (3, 1, 0, 1), (1, 1, 0, 2), sensors=[PLAIN] * 2), 0, 250_000, 0, 2, 2)
    # 33 indices are 0 and 33 are 1/2: the two in the middle are 0 and 1/2. tanh(1/4) / 2 = 0.1224593.
    l = [(1, 1), (3, 1)] * 33; v('the median of 66', ask(MIDDLE, *l), 0, 250_000, 0, 66, 66); v('kernel of 66', ask(KERNEL, *l), 0, 122_459, 0, 66, 66)
    v('the third line of q', ask(MIDDLE, (3, 2), sensors=[sensor(q=[forth(1, 0, 1), forth(1, 0, 1), forth(1, 0, 2)])]), 0, 500_000, 0, 1, 1)
    v('the third line of p', ask(MIDDLE, (6, 1), sensors=[sensor(p=[forth(1, 0, 1), forth(1, 0, 1), forth(1, 0, 2)])]), 0, 500_000, 0, 1, 1)
    # Day 1 of a clock that is 345 minutes ahead begins 345 minutes before day 1 in UTC, and ends 345 minutes before day 2.
    t = DAY - 345 * 60_000; v('a zone of 345 minutes', ask(MIDDLE, (1, 1, t - 1), (3, 1, t), (1, 1, t + DAY), w=one(1, 2), zone=345), 0, 500_000, 0, 1, 1)
    # P = (9 + 4) / 5 and Q = 4 / 4: (8/5) / (18/5) = 4/9.
    v('five images, q is missing in one', ask(MEANS, (9, M), *[(1, 1)] * 4), 0, 444_444, 0, 5, 5, 4)
    # One p of eleven and one q of eleven, in two images: (3 - 1) / (3 + 1). And tanh(1/4) = 0.2449187.
    v('one p and one q of eleven', ask(MEANS, (3, M), (M, 1), *[(M, M)] * 9), 0, 500_000, 0, 11, 1, 1); v('one known of eleven, kernel', ask(KERNEL, (3, 1), *[(M, 1)] * 10), 0, 244_919, 0, 11, 1)
    # The least stored number is a number: (-10^16 - 1) / (-10^16 + 1) is above 1 by 2 / 10^16. And one cell of four is enough with `leave`: 80 in 8 days.
    v('the least stored number', ask(MIDDLE, (-10 ** 16, 1), below=1), 0, 10 ** 6, 0, 1, 1); c('one cell of four', cell((0, 8, (80, M, M, M))), 0, 10, 0, 1, 8)
    # 40 windows of one day, and an image in the last one alone; and 40 images in one window, of which the last one alone is clear.
    v('the last of 40 windows', ask(MIDDLE, (3, 1, 39 * DAY), w=steps(0, 39, 1, 1, 1)), 0, *[M, 1, 0, 0] * 39, 500_000, 0, 1, 1)
    v('the last of 40 is clear', ask(MIDDLE, *[(1, 1, 0, 1, (1,))] * 39, (3, 1, 0, 1, (2,)), sensors=[sensor((1,))]), 0, 500_000, 0, 40, 1)
    c('one known of eleven', cell(*[(8 * k, 8, one_(M)) for k in range(10)], (80, 8, one_(80)), w=one(0, 88), days=1, mean=0), 0, 80, 0, 1, 8)
    c('the last of 40 windows', cell((312, 8, one_(80)), w=steps(0, 319, 8, 8, 1), days=1, mean=0), 0, *[M, 1, 0, 0] * 39, 80, 0, 1, 8)
    # Twenty of 80 and twenty of 0 over 320 days: 20 80 / 320.
    c('the mean of forty', cell(*[(8 * k, 8, one_(80 * (k % 2))) for k in range(40)], w=one(0, 320), days=1), 0, 5, 0, 40, 320)
    # Two of the eight days: 80 2 / 8. All eight days of the window are there, and that is less than nine.
    c('a window inside an image', cell((0, 8, one_(80)), w=one(2, 4), days=1, mean=0), 0, 20, 0, 1, 2); c('least above the days of the window', cell((0, 8, one_(80)), w=one(0, 8), days=1, least=9), 0, M, 3, 1, 8)
    # Window 20 begins on day 17,348 + 7,280, and 1 July 2037 is day 17,348 + 7,305: so it begins on 6 June 2037.
    d('window 20', dated((1,), [(2037, (8,)), (2030, (6,))], [(A0 + 7281, (5,))]), *told((2037,), [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, 1, 1, 10 ** 6, 1), (0, 0, 0, 0, 0))))
    d('map 65', dated((1,), [*((y, (6,)) for y in range(2100, 2164)), (2017, (8,))], [(A0, (5,))]), *told((2017,), [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, 0, 0, 0, 0),) * 64 + ((0, 1, 1, 10 ** 6, 1),)))
    d('two images of one day', dated((3, 1), [(2017, (8, 8))], [(A0, (10, 20)), (A0, (20, 20))]), *told((2017,) * 2, [(13, 0, 2, 4, 10 ** 6), (20, 0, 2, 4, 10 ** 6)], heads=((0, 2, 4, 10 ** 6, 4),)))
    # Forty pixels of weight 1, and the last one alone has a value, or alone has the class.
    d('one pixel known of forty', dated((1,) * 40, [(2017, (8,) * 40)], [(A0, (None,) * 39 + (7,))]), *told((2017,), [(7, 0, 1, 1, 25_000)], W=40, n=40, heads=((0, 40, 40, 10 ** 6, 40),)))
    d('one pixel of the class of forty', dated((1,) * 40, [(2017, (6,) * 39 + (8,))], [(A0, tuple(range(40)))]), *told((2017,), [(39, 0, 1, 1, 10 ** 6)], W=40, n=40, heads=((0, 1, 1, 25_000, 1),)))
    d('the last group of twelve', dated((1,), [(2017, (12,))], [(A0, (5,))], lists=[(k,) for k in range(1, 13)]), *told((2017,), [(M, 2, 0, 0, M)] * 11 + [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, *(0, 0, 0, 0) * 11, 1, 1, 10 ** 6, 1),)))
    d('the last image of forty', dated((1,), [(2017, (8,)), (2018, (6,))], [(A0 + 365, (9,))] * 39 + [(A0, (5,))]), *told((2018,) * 39 + (2017,), [(M, 2, 0, 0, M)] * 39 + [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, 1, 1, 10 ** 6, 1), (0, 0, 0, 0, 0))))
    d('a class that is missing is not 0', dated((3, 1), [(2017, (None, 8))], [(A0, (10, 20))], lists=((0, 8),)), *told((2017,), [(20, 0, 1, 1, 10 ** 6)], heads=((3, 1, 1, 250_000, 1),)))
    # 1 January 2003 is day 12,053: 33 years with 8 leap days, 33 365 + 8.
    d('a window from 1 January', dated((1,), [(2002, (6,)), (2003, (8,))], [(12_053, (5,))], A=12_053), *told((2003,), [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, 0, 0, 0, 0), (0, 1, 1, 10 ** 6, 1))))
    # tanh 1 = 0.76159416 and 86 tanh 1 = 65.4971, near a half and not at it.
    v('kernel near a half', ask(KERNEL, (1, 0), a=86), 0, 65, 0, 1, 1)
    # P = 3 and Q = 3/2: (3/2) / (9/2).
    v('a mean that is no whole number', ask(MEANS, (3, 1), (3, 2)), 0, 333_333, 0, 2, 2, 2)
    # One sensor of two is at fault, and the image is of the other one.
    v('one sensor of two has five masks', ask(MIDDLE, (3, 1), sensors=[PLAIN, sensor([1] * 5)]), SIZE); v('one sensor of two has a mask too large', ask(MIDDLE, (3, 1), sensors=[PLAIN, sensor([65_536])]), SENSOR)
    # The first cell counts for 3/4 1/2 = 3/8, and 8 3/8 = 3. And one list of two is too long.
    c('a value below 1', cell((0, 8, (1, 0, 0, 0)), mean=0, a=8), 0, 3, 0, 1, 8); d('one list of two has 257 classes', dated((1,), [(2017, (8,))], [(A0, (5,))], lists=[(8,), (0,) * 257]), 11)

def by_chance(count, seed):
    """Questions with numbers from small ranges, so that ties, gaps and equal numbers are frequent, and a few with a fault."""
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    def w(): return pick([one(0, r.randint(0, 9)), one(r.randint(0, 5), 9), steps(0, r.randint(0, 20), r.randint(1, 6), r.randint(1, 8), r.randint(0, 2)), [1, 1970, r.randint(1, 3), r.randint(1, 3), 0, 0], [2, 1970, 0, 0, 0, 0]])
    def number(): return pick([M, 0, r.randint(-3, 9), r.randint(1, 9), (r.randint(1, 99), r.randint(0, 5)), r.randint(1, 10 ** 6)])
    def lines(): return [pick([forth, back])(r.randint(1, 4), r.randint(-2, 2), r.randint(1, 4)) for _ in range(pick((0, 0, 0, 1, 2)))]
    for i in range(count):
        k = pick((1, 2, 3)); masks = [[pick((0, 1, 2, 3)) for _ in range(pick((0, 0, 1, 2)))] for _ in range(k)]; s = [sensor(m, lines(), lines(), pick((None, None, (0, 9, 1), (-1, 7, 2)))) for m in masks]; shots = []
        for _ in range(r.randint(0, 9)): by = r.randint(1, k); shots.append(shot(number(), number(), r.randint(0, 12 * DAY), by, [pick((0, 0, 4, 1, M)) for _ in masks[by - 1]]))
        q = ask(r.randint(1, 4), *shots, w=w(), zone=pick((0, 0, 330, -60)), below=r.randint(0, 1), zero=r.randint(0, 1), a=pick((1, 2, 10, 10 ** 6, G)), b=pick((1, 1, 3, 10)), sensors=s); same('values', str(i), q)
        if i % 7 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, G + 1)); same('values', f'{i} with a change', q)
        at = 0; l = []
        for _ in range(r.randint(0, 7)): at += r.randint(0, 4); span = r.randint(1, 8); l.append((at, span, [pick((M, r.randint(-3, 9), r.randint(0, 40))) for _ in range(4)])); at += span
        q = cell(*l, w=w(), right=pick((0, G, r.randint(0, G), 500_000_000)), up=pick((0, G, r.randint(0, G), 500_000_000)), lo=pick((0, -9, 3)), hi=pick((8, 40)), leave=r.randint(0, 1), days=r.randint(0, 1), mean=r.randint(0, 1), least=r.randint(1, 9), a=pick((1, 8, 1000)), b=pick((1, 3))); same('cells', str(i), q)
        if i % 7 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, G + 1)); same('cells', f'{i} with a change', q)
        n = r.randint(0, 5); A = r.randint(0, 80_000); length = r.randint(1, 366); first = (model.EPOCH + model.datetime.timedelta(A)).year; ys = [y for y in range(first, first + 5) if y <= 2199 and (r.random() < .97)]; r.shuffle(ys)
        maps = [(y, [pick((M, 1, 2, 3)) for _ in range(n)]) for y in ys] or [(2000, [1] * n)]; shots = [(A + r.randint(0, 900), [pick((M, r.randint(-5, 9))) for _ in range(n)]) for _ in range(r.randint(0, 5))]
        q = dated([r.randint(1, 5) for _ in range(n)], maps, shots, lists=[pick((None, (1,), (2, 3), (1, 4))) for _ in range(r.randint(1, 3))], A=A, length=length, lo=-4, hi=8, least=pick((0, 300_000)), a=pick((1, 100)), b=pick((1, 3)), unit=(1, pick((1, 3)))); same('dates', str(i), q)
        if i % 7 == 0: q[r.randrange(len(q))] = pick((N, -1, 0, 1, 2, G + 1)); same('dates', f'{i} with a change', q)

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def answers(folder, program, questions, work):
    """The answers of a program: one run for all lines, or one for each file of `dates`."""
    exe = str(pathlib.Path(folder)/f'image_chains_{program}'); file, out = work/'in', work/'out'
    if program != 'dates':
        file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([exe, file, out], check=True, stdout=subprocess.DEVNULL); return out.read_text().split('\n')[:-1]
    got = []
    for q in questions: file.write_bytes(struct.pack(f'<{len(q)}q', *q)); subprocess.run([exe, file, out], check=True, stdout=subprocess.DEVNULL); got.append(' '.join('M' if x == '-' else x for x in out.read_text().split()))
    return got
def fits(want, got):
    """Whether an answer is the one that is wanted. Where a figure is open by 10^-30, M with reason 5 and any whole number with reason 0 are both taken."""
    if model.OPEN not in want: return text(want) == got
    got = got.split(); return len(got) == len(want) and all(g == text([x]) for x, g in zip(want, got) if x is not model.OPEN)
def all_cases(count=1500, seed=1):
    asked.clear(); words(); hand_overs(); each_step(); ends_values(); ends_kernel(); ends_cells(); ends_dates(); refusals(); many_and_few(); by_chance(count, seed); return asked
def main(folder, count=1500, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}
    with tempfile.TemporaryDirectory() as t:
        for program in ('dates', 'values', 'cells'):
            some = [x for x in l if x[0] == program]; got = answers(folder, program, [x[3] for x in some], pathlib.Path(t))
            if len(got) != len(some): print(program, len(got), 'answers to', len(some)); wrong += 1
            for (_, g, name, q, want), a in zip(some, got):
                tally[program, g] = tally.get((program, g), 0) + 1; ours = getattr(model, program)(q)
                if not fits(want, a) or model.OPEN not in [*want, *ours] and text(want) != text(ours):
                    wrong += 1
                    if wrong < 25: print(program, g, name, '\n  ', text(q)[:300], '\n   wanted', [x if x is not model.OPEN else 'open' for x in want][:24], '\n   got', a[:200], '\n   model', ours[:24])
    print('; '.join(f'{p} {g} {n}' for (p, g), n in tally.items())); print(f'{len(l)} questions, {wrong} wrong'); return wrong
def of_model():
    """Whether model.py gives the answers that were worked out by hand. The others are its own, so a mistake in it shows here in an answer by hand alone."""
    for program, g, name, q, want in all_cases(0):
        ours = getattr(model, program)(q)
        if model.OPEN not in [*want, *ours] and text(want) != text(ours): print('WRONG', g, name); return 1
    print('model.py has the answers by hand'); return 0
if __name__ == '__main__': sys.exit(of_model() if sys.argv[1] == 'model' else bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
