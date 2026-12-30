"""The examples of section 3 of rule_10.md and others, with answers worked out from the words of the rule, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all for the program image_chains_2_crop in FOLDER. M is missing. A case has a name, a question and an answer. Only in the group
`by chance` the answer is that of model.py."""
import importlib.util, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
here = pathlib.Path(__file__).resolve().parent
def load(name, path): s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
model = load('crop_model', here / 'model.py')
M = None; G = 10 ** 9; T13, T16 = 10 ** 13, 10 ** 16; DAY = 86_400_000; MILLION = 10 ** 6; asked = []; group = ''
NOTHING, DATES, SIZE, SENSOR, TIME, QUALITY, VALUE, SCALE, CLASS, MARK, REACH, LEAST = 2, 11, *range(13, 23)
def case(name, question, *answer): asked.append((group, name, list(question), list(answer)))

# {1 Questions}  Those of the rule, with some arguments changed. A stored number is n, a fraction with a power of 2 below, M, or (N, e).
def many(l, f): return [len(l), *(v for x in l for v in f(x))]
def stored(s):
    if isinstance(s, tuple): return list(s)
    if s is M: return [M, 0]
    s = F(s); e = s.denominator.bit_length() - 1; assert s.denominator == 1 << e; return [s.numerator, e]
def sensor(masks=(), p=(), q=(), limits=M): return [*many(masks, lambda v: [v]), *many(p, list), *many(q, list), *([0] if limits is M else [1, *limits])]
def at(day, p, q, k=1, bits=(), ms=0): return (day * DAY + ms, k, bits, p, q)                                      # an image, [ms] after midnight
def modis(day, v, g=0, ms=0): return (day * DAY + ms, v, g)
EIGHT, NINE = (8, [F(1, 2), F(1, 4), F(1, 8)]), (9, [F(1, 2), F(3, 8), 0]); TWO = (at(0, 3, 1), at(32, 2, 2)); THREE = (modis(0, 6000), modis(16, 4500), modis(32, 3000, 1))
BASE = dict(A=0, B=32, S=16, L=16, cut=0, before=8, after=8, worst=1, fit=3, pairs=2, below=0, zero=0, a=MILLION, b=1, mark=3, reach=120, none=0, least=3, c=MILLION, d=1, sensors=(sensor(),), images=TWO, seen=THREE, centres=(EIGHT, NINE), leave=())
FIRST = 'A B S L cut before after worst fit pairs below zero a b mark reach none least c d'.split()
def ask(**k):
    assert k.keys() <= BASE.keys(), k.keys() - BASE.keys(); q = BASE | k
    return [*(q[x] for x in FIRST), *many(q['sensors'], list), *many(q['images'], lambda i: [i[0], i[1], *many(i[2], lambda v: [v]), *stored(i[3]), *stored(i[4])]), *many(q['seen'], list), *many(q['centres'], lambda c: [c[0], *many(c[1], stored)]), *many(q['leave'], lambda v: [v])]
OWN, NO, FEW = (0, 10), (2, M), (3, M)                                                                             # way and mark of a first value: its own, without MODIS, without a line
def gives(head, *dates): return [0, *head, *(v for d in dates for v in d)]
def mill(v): return M if v is M else round(F(v) * MILLION)
HALF, ZERO = (500_000, *OWN, 0), (0, *OWN, 0)

def worked():
    """Examples 22 to 26, and the ones beside them."""
    global group; group = 'rule'; day16 = lambda *l: (THREE[0], *l, THREE[2]); quarter = (250_000, 1, 8, 0); same = (8, 0, 1, 15625, 9, 15625, 3)
    case('22', ask(), *gives(same, HALF, quarter, ZERO)); case('22, the other order', ask(centres=(NINE, EIGHT)), *gives((9, 0, 1, 15625, 8, 15625, 3), HALF, quarter, ZERO))
    case('22, 5/16', ask(centres=(EIGHT, (9, [F(1, 2), F(5, 16), 0]))), *gives((9, 0, 2, 3906, 8, 15625, 3), HALF, quarter, ZERO))
    case('23', ask(seen=day16(modis(16, 3000, 1))), *gives((8, 0, 1, 78125, 9, 140625, 3), HALF, (0, 1, 5, 0), ZERO)); low = day16(modis(16, 3000, 2))
    case('23, quality 2', ask(seen=low), *gives(same, HALF, (250_000, 1, 2, 1), ZERO)); case('23, reach 10', ask(seen=low, reach=10), *gives((M, 1, M, M, M, M, 2), HALF, (M, 1, 2, 4), ZERO))
    case('24, no MODIS', ask(seen=day16()), *gives(same, HALF, (250_000, *NO, 1), ZERO)); case('24, three pairs', ask(pairs=3), *gives(same, HALF, (250_000, *FEW, 1), ZERO))
    case('24, one image', ask(images=TWO[:1]), *gives((8, 0, 1, 203_125, 9, 265_625, 3), HALF, (500_000, *FEW, 2), (500_000, *FEW, 2)))
    case('24, one image, none', ask(images=TWO[:1], none=1), *gives((M, 1, M, M, M, M, 1), HALF, (M, *FEW, 5), (M, *FEW, 5)))
    case('25, M', ask(centres=((8, [F(1, 2), M, F(1, 8)]), NINE)), *gives((9, 0, 2, 15625, M, M, 3), HALF, quarter, ZERO)); case('25, left out', ask(centres=((12, EIGHT[1]), NINE), leave=[12]), *gives((9, 0, 2, 15625, M, M, 3), HALF, quarter, ZERO))
    case('25, no centre', ask(centres=()), *gives((M, 2, M, M, M, M, 3), HALF, quarter, ZERO))
    near = lambda v: (v * 2 ** 40 // 10 ** 7, 40); third = dict(B=0, images=(at(0, 2, 1),), least=1); l = ((8, [near(3_333_330)]), (9, [near(3_333_336)]))
    case('26', ask(**third, centres=l), *gives((9, 0, 2, 0, 8, 0, 1), (333_333, *OWN, 0)))
    case('26, the distances', ask(**third, centres=l, c=G, d=1, a=1), *gives((9, 0, 2, 0, 8, 0, 1), (0, *OWN, 0))); case('26, thirds', ask(**third, centres=((8, [0]), (9, [1]))), *gives((8, 0, 1, 111_111, 9, 444_444, 1), (333_333, *OWN, 0)))

# {1 One date}  With the centre 0 alone, the distance is the square of the value. [tenth] is an image with the index i / 10, for i from -10 to 10.
def tenth(i, day=0, ms=0): return at(day, 10 + i, 10 - i, ms=ms)
def alone(images, v, name, *, how=0, **k):
    case(name, ask(**(dict(B=0, least=1, centres=((1, [0]),), images=images, seen=()) | k)), *(gives((1, 0, 1, round(F(v) ** 2 * MILLION), M, M, 1), (round(F(v) * MILLION), *OWN, how)) if v is not M else gives((M, 1, M, M, M, M, 0), (M, *NO, 4))))
def one_date():
    global group; group = 'one date'
    alone([tenth(v) for v in (10, 0, 4, 2, 8)], F(4, 10), 'the third of five'); alone([tenth(v) for v in (2, 10, 4, 8)], F(6, 10), 'the mean of the second and the third of four'); alone([tenth(v) for v in (4, -10)], F(-3, 10), 'two'); alone([tenth(-4)], F(-4, 10), 'one')
    alone([tenth(3, ms=i) for i in range(4999)] + [tenth(7, ms=i) for i in range(5001)], F(7, 10), '10,000 images, and the last makes 0.7 the most'); alone([tenth(3, ms=i) for i in range(5000)] + [tenth(7, ms=i) for i in range(5000)], F(5, 10), '10,000 images, half of each')
    alone([tenth(3)] * 2 + [tenth(7)] * 3, F(7, 10), 'images of one time count each'); alone([at(0, M, 1, ms=i) for i in range(5000)] + [tenth(3)] + [at(0, 1, M, ms=i) for i in range(4999)], F(3, 10), 'one value among 10,000 images')
    # The window of a date: from its first moment up to and without the first of the day behind.
    alone([tenth(3, ms=0)], F(3, 10), 'the first moment'); alone([tenth(3, 15, DAY - 1)], F(3, 10), 'the last moment'); alone([tenth(3, 16)], M, 'one moment late'); alone([tenth(3, 5, -1)], M, 'one moment early', A=5, B=5); alone([tenth(3, 5)], F(3, 10), 'the first moment of day 5', A=5, B=5)
    alone([tenth(3, 0, DAY - 1), tenth(5, 1)], F(3, 10), 'a window of one day', L=1); alone([tenth(3, 365, DAY - 1), tenth(5, 366)], F(3, 10), 'a window of 366 days', L=366)
    # Below 0, and p + q = 0.
    alone([at(0, -1, 3)], M, 'p below 0'); alone([at(0, 3, -1)], M, 'q below 0'); alone([at(0, 3, -1)], 2, 'q below 0 is used', below=1); alone([at(0, -1, 3)], -2, 'p below 0 is used', below=1); alone([at(0, 0, 3)], -1, 'p is 0'); alone([at(0, 3, 0)], 1, 'q is 0')
    alone([at(0, 0, 0)], M, 'both 0'); alone([at(0, 0, 0)], 0, 'both 0, zero', zero=1); alone([at(0, 1, -1)], M, 'the sum is 0', below=1); alone([at(0, 1, -1)], 0, 'the sum is 0, zero', below=1, zero=1); alone([at(0, 1, -1)], M, 'the sum is 0, zero, below is none', zero=1)
    alone([at(0, -1, -3)], F(-1, 2), 'both below 0', below=1); alone([at(0, F(1, 2), F(1, 4))], F(1, 3), 'fractions'); alone([at(0, (1, 149), (3, 149))], F(-1, 2), 'e is 149'); alone([at(0, (T16, 0), (0, 0))], 1, '10^16')
    # Sensors: masks, lines and limits.
    s = lambda **k: dict(sensors=(sensor(**k),)); im = lambda *bits, p=3, q=1: [at(0, p, q, 1, bits)]
    alone(im(4), M, 'a bit of the mask', **s(masks=[4])); alone(im(11), F(1, 2), 'the other bits', **s(masks=[4])); alone(im(M), M, 'no quality number', **s(masks=[4])); alone(im(M), M, 'no quality number and no mask', **s(masks=[0])); alone(im(65_535), F(1, 2), 'all bits and no mask', **s(masks=[0]))
    alone(im(65_535 - 1, 65_535 - 2, 65_535 - 4, 65_535 - 32_768), F(1, 2), 'four masks', **s(masks=[1, 2, 4, 32_768])); alone(im(0, 0, 0, 32_768), M, 'the last of four masks', **s(masks=[1, 2, 4, 32_768]))
    alone(im(q=7), 0, 'p by three lines', **s(p=[(0, 2, 0, 1), (0, 1, 1, 1), (0, 1, 0, 1)])); alone(im(p=7, q=3), 0, 'q by a line', **s(q=[(0, 4, 2, 2)])); alone(im(p=7, q=3), 0, 'p by a line backwards', **s(p=[(1, 2, 1, 1)])); alone(im(p=2, q=1), F(3, 7), 'p by a line backwards with a divisor', **s(p=[(1, 2, 1, 3)])); alone(im(p=6, q=3), F(1, 5), 'p by lines there, back and there', **s(p=[(0, 3, 1, 1), (1, 2, 1, 1), (0, 1, 0, 2)]))
    alone(im(p=3, q=1), F(1, 2), 'on both limits', **s(limits=(2, 6, 2))); alone(im(p=3, q=1), M, 'above the limit', **s(limits=(2, 5, 2))); alone(im(p=3, q=1), M, 'below the limit', **s(limits=(3, 6, 2)))
    alone([at(0, 3, 1, 8, (4,))], F(1, 2), 'the last of eight sensors', sensors=[sensor(masks=[4])] * 7 + [sensor(masks=[3])]); alone([at(0, 3, 1, 1, (4,)), at(0, 1, 1, 2)], 0, 'two sensors, one image masked', sensors=[sensor(masks=[4]), sensor()])
    # Each of these parts of an index a second time: the upper limit, a mask behind the first, a sensor behind the second, and both bands 0 with `below`.
    alone(im(p=3, q=2), F(1, 5), 'p at the upper limit', **s(limits=(0, 3, 1))); alone(im(p=1, q=3), F(-1, 2), 'q at the upper limit', **s(limits=(0, 3, 1))); alone(im(0, 8), M, 'the second of two masks', **s(masks=[4, 8])); alone(im(0, 2, 0), M, 'the second of three masks', **s(masks=[1, 2, 4]))
    alone([at(0, 3, 1, 3, (4,))], M, 'the last of three sensors, masked', sensors=[sensor(masks=[1]), sensor(masks=[2]), sensor(masks=[4])]); alone([at(0, 3, 1, 4, (2,))], F(1, 2), 'the fourth of five sensors', sensors=[sensor(masks=[2])] * 3 + [sensor(masks=[1]), sensor(masks=[2])])
    alone([at(0, 0, 0)], 0, 'both 0, zero, below is used', below=1, zero=1); alone([at(0, -2, 2), tenth(3), tenth(5)], F(3, 10), 'the sum is 0 in one of three images, zero', below=1, zero=1)
    # The scales, and halves.
    def scale(name, p, q, a, b, c, d, v, far, **k): case(name, ask(**(dict(B=0, least=1, centres=((1, [0]),), seen=(), images=[at(0, p, q)], a=a, b=b, c=c, d=d) | k)), *gives((1, 0, 1, far, M, M, 1), (v, *OWN, 0)))
    scale('a half goes up', 3, 1, 1, 1, 2, 1, 1, 1); scale('a half below 0 goes up', 1, 3, 1, 1, 2, 3, 0, 0); scale('one and a half', 3, 1, 3, 1, 6, 1, 2, 2); scale('less one and a half', 1, 3, 3, 1, 10, 1, -1, 3); scale('just below a half', 3, 1, G - 1, G, 2 * G // 2 - 1, G // 2, 0, 0); scale('a million-millionth', 3, 1, G, 1, G, 1, G // 2, G // 4)
    scale('b divides', 3, 1, 1000, 7, 1000, 3, 71, 83)

# {1 Several dates}
def windows():
    """Which images and images of MODIS belong to a date, on dates 0, 16 and 32."""
    global group; group = 'windows'; zero = (1, [0] * 3)
    def three(name, images, v, k=None, seen=(), **more):
        """The own value of each date in tenths, or M, with none copied: so the class is there when all have one."""
        n = sum(x is not M for x in v); far = mill(sum(F(x, 10) ** 2 for x in v if x is not M))
        case(name, ask(**(dict(images=images, seen=seen, centres=[(1, [0] * len(v))], reach=0, least=1) | more)), *gives((1, 0, 1, far, M, M, n) if n else (M, 1, M, M, M, M, 0), *[(mill(F(x, 10)), *OWN, 0) if x is not M else (M, *NO, 4) for x in v]))
    three('each its own', [tenth(1), tenth(2, 16), tenth(3, 32)], (1, 2, 3)); three('any order', [tenth(3, 32), tenth(1), tenth(2, 16)], (1, 2, 3)); three('before the first and behind the last', [tenth(9, 48), tenth(2, 47, DAY - 1)], (M, M, 2)); three('between two windows', [tenth(1, 9), tenth(2, 10)], (1, M, M), L=10)
    three('in two windows', [tenth(1, 15), tenth(3, 17)], (2, 3, M), L=20); three('in all windows', [tenth(5, 40)], (5, 5, 5), L=100)
    three('cut, before B', [tenth(1, 40, -1)], (M, M, 1), B=40, cut=1); three('cut, on day B', [tenth(1, 40)], (M, M, M), B=40, cut=1); three('whole, on day B', [tenth(1, 40)], (M, M, 1), B=40); three('on the last moment of a window', [tenth(1, 31, DAY - 1), tenth(2, 47)], (M, 1, 2), B=47)
    three('cut where the window ends on day B', [tenth(1, 31), tenth(3, 32)], (M, 1, M), cut=1); three('cut, and no day is left', [tenth(1, 32)], (M, M, M), cut=1); three('cut, a long window', [tenth(1, 32)], (1, 1, 1), L=100, cut=1, B=33); three('B just before a fourth date', [tenth(1, 48)], (M, M, M), B=47); three('B on a fourth date', [tenth(1, 48)], (M, M, M, 1), B=48)
    three('A is day 7', [tenth(1, 7), tenth(9, 7, -1), tenth(2, 23)], (1, 2), A=7, B=38)
    # The images of MODIS beside date 16. Two dates with pairs give the line y = x.
    line = [tenth(0), tenth(10, 32)]; ends = (modis(0, 0), modis(32, 10))
    def beside(name, seen, v, mark=8, **k):
        l = [(0, *OWN, 0), (M, *NO, 4) if v is M else (mill(F(v) / 10), 1, mark, 0), (MILLION, *OWN, 0)]; far = MILLION + (0 if v is M else mill((F(v) / 10) ** 2))
        case(name, ask(**(dict(images=line, seen=[*ends, *seen], centres=[zero], reach=0, least=1, mark=0) | k)), *gives((1, 0, 1, far, M, M, 2 if v is M else 3), *l))
    beside('one', [modis(16, 3)], 3); beside('8 days before', [modis(8, 3)], 3); four = dict(before=4, after=4); beside('4 days before', [modis(12, 3)], 3, **four); beside('a moment more than 4 days before', [modis(12, 3, ms=-1)], M, **four); beside('a moment less than 4 days after', [modis(20, 3, ms=-1)], 3, **four); beside('4 days after', [modis(20, 3)], M, **four)
    beside('the last moment', [modis(24, 3, ms=-1)], 3); beside('before 0', [modis(16, 3)], 3, before=0); beside('before 0, a moment early', [modis(16, 3, ms=-1)], M, before=0, L=1); beside('after 0', [modis(16, 3, ms=-1), modis(15, 9, ms=-1)], 6, after=1, before=2)
    # Steps, `before` and `after` of 366 days. The middle date has the values of days 100 and 731, and the last one those of days 731 and 1000.
    far = dict(B=732, S=366, L=366, before=366, after=366, reach=0, least=1, mark=0, images=[tenth(0), tenth(8, 732)], centres=[zero], seen=[modis(100, 0), modis(731, 6, ms=DAY - 1), modis(1000, 10)])
    case('366 days on both sides', ask(**far), *gives((1, 0, 1, 730_000, M, M, 3), ZERO, (300_000, 1, 8, 0), (800_000, *OWN, 0))); case('366 days on both sides, a moment late', ask(**far | dict(seen=[modis(100, 0), modis(732, 8)])), *gives((1, 0, 1, 640_000, M, M, 3), ZERO, (0, 1, 8, 0), (800_000, *OWN, 0)))
    beside('the median of four', [modis(16, v) for v in (1, 9, 2, 5)], F(7, 2)); beside('the median of three', [modis(16, v) for v in (9, 1, 5)], 5); beside('without a value', [modis(16, M, 0)], M); beside('one of three has a value', [modis(16, M), modis(17, 4), modis(18, M)], 4)
    # Qualities: the worst or the median, without those that are missing, and 3 without any.
    for w, name in ((1, 'worst'), (0, 'median')):
        for l, a, b in (((0,), 8, 8), ((1,), 5, 5), ((2,), 2, 2), ((3,), 2, 2), ((M,), 2, 2), ((0, 1), 5, 10), ((1, 2), 2, 10), ((2, 3), 2, 2), ((0, 0, 1), 5, 8), ((0, 1, 1), 5, 5), ((0, 3), 2, 10), ((1, 3), 2, 2), ((0, M), 8, 8), ((1, M, M), 5, 5), ((0, 1, 3), 2, 5), ((0, 0, 3, 3), 2, 10), ((2, M, 0, 0), 2, 8)):
            beside(f'{name} of {l}', [modis(16, 4, g) for g in l], 4, a if w else b, worst=w)
    beside('a quality without a value', [modis(16, 4, 0), modis(16, M, 1)], 4, 5); beside('worst of 9,998, and the last is 1', [modis(16, 4, 0, ms=i) for i in range(9_997)] + [modis(16, 4, 1)], 4, 5); beside('one quality of 9,998', [modis(16, 4, M, ms=i) for i in range(9_997)] + [modis(16, 4, 0)], 4, 8)
    beside('9,998 values, and the last makes 6 the most', [modis(16, 2, ms=i) for i in range(4_998)] + [modis(16, 6, ms=i) for i in range(5_000)], 6); beside('9,998 values, half of each', [modis(16, 2, ms=i) for i in range(4_999)] + [modis(16, 6, ms=i) for i in range(4_999)], 4); beside('one value of 9,998', [modis(16, M, 0, ms=i) for i in range(9_997)] + [modis(16, 7)], 7)

def lines():
    """Which dates make the line, and which dates have a value from it. Dates are days 0, 1, 2, ... with one image and one of MODIS each. [y] in tenths."""
    global group; group = 'line'
    def dates(name, days, want, head=None, **k):
        """A day is (y, x) or (y, x, quality), and what is wanted for it (value in tenths, way, mark, how)."""
        n = len(days); images = [tenth(d[0], i) for i, d in enumerate(days) if d[0] is not M]; seen = [modis(i, d[1], d[2] if len(d) > 2 else 0) for i, d in enumerate(days) if d[1] is not M]
        known = [F(w[0]) / 10 for w in want if w[0] is not M]; far = mill(sum(v * v for v in known)); arguments = dict(B=n - 1, S=1, L=1, before=0, after=1, images=images, seen=seen, centres=[(1, [0] * n)], reach=0, least=1, mark=0) | k
        case(name, ask(**arguments), *gives(head or ((1, 0, 1, far, M, M, len(known)) if len(known) >= arguments['least'] else (M, 1, M, M, M, M, len(known))), *[(mill(F(w[0]) / 10) if w[0] is not M else M, *w[1:]) for w in want]))
    own = lambda v: (v, *OWN, 0); by = lambda v, mark=8: (v, 1, mark, 0); few = (M, *FEW, 4); no = (M, *NO, 4)
    dates('y = 2 x', [(2, 1), (6, 3), (M, 4), (M, 0), (M, -5)], [own(2), own(6), by(8), by(0), by(-10)]); dates('y falls', [(6, 1), (2, 3), (M, 2), (M, 4)], [own(6), own(2), by(4), by(0)]); dates('no way from x to y', [(4, 1), (4, 3), (M, 9)], [own(4), own(4), by(4)])
    # x = 0, 1, 2 with y = 0, 3, 3: the means are 1 and 2, the slope 3 / 2, so y = 1/2 + 3/2 x.
    dates('three pairs on no line', [(0, 0), (3, 1), (3, 2), (M, 3), (M, 0)], [own(0), own(3), own(3), by(5), by(F(1, 2))]); dates('exactly three pairs', [(0, 0), (3, 1), (3, 2), (M, 3)], [own(0), own(3), own(3), by(5)], pairs=3); dates('three of four pairs', [(0, 0), (3, 1), (3, 2), (M, 3)], [own(0), own(3), own(3), few], pairs=4)
    dates('one pair', [(5, 1), (M, 1)], [own(5), few]); dates('no pair', [(M, 1), (M, 2)], [few, few]); dates('all x are one', [(1, 7), (5, 7), (M, 7), (M, 8)], [own(1), own(5), few, few]); dates('a date without MODIS is no pair', [(1, 1), (9, M), (2, 2), (M, 3), (M, M)], [own(1), own(9), own(2), by(3), no])
    dates('below 0', [(-2, -1), (-6, -3), (M, 2)], [own(-2), own(-6), by(4)]); dates('one value of each', [(M, 1), (5, M)], [few, own(5)])
    # `fit to`: a quality that is no worse makes a pair.
    for f in range(4):
        for g in (0, 1, 2, 3, M): dates(f'fit to {f}, quality {g}', [(0, 0), (3, 1, g), (3, 2), (M, 3)], [own(0), own(3), own(3), by(5 if (3 if g is M else g) <= f else F(9, 2))], fit=f)
    two = lambda f, l: ask(B=3, S=1, L=1, before=0, after=1, worst=0, fit=f, mark=0, reach=0, least=1, images=[tenth(0, 0), tenth(3, 1), tenth(3, 2)], seen=[modis(0, 0), *(modis(1, 1, g) for g in l), modis(2, 2), modis(3, 3)], centres=[(1, [0] * 4)])
    for f, l, v in ((1, (1, 2), F(9, 2)), (2, (1, 2), 5), (1, (0, 1), 5), (0, (0, 1), F(9, 2)), (0, (0, 0, 3), 5)): case(f'fit to {f}, the median of {l}', two(f, l), *gives((1, 0, 1, mill(F(18, 100) + (v / F(10)) ** 2), M, M, 4), *[(mill(F(w) / 10), *x, 0) for w, x in ((0, OWN), (3, OWN), (3, OWN), (v, (1, 8)))]))
    # The value of a date that is dropped by its mark is still a pair, and a date takes its own quality.
    dates('each its own mark', [(0, 0), (4, 4), (M, 1, 0), (M, 2, 1), (M, 3, 2), (M, 4, 3), (M, 4, M)], [own(0), own(4), by(1), by(2, 5), by(3, 2), by(4, 2), by(4, 2)])
    # 399 pairs: x is -1 and 1 for 199 dates each and y is 0 there, and on the last one x is 0 and y 1. So the line is flat and stands at 1 / 399.
    n = 199; days = [(0, -1)] * n + [(0, 1)] * n + [(10, 0), (M, 0)]; v = F(10, 399); dates('399 pairs, and the last one alone is not 0', days, [own(0)] * (2 * n) + [own(10), by(v)]); dates('399 pairs are enough', days, [own(0)] * (2 * n) + [own(10), by(v)], pairs=399); dates('399 pairs are too few', days, [own(0)] * (2 * n) + [own(10), few], pairs=400)
    dates('2 pairs of 400 dates', [(1, 1)] + [(M, M)] * 397 + [(3, 3), (M, 5)], [own(1)] + [no] * 397 + [own(3), by(5)]); dates('400 pairs', [(0, i % 2) for i in range(400)], [own(0)] * 400, pairs=400)

def gaps():
    """The full series. Dates are days 0, 1, 2, ..., and only own values, in tenths, so a date without an image is a gap."""
    global group; group = 'gaps'
    def row(name, y, want, step=1, **k):
        """What is wanted for a date: (value in tenths, how)."""
        n = len(y); known = [F(w[0]) / 10 for w in want if w[0] is not M]; far = mill(sum(v * v for v in known)); arguments = dict(B=(n - 1) * step, S=step, L=1, images=[tenth(v, i * step) for i, v in enumerate(y) if v is not M], seen=(), centres=[(1, [0] * n)], least=1) | k
        case(name, ask(**arguments), *gives((1, 0, 1, far, M, M, len(known)) if len(known) >= arguments['least'] else (M, 1, M, M, M, M, len(known)), *[(mill(F(w[0]) / 10) if w[0] is not M else M, *(OWN if y[i] is not M else NO), w[1]) for i, w in enumerate(want)]))
    row('between two', [0, M, M, M, 8], [(0, 0), (2, 1), (4, 1), (6, 1), (8, 0)]); row('down', [6, M, M, 0], [(6, 0), (4, 1), (2, 1), (0, 0)]); row('the nearest on each side', [9, 0, M, 4, 9], [(9, 0), (0, 0), (2, 1), (4, 0), (9, 0)]); row('the nearest on each side, the other way', [0, 9, M, 4, 1], [(0, 0), (9, 0), (F(13, 2), 1), (4, 0), (1, 0)]); row('at the ends', [M, 3, M, 5, M, M], [(3, 3), (3, 0), (4, 1), (5, 0), (5, 2), (5, 2)])
    row('at the ends, none', [M, 3, M, 5, M, M], [(M, 5), (3, 0), (4, 1), (5, 0), (M, 5), (M, 5)], none=1); row('nothing known', [M, M], [(M, 4), (M, 4)]); row('nothing known, none', [M, M], [(M, 4), (M, 4)], none=1)
    # The reach is in days, from the gap to each side, and counts on the day itself.
    row('reach 2', [0, M, M, M, 8], [(0, 0), (0, 2), (4, 1), (8, 3), (8, 0)], reach=2); row('reach 1', [0, M, M, M, 8], [(0, 0), (0, 2), (M, 4), (8, 3), (8, 0)], reach=1); row('reach 0', [0, M, 8], [(0, 0), (M, 4), (8, 0)], reach=0); row('reach 2, none', [0, M, M, M, 8], [(0, 0), (M, 5), (4, 1), (M, 5), (8, 0)], reach=2, none=1)
    row('steps of 16 days', [0, M, 8], [(0, 0), (4, 1), (8, 0)], step=16, reach=16); row('steps of 16 days, reach 15', [0, M, 8], [(0, 0), (M, 4), (8, 0)], step=16, reach=15); row('7 and 14 days', [0, M, M, 9], [(0, 0), (3, 1), (6, 1), (9, 0)], step=7, reach=14); row('7 and 14 days, reach 13', [0, M, M, 9], [(0, 0), (0, 2), (9, 3), (9, 0)], step=7, reach=13)
    # 400 dates: two known ones at the ends, or one alone.
    row('400 dates, the first and the last', [0] + [M] * 398 + [10], [(0, 0)] + [(F(10 * i, 399), 1) for i in range(1, 399)] + [(10, 0)], reach=400); row('398 days are the longest way', [0] + [M] * 398 + [10], [(0, 0)] + [(F(10 * i, 399), 1) for i in range(1, 399)] + [(10, 0)], reach=398)
    row('397 days are too few', [0] + [M] * 398 + [10], [(0, 0), (0, 2)] + [(F(10 * i, 399), 1) for i in range(2, 398)] + [(10, 3), (10, 0)], reach=397)
    for i in (0, 200, 399): row(f'one of 400, number {i}', [M] * i + [6] + [M] * (399 - i), [(6, 3)] * i + [(6, 0)] + [(6, 2)] * (399 - i), reach=400, least=400)
    row('one of 400 with reach 199', [M] * 200 + [6] + [M] * 199, [(M, 4)] + [(6, 3)] * 199 + [(6, 0)] + [(6, 2)] * 199, reach=199, least=399); row('one of 400, none', [M] * 200 + [6] + [M] * 199, [(M, 5)] * 200 + [(6, 0)] + [(M, 5)] * 199, reach=400, none=1); row('one of 400, none, and two are wanted', [M] * 200 + [6] + [M] * 199, [(M, 5)] * 200 + [(6, 0)] + [(M, 5)] * 199, reach=400, none=1, least=2)
    row('each second of 400', [0, M] * 200, [(0, 0), (0, 1)] * 199 + [(0, 0), (0, 2)], least=400); row('as many as wanted', [1, M, 1], [(1, 0), (M, 4), (1, 0)], reach=0, least=2); row('one fewer than wanted', [1, M, 1], [(1, 0), (M, 4), (1, 0)], reach=0, least=3)
    # `mark`: the values with 10, 8, 5 and 2, and one without a mark. A dropped value has its way and mark all the same, and is used for no gap.
    images = [tenth(0, 0), tenth(4, 1)]; seen = [modis(0, 0), modis(1, 4), modis(2, 9), modis(3, 7, 1), modis(4, 6, 2)]
    for m in range(11):
        l = [(9, 8), (7, 5), (6, 2), (M, M)]; v = [9 if m <= 8 else 4, 7 if m <= 5 else 9 if m <= 8 else 4, 6 if m <= 2 else 7 if m <= 5 else 9 if m <= 8 else 4]; v.append(v[2]); how = [0 if m <= 8 else 2, 0 if m <= 5 else 2, 0 if m <= 2 else 2, 2]
        case(f'mark {m}', ask(B=5, S=1, L=1, before=0, after=1, mark=m, images=images, seen=seen, centres=[(1, [0] * 6)]), *gives((1, 0, 1, mill(sum(F(x, 10) ** 2 for x in (0, 4, *v))), M, M, 6), ZERO, (400_000, *OWN, 0), *[(mill(F(x, 10)), 1 if k is not M else 2, k, h) for x, (_, k), h in zip(v, l, how)]))

def centres():
    """Which centre is the nearest. The series is 0 on each of [n] dates, but where it is said."""
    global group; group = 'centres'
    def near(name, l, head, n=1, y=None, **k):
        y = [0] * n if y is None else y; case(name, ask(**(dict(B=len(y) - 1, S=1, L=1, images=[tenth(v, i) for i, v in enumerate(y) if v is not M], seen=(), reach=0, least=1, centres=l) | k)), *gives(head, *[(M, *NO, 4) if v is M else (mill(F(v, 10)), *OWN, 0) for v in y]))
    f = lambda v: mill(F(v) ** 2); q, h = F(1, 4), F(1, 2)
    near('the last of three', [(1, [1]), (2, [h]), (3, [q])], (3, 0, 3, f(q), 2, f(h), 1)); near('the first of three', [(3, [q]), (1, [1]), (2, [h])], (3, 0, 1, f(q), 2, f(h), 1)); near('the middle', [(1, [1]), (3, [-q]), (2, [h])], (3, 0, 2, f(q), 2, f(h), 1)); near('one alone', [(7, [2])], (7, 0, 1, 4 * MILLION, M, M, 1))
    near('as near on both sides', [(5, [q]), (4, [-q])], (5, 0, 1, f(q), 4, f(q), 1)); near('as near, three times', [(5, [1]), (4, [-q]), (6, [q]), (4, [q])], (4, 0, 2, f(q), 6, f(q), 1)); near('the class 0', [(0, [q]), (255, [h])], (0, 0, 1, f(q), 255, f(h), 1)); near('no distance', [(1, [q]), (2, [0])], (2, 0, 2, 0, 1, f(q), 1))
    # The next is the nearest of another class.
    near('two of the class', [(1, [q]), (1, [h]), (2, [1])], (1, 0, 1, f(q), 2, MILLION, 1)); near('all of the class', [(1, [q]), (1, [h]), (1, [1])], (1, 0, 1, f(q), M, M, 1)); near('the next stands before', [(2, [1]), (3, [h]), (1, [h]), (1, [q])], (1, 0, 4, f(q), 3, f(h), 1)); near('the class twice, and the later one is nearer', [(1, [h]), (2, [F(3, 8)]), (1, [q])], (1, 0, 3, f(q), 2, 140_625, 1))
    # What is left out: a class, and a centre without a number on a date with a value.
    near('left out', [(1, [q]), (2, [h]), (3, [1])], (2, 0, 2, f(h), 3, MILLION, 1), leave=[1]); near('two left out', [(1, [q]), (2, [h]), (3, [1])], (3, 0, 3, MILLION, M, M, 1), leave=[2, 1]); near('left out twice', [(1, [q]), (2, [h])], (2, 0, 2, f(h), M, M, 1), leave=[1, 1]); near('all left out', [(1, [q]), (1, [h])], (M, 2, M, M, M, M, 1), leave=[1]); near('another class is left out', [(1, [q]), (2, [h])], (1, 0, 1, f(q), 2, f(h), 1), leave=[3])
    near('the next is left out', [(1, [q]), (2, [h]), (3, [1])], (1, 0, 1, f(q), 3, MILLION, 1), leave=[2]); near('one without a number', [(1, [M]), (2, [h])], (2, 0, 2, f(h), M, M, 1)); near('none has a number', [(1, [M]), (2, [M])], (M, 2, M, M, M, M, 1)); near('no number where there is no value', [(1, [M, q]), (2, [0, h])], (1, 0, 1, f(q), 2, f(h), 1), y=[M, 0]); near('no number where there is a value', [(1, [q, M]), (2, [h, 0])], (2, 0, 2, f(h), M, M, 2), n=2)
    near('only dates with a value count', [(1, [9, q]), (2, [0, h])], (1, 0, 1, f(q), 2, f(h), 1), y=[M, 0]); near('too few dates, and no centre', [], (M, 1, M, M, M, M, 0), y=[M, M]); near('too few dates', [(1, [0, 0])], (M, 1, M, M, M, M, 1), y=[M, 0], least=2); near('enough dates, and no centre', [], (M, 2, M, M, M, M, 1), y=[M, 0])
    near('the sum of squares, not of the ways', [(1, [h, h]), (2, [F(3, 4), 0])], (1, 0, 1, f(h) * 2, 2, 562_500, 2), n=2); near('not the mean', [(1, [1, 0, 0, 0])], (1, 0, 1, MILLION, M, M, 4), n=4); near('from the series, not from 0', [(1, [F(1, 2)]), (2, [0])], (1, 0, 1, 10_000, 2, 160_000, 1), y=[4])
    near('10^16 and less', [(1, [T16]), (2, [T16 - 1])], (2, 0, 2, (T16 - 1) ** 2, 1, T16 ** 2, 1), c=1); near('-10^16', [(1, [-T16])], (1, 0, 1, T16 ** 2, M, M, 1), c=1); near('two near ones with e 149', [(1, [(3, 149)]), (2, [(-2, 149)])], (2, 0, 2, 0, 1, 0, 1))
    # Many of each. 1,000 centres and only the last is near; 256 classes left out and the last is the one that matters; 400 dates and the last alone decides.
    near('the last of 1,000', [(1, [h])] * 999 + [(2, [q])], (2, 0, 1000, f(q), 1, f(h), 1)); near('the last of 1,000 is as near', [(1, [h])] * 999 + [(2, [-h])], (1, 0, 1, f(h), 2, f(h), 1)); near('one of 1,000 has a number', [(1, [M])] * 700 + [(2, [q])] + [(3, [M])] * 299, (2, 0, 701, f(q), M, M, 1)); near('none of 1,000', [(1, [M])] * 1000, (M, 2, M, M, M, M, 1))
    near('256 left out', [(255, [q]), (254, [h])], (M, 2, M, M, M, M, 1), leave=range(256)); near('255 left out', [(3, [q]), (255, [h])], (255, 0, 2, f(h), M, M, 1), leave=range(255)); near('the last of 256 left out', [(9, [q]), (8, [h])], (8, 0, 2, f(h), M, M, 1), leave=[7] * 255 + [9]); near('256 classes', [(i, [F(256 - i, 256)]) for i in range(256)], (255, 0, 256, round(F(MILLION, 65_536)), 254, round(F(4 * MILLION, 65_536)), 1))
    z = [0] * 399; near('400 dates, the last decides', [(1, [*z, 1]), (2, [F(1, 32)] * 400)], (2, 0, 2, 390_625, 1, MILLION, 400), n=400, least=400); near('400 dates, M on the last', [(1, [*z, M]), (2, [F(1, 32)] * 400)], (2, 0, 2, 390_625, M, M, 400), n=400); near('400 dates, M on the first', [(1, [M, *z]), (2, [F(1, 32)] * 400)], (2, 0, 2, 390_625, M, M, 400), n=400)
    near('one of 400 dates', [(1, [M] * 399 + [q]), (2, [0] * 399 + [h])], (1, 0, 1, f(q), 2, f(h), 1), y=[M] * 399 + [0]); near('one of 400 dates is too few', [(1, [M] * 399 + [q])], (M, 1, M, M, M, M, 1), y=[M] * 399 + [0], least=2); near('399 of 400 dates', [(1, [0] * 400)], (1, 0, 1, 0, M, M, 399), y=[M] + z, least=399); near('399 of 400 dates are too few', [(1, [0] * 400)], (M, 1, M, M, M, M, 399), y=[M] + z, least=400)
    # Two rare things together: as near and left out, as near and without a number, of one class and as near.
    near('as near, and the first is left out', [(1, [q]), (2, [q]), (3, [q])], (2, 0, 2, f(q), 3, f(q), 1), leave=[1]); near('as near, and the first has no number', [(1, [M]), (2, [q]), (3, [-q])], (2, 0, 2, f(q), 3, f(q), 1)); near('as near and of one class', [(1, [q]), (1, [-q]), (2, [q])], (1, 0, 1, f(q), 2, f(q), 1)); near('no distance twice', [(4, [0]), (3, [0])], (4, 0, 1, 0, 3, 0, 1)); near('two of the class are the nearest, and the next is left out', [(2, [h]), (1, [q]), (1, [q]), (3, [1])], (1, 0, 2, f(q), 3, MILLION, 1), leave=[2])

def year():
    """The year of the code: 23 dates from 1 July, the last with a window that is cut, and 37 centres. Day i of the year has the value i / 10 on dates 0 to 9, and one image of MODIS each 8 days."""
    global group; group = 'year'; A = 18_444; B = A + 364; n = 23; y = [i if i < 10 and i != 5 else M for i in range(n)]; images = [tenth(v, A + 16 * i + 3) for i, v in enumerate(y) if v is not M]; x = lambda i: 100 * i; seen = [modis(A + 16 * i + s, x(i), 0 if i < 16 else 3) for i in range(n) for s in (-8, 0)]
    v = [F(i, 10) for i in range(16)] + [F(15, 10)] * 7; near = [(i % 12, [F(1, 2)] * n) for i in range(36)] + [(12, [0] * n), (3, [1] * n)]; far = lambda c: mill(sum((a - c) ** 2 for a in v)); how = [(v[i], *(OWN if y[i] is not M else (1, 8)), 0) if i < 16 else (v[i], 1, 2, 2) for i in range(n)]
    case('the year of the code', ask(A=A, B=B, S=16, L=16, cut=1, images=images, seen=seen, centres=near[:36] + near[37:], leave=[12], least=23), *gives((3, 0, 37, far(1), 0, far(F(1, 2)), 23), *[(mill(a), *r) for a, *r in how]))
    case('the year of the code, reach 111', ask(A=A, B=B, S=16, L=16, cut=1, images=images, seen=seen, centres=near, leave=[12], least=23, reach=111), *gives((M, 1, M, M, M, M, 22), *[(mill(a), *r) for a, *r in how[:22]], (M, 1, 2, 4)))
    late = [tenth(5, B, -1), tenth(9, B)]; case('the last window is cut', ask(A=A, B=B, S=16, L=16, cut=1, images=late, seen=(), centres=[(1, [0] * n)], least=1, reach=0), *gives((1, 0, 1, 250_000, M, M, 1), *[(M, *NO, 4)] * 22, HALF)); case('the last window is whole', ask(A=A, B=B, S=16, L=16, images=late, seen=(), centres=[(1, [0] * n)], least=1, reach=0), *gives((1, 0, 1, 490_000, M, M, 1), *[(M, *NO, 4)] * 22, (700_000, *OWN, 0)))

# {1 What is refused}
def ends():
    """Each number at both ends of its range and one beyond."""
    global group; group = 'ends'; empty = dict(images=(), seen=(), centres=(), least=1); none = lambda n: gives((M, 1, M, M, M, M, 0), *[(M, *NO, 4)] * n); small = dict(B=0, least=1, centres=((1, [0]),))
    def put(name, bad, why, q, *want): case(name, q, *([why] if bad else want))
    def dates(name, bad, n, **k): put(name, bad, DATES, ask(**(empty | k)), *(none(n)))
    for v, bad, n in ((-1, 1, 0), (0, 0, 2), (16, 0, 1), (17, 1, 0)): dates(f'A is {v}', bad, n, A=v, B=16)
    dates('A and B are 84,005', 0, 1, A=84_005, B=84_005); dates('B is 84,006', 1, 0, A=84_005, B=84_006); dates('A is 84,006', 1, 0, A=84_006, B=84_006); dates('B is -1', 1, 0, B=-1)
    for k in 'SL':
        for v, bad in ((0, 1), (-1, 1), (1, 0), (366, 0), (367, 1)): dates(f'{k} is {v}', bad, 3 if k == 'L' else 33 if v == 1 else 1, **{k: v})
    for k in ('before', 'after'):
        for v, bad in ((-1, 1), (0, 0), (366, 0), (367, 1)): dates(f'{k} is {v}', bad, 3, **{k: v})
    for n, bad in ((399, 0), (400, 0), (401, 1)): put(f'{n} dates', bad, SIZE, ask(**(empty | dict(B=n - 1, S=1))), *none(n)); put(f'{n} dates and less than a step', bad, SIZE, ask(**(empty | dict(B=2 * n - 1, S=2))), *none(n))
    zero = gives((1, 0, 1, 250_000, M, M, 1), HALF)
    for n, bad in ((9_999, 0), (10_000, 0), (10_001, 1)): put(f'{n} images', bad, SIZE, ask(**small, seen=(), images=[at(0, 3, 1)] * n), *zero); put(f'{n} images of MODIS', bad, SIZE, ask(**small, images=TWO[:1], seen=[modis(0, 5)] * n), *zero)
    for n, bad in ((999, 0), (1000, 0), (1001, 1)): put(f'{n} centres', bad, SIZE, ask(**(small | dict(centres=[(1, [0])] * n)), images=TWO[:1]), *zero)
    for n, bad in ((255, 0), (256, 0), (257, 1)): put(f'{n} left out', bad, SIZE, ask(**small, images=TWO[:1], leave=[9] * n), *zero)
    for n, bad in ((0, 1), (1, 0), (8, 0), (9, 1)): put(f'{n} sensors', bad, SIZE, ask(**small, images=(), seen=(), sensors=[sensor()] * n), *none(1))
    for i in (0, 1, 2):
        for k in (dict(masks=[1] * 5), dict(p=[(0, 1, 0, 1)] * 4), dict(q=[(0, 1, 0, 1)] * 4)): l = [sensor()] * 3; l[i] = sensor(**k); put(f'sensor {i} of 3 has too many {list(k)[0]}', 1, SIZE, ask(**small, images=(), seen=(), sensors=l))
    for n, bad in ((4, 0), (5, 1)): put(f'{n} masks', bad, SIZE, ask(**small, images=[at(0, 3, 1, 1, [0] * n)], seen=(), sensors=[sensor(masks=[1] * n)]), *zero)
    for x in 'pq':
        for n, bad in ((3, 0), (4, 1)): put(f'{n} lines for {x}', bad, SIZE, ask(**small, images=TWO[:1], seen=(), sensors=[sensor(**{x: [(0, 1, 0, 1)] * n})]), *zero)
    T12 = 10 ** 12; nil = ask(**small, images=(), seen=()); of = lambda **k: ask(**small, images=(), seen=(), sensors=[sensor(), sensor(**k)])
    for v, bad in ((-1, 1), (0, 0), (65_535, 0), (65_536, 1)): put(f'a mask {v}', bad, SENSOR, of(masks=[1, v]), *none(1)); put(f'a quality number {v}', bad, QUALITY, ask(**small, seen=(), sensors=[sensor(masks=[0])], images=[at(0, 3, 1, 1, [v])]), *zero)
    for x in 'pq':
        for i, low, high in ((0, 1, G), (1, -T12, T12), (2, 1, G)):
            for v, bad in ((low - 1, 1), (low, 0), (high, 0), (high + 1, 1)): l = [1, 0, 1]; l[i] = v; put(f'line of {x}, number {i} is {v}', bad, SENSOR, of(**{x: [(0, 1, 0, 1), (1, *l)]}), *none(1))
    for l, bad in (((-T12, T12, 1), 0), ((-T12 - 1, 0, 1), 1), ((0, T12 + 1, 1), 1), ((5, 5, G), 0), ((6, 5, 1), 1), ((0, 1, G + 1), 1), ((0, 1, 0), 1), ((T12, T12, 1), 0), ((-T12, -T12, 1), 0)): put(f'limits {l}', bad, SENSOR, of(limits=l), *none(1))
    for k, bad in ((0, 1), (1, 0), (2, 1)): put(f'made by sensor {k}', bad, SENSOR, ask(**small, seen=(), images=[at(0, 3, 1, k)]), *zero)
    for v, bad in ((-1, 1), (0, 0), (T13, 0), (T13 + 1, 1)):
        put(f'an image at {v}', bad, TIME, ask(**small, seen=(), images=[at(0, 3, 1), (v, 1, (), M, M)]), *zero); put(f'an image of MODIS at {v}', bad, TIME, ask(**small, images=TWO[:1], seen=[modis(0, 1), (v, M, M)]), *zero)
    for x in (3, 4):
        for v, bad in ((-T16 - 1, 1), (-T16, 0), (T16, 0), (T16 + 1, 1)): i = [0, 1, (), 0, 0]; i[x] = v; put(f'number {x - 3} of an image is {v}', bad, VALUE, ask(**small, seen=(), images=[at(0, 3, 1), i, i], below=1), *gives((1, 0, 1, MILLION, M, M, 1), ((MILLION if x == 3 else -MILLION), *OWN, 0)))
        for v, bad in ((-1, 1), (0, 0), (149, 0), (150, 1)):
            for w in (0, M): i = [0, 1, (), 0, 0]; i[x] = (w, v); put(f'e of number {x - 3} of an image is {v}, N is {w}', bad, VALUE, ask(**small, seen=(), images=[at(0, 3, 1), i]), *zero)
    for v, bad in ((-G - 1, 1), (-G, 0), (G, 0), (G + 1, 1)): put(f'MODIS is {v}', bad, VALUE, ask(**small, images=TWO[:1], seen=[modis(0, 1), modis(0, v)]), *zero)
    for v, bad in ((-1, 1), (0, 0), (3, 0), (4, 1)): put(f'the quality is {v}', bad, QUALITY, ask(**small, images=TWO[:1], seen=[modis(0, 1), modis(0, M, v)]), *zero); put(f'fit to is {v}', bad, QUALITY, ask(**small, images=TWO[:1], fit=v), *zero)
    with_ = lambda s: ask(**(small | dict(centres=[(1, [0]), (2, [9]), (1, [s])])), images=TWO[:1]); two = gives((1, 0, 1, 250_000, 2, 72_250_000, 1), HALF)
    for v, bad in ((-T16 - 1, 1), (-T16, 0), (T16, 0), (T16 + 1, 1)): put(f'a centre has {v}', bad, VALUE, with_(v), *two)
    for v, bad in ((-1, 1), (0, 0), (149, 0), (150, 1)):
        for w in (9, M): put(f'e of a centre is {v}, N is {w}', bad, VALUE, with_((w, v)), *(two if w is M or v == 0 else gives((1, 0, 3, 250_000, 2, 72_250_000, 1), HALF)))
    for v, bad in ((-1, 1), (0, 0), (255, 0), (256, 1)): put(f'a class {v}', bad, CLASS, ask(**(small | dict(centres=[(1, [0]), (v, [2])])), images=TWO[:1]), *gives((1, 0, 1, 250_000, v, 2_250_000, 1), HALF)); put(f'{v} is left out', bad, CLASS, ask(**small, images=TWO[:1], leave=[7, v]), *zero)
    for v, bad in ((-1, 1), (0, 0), (10, 0), (11, 1)): put(f'mark is {v}', bad, MARK, ask(**small, images=TWO[:1], mark=v), *zero)
    for v, bad in ((-1, 1), (0, 0), (400, 0), (401, 1)): put(f'reach is {v}', bad, REACH, ask(**small, images=TWO[:1], reach=v), *zero)
    for v, bad in ((1, 1), (2, 0), (400, 0), (401, 1)): put(f'pairs is {v}', bad, LEAST, ask(**small, images=TWO[:1], pairs=v), *zero)
    for v, bad in ((0, 1), (-1, 1), (1, 0), (2, 1)): put(f'least is {v} of 1', bad, LEAST, ask(**(small | dict(least=v)), images=TWO[:1]), *zero)
    first = next(a for g, n, _, a in asked if (g, n) == ('rule', '22'))
    for v, bad in ((3, 0), (4, 1)): put(f'least is {v} of 3', bad, LEAST, ask(least=v), *first)
    for k in 'abcd':
        for v, bad in ((0, 1), (-1, 1), (1, 0), (G, 0), (G + 1, 1)):
            t = dict(a=MILLION, b=1, c=MILLION, d=1) | {k: v}; put(f'{k} is {v}', bad, SCALE, ask(**small, images=[at(0, 1, 0)], **t), *gives((1, 0, 1, max(0, t['c'] // t['d']), M, M, 1), (max(0, t['a'] // t['b']), *OWN, 0)) if not bad else [])
BAD = [(DATES, dict(A=-1), dict(B=84_006, S=366), dict(S=0), dict(L=367), dict(before=-1), dict(after=367)), (SIZE, dict(leave=[1] * 257), dict(sensors=()), dict(sensors=(sensor(masks=[0] * 5),), images=())), (SENSOR, dict(sensors=(sensor(limits=(1, 0, 1)),)), dict(sensors=(sensor(p=[(0, 0, 0, 1)]),))),
    (TIME, dict(image=dict(t=-1))), (QUALITY, dict(image=dict(bits=(65_536,)))), (VALUE, dict(image=dict(p=T16 + 1)), dict(image=dict(q=(M, 150)))), (TIME, dict(seen1=dict(t=T13 + 1))), (VALUE, dict(seen1=dict(v=G + 1)), dict(centre=dict(v=(0, 150)))), (QUALITY, dict(seen1=dict(g=4)), dict(fit=-1)), (CLASS, dict(centre=dict(k=256)), dict(leave=[-1])),
    (MARK, dict(mark=11)), (REACH, dict(reach=401)), (LEAST, dict(pairs=1), dict(least=4)), (SCALE, dict(a=0), dict(b=G + 1), dict(c=0), dict(d=0))]
def faulty(k, bare={}):
    """The question of the rule with the faults of [k]. An image has one quality number, and the sensor one mask."""
    q = dict(sensors=(sensor(masks=[0]),)) | {a: v for a, v in k.items() if a in BASE}; masked = not (q['sensors'] == () or q['sensors'][0] != sensor(masks=[0])); i = dict(t=0, bits=(0,) if masked else (), p=3, q=1) | {a: v for a, v in k.get('image', {}).items() if a != 'bits' or masked}; s = dict(t=0, v=6000, g=0) | k.get('seen1', {}); c = dict(k=8, v=0) | k.get('centre', {})
    if q['sensors'] and q['sensors'][0] == sensor(masks=[0] * 5): i['bits'] = (0,) * 5
    n = 3 if not ({'A', 'B', 'S'} & k.keys()) else 1
    return ask(**({'images': [(0, 1, i['bits'], 3, 1), (i['t'], 1, i['bits'], i['p'], i['q'])], 'seen': [THREE[0], (s['t'], s['v'], s['g'])], 'centres': [(9, [0] * n), (c['k'], [0] * (n - 1) + [c['v']])]} | bare | q))
def refusals():
    """One fault, and two faults: each of a name beside each of every name behind it."""
    global group; group = 'two faults'
    for i, (x, *l) in enumerate(BAD):
        for j, u in enumerate(l):
            case(f'{i} {x} {j}', faulty(u), x)
            for m, (y, *r) in enumerate(BAD[i + 1:], i + 1):
                for k, z in enumerate(r):
                    if set(u) & set(z) - {'image', 'seen1', 'centre'}: continue
                    w = u | z | {p: u[p] | z[p] for p in ('image', 'seen1', 'centre') if p in u and p in z}
                    if x == SENSOR and z.get('image', {}).keys() & {'bits'} or x == SIZE and 'sensors' in u and z.get('image', {}).keys() & {'bits'}: continue
                    case(f'{i} {x} {j}, {m} {y} {k}', faulty(w), x)
    # Each number of each list is looked at: the first, the second and the last of three.
    for i in range(3):
        at_ = lambda l, v: [*l[:i], v, *l[i + 1:]]; im = [at(0, 3, 1)] * 3; se = [modis(0, 1)] * 3; ce = [(1, [0] * 3)] * 3
        for name, k, why in (('time', dict(images=at_(im, (-1, 1, (), 3, 1))), TIME), ('p', dict(images=at_(im, (0, 1, (), T16 + 1, 1))), VALUE), ('q', dict(images=at_(im, (0, 1, (), 3, (0, 150)))), VALUE), ('sensor', dict(images=at_(im, (0, 2, (), 3, 1))), SENSOR), ('time of MODIS', dict(seen=at_(se, (-1, 1, 1))), TIME), ('MODIS', dict(seen=at_(se, (0, G + 1, 1))), VALUE),
                ('quality', dict(seen=at_(se, (0, 1, -1))), QUALITY), ('class', dict(centres=at_(ce, (256, [0] * 3))), CLASS), ('number', dict(centres=at_(ce, (1, at_([0] * 3, T16 + 1)))), VALUE), ('left out', dict(leave=at_([1] * 3, 256)), CLASS)): case(f'{name}, number {i}', ask(**k), why)
    # A centre with another number of numbers is no question, unless the dates are refused.
    case('a centre with two numbers', ask(centres=[EIGHT, (9, [0, 0])]), NOTHING); case('a centre with four numbers', ask(centres=[EIGHT, (9, [0] * 4)]), NOTHING); case('a centre with no number', ask(centres=[(9, []), EIGHT]), NOTHING); case('a centre with two numbers, and the dates are refused', ask(centres=[EIGHT, (9, [0, 0])], S=0), DATES); case('a centre with two numbers, and too many images', ask(centres=[(9, [0, 0])], leave=[1] * 257), NOTHING)
    case('an image with a quality number too many', ask(images=[at(0, 3, 1, 1, (0,))]), NOTHING); case('an image with a quality number too few', ask(sensors=[sensor(masks=[1])]), NOTHING); case('a quality number too many, and the dates are refused', ask(images=[at(0, 3, 1, 1, (0,))], S=0), NOTHING); case('a quality number too many, and no such sensor', ask(images=[at(0, 3, 1, 2, (0,))]), SENSOR); case('a quality number too many, and the sensor 0', ask(images=[at(0, 3, 1, 0, (0,))]), SENSOR)
def forms():
    """Words that make no question."""
    global group; group = 'no question'; case('nothing', [], NOTHING); q = ask(sensors=[sensor(masks=[1], p=[(0, 1, 0, 1)], q=[(1, 1, 0, 1)], limits=(-9, 9, 1))], images=[at(0, 3, 1, 1, (0,))], seen=THREE[:1], centres=[EIGHT], leave=[12]); good = [0, 8, 0, 1, 203_125, M, M, 3, *HALF, 500_000, 2, M, 2, 500_000, 2, M, 2]; case('all lists', q, *good)
    for i in range(len(q)): case(f'cut before {i}', q[:i], NOTHING)
    for w in (0, M, 7): case(f'{w} more', q + [w], NOTHING)
    s = 20; may = {s + i for i in (21, 22, 24, 28, 29, 33, 35, 37)}  # the quality number, the two numbers of the image, MODIS and its quality, and the numbers of the centre
    for i in range(len(q)):
        if i not in may: case(f'word {i} is M', q[:i] + [M] + q[i + 1:], NOTHING)
    for i in (4, 7, 10, 11, 16, s + 4, s + 9, s + 13):
        for v in (-1, 2): case(f'word {i} is {v}', q[:i] + [v] + q[i + 1:], NOTHING)
    lists = {'sensors': s, 'masks': s + 1, 'lines of p': s + 3, 'lines of q': s + 8, 'images': s + 17, 'MODIS': s + 26, 'centres': s + 30, 'left out': len(q) - 2}
    for name, i in lists.items():
        for v in (-1, q[i] - 1, q[i] + 1, 10 ** 30): case(f'{name}, {v} are said', q[:i] + [v] + q[i + 1:], NOTHING)

def together():
    """Two arguments that have nothing to do with each other, and lists of each length up to one that no other example has. By hand: the index of [half] is 1 / 2 and the centre has 0, so D is 1 / 4."""
    global group; group = 'together'; one = dict(B=0, least=1, centres=[(1, [0])], seen=()); half = [at(0, 3, 1)]; quarter = MILLION // 4
    def single(name, images, v, far=None, **k): case(name, ask(**one | dict(images=images) | k), *(gives((1, 0, 1, far, M, M, 1), (v, *OWN, 0)) if v is not M else gives((M, 1, M, M, M, M, 0), (M, *NO, 4))))
    for reach in (0, 1, 23, 37, 100, 120, 400): single(f'a number below 0 is not used, reach {reach}', [at(0, 3, -1)], M, reach=reach)
    for fit in range(4): single(f'both 0 and `zero`, fit to {fit}', [at(0, 0, 0)], 0, 0, zero=1, fit=fit)
    for a in range(1, 41): single(f'a is {a}', half, (a + 1) // 2, quarter, a=a)  # a / 2, and a half goes up
    for mark in range(11):
        for reach in (0, 120, 399, 400): single(f'mark {mark} and reach {reach}', half, 500_000, quarter, mark=mark, reach=reach)
    for before in (0, 1, 366):
        for after in (0, 1, 366): single(f'before {before} and after {after}', half, 500_000, quarter, before=before, after=after)
    for length in range(1, 101): single(f'whole, {length} days, and the image on the last', [at(length - 1, 3, 1)], 500_000, quarter, L=length, cut=0)
    for day in (1, 999, 2_222, 18_444, 84_005): single(f'A is day {day}', [at(day, 3, 1)], 500_000, quarter, A=day, B=day)
    # n classes that are left out: 1 is not among them, or is the last of them, or the last is no class.
    for n in range(1, 257):
        single(f'{n} left out', half, 500_000, quarter, leave=[2] * n); case(f'{n} left out, and the last is the class', ask(**one | dict(images=half, leave=[2] * (n - 1) + [1])), *gives((M, 2, M, M, M, M, 1), HALF)); case(f'{n} left out, and the last is 256', ask(**one | dict(images=half, leave=[2] * (n - 1) + [256])), CLASS)
    # n images of one date, and n images of MODIS beside the second of three dates, which has no image of its own.
    for n in range(1, 101):
        single(f'{n} images', half * n, 500_000, quarter)
        case(f'{n} images of MODIS', ask(B=2, S=1, L=1, before=0, after=1, images=[tenth(0, 0), tenth(2, 2)], seen=[modis(0, 0), *[modis(1, 1)] * n, modis(2, 2)], centres=[(1, [0] * 3)], least=1), *gives((1, 0, 1, 50_000, M, M, 3), (0, *OWN, 0), (100_000, 1, 8, 0), (200_000, *OWN, 0)))
    # n dates with x = 0, 1, 0, 1, ... and y = x / 10, and one more with x = 3 and the quality 1: by the line it has 3 / 10 and the mark 5.
    for n in range(2, 41):
        for fit in range(4):
            y = [i % 2 for i in range(n)]; q = ask(B=n, S=1, L=1, before=0, after=1, fit=fit, pairs=n, mark=0, images=[tenth(v, i) for i, v in enumerate(y)], seen=[*(modis(i, v) for i, v in enumerate(y)), modis(n, 3, 1)], centres=[(1, [0] * (n + 1))], least=1)
            case(f'{n} pairs, all wanted, fit to {fit}', q, *gives((1, 0, 1, mill(F(sum(y) + 9, 100)), M, M, n + 1), *((v * 100_000, *OWN, 0) for v in y), (300_000, 1, 5, 0)))

def by_chance(count, seed):
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    for i in range(count):
        n = pick((1, 2, 3, 3, 4, 6)); s = pick((8, 16, 16, 20)); A = pick((0, 0, 7)); B = A + (n - 1) * s + r.randrange(s); hard = i % 4 == 0; st = lambda: pick((M, -1, *range(8), (r.randint(1, 10 ** 6), r.randint(0, 40))))
        images = [((A + r.randrange(B - A + 20)) * DAY + r.randrange(DAY), 1, (pick((0, 0, 0, 1, 2, M)),) if hard else (), st(), st()) for _ in range(r.randrange(2 * n + 2))]; seen = [((A + r.randrange(B - A + 12)) * DAY, pick((M, r.randrange(-3, 9), r.randint(-3000, 9000))), pick((M, 0, 0, 1, 2, 3))) for _ in range(r.randrange(3 * n + 2))]
        number = lambda: pick((M,) + ((r.randrange(-3, 9), 3),) * 5 + ((r.randint(-10 ** 9, 10 ** 9), 30),) * 2); l = [(r.randrange(1, 5), [number() for _ in range(n)]) for _ in range(r.randrange(6))]
        k = dict(A=A, B=B, S=s, L=pick((8, 16, 30)), cut=r.randrange(2), before=pick((0, 8, 20)), after=pick((0, 8, 20)), worst=r.randrange(2), fit=r.randrange(4), pairs=pick((2, 2, 3)), below=r.randrange(2), zero=r.randrange(2), mark=pick((0, 3, 3, 6, 9)), reach=pick((10, 16, 40, 120)), none=r.randrange(2), least=r.randint(1, n), images=images, seen=seen, centres=l,
            leave=[r.randrange(1, 5) for _ in range(pick((0, 0, 1)))], a=pick((MILLION, r.randint(1, G))), b=pick((1, r.randint(1, 1000))), c=pick((MILLION, r.randint(1, G))), sensors=(sensor(masks=[1], p=[(r.randrange(2), r.randint(1, 9), r.randint(-9, 9), r.randint(1, 9))], limits=pick((M, (-5, 50, 7)))),) if hard else (sensor(),))
        q = ask(**k)
        if i % 9 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, G + 1, 11_000))
        case(f'{i}', q, *model.crop(q))

def text(q): return ' '.join('M' if v is M else str(v) for v in q)
def answers(folder, questions, work, limit=600):
    """The lines that the program gives. It has ten minutes."""
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'image_chains_2_crop'), file, out], check=True, stdout=subprocess.DEVNULL, timeout=limit); return out.read_text().splitlines()
def hand(): asked.clear(); worked(); one_date(); windows(); lines(); gaps(); centres(); year(); ends(); refusals(); forms(); together()
def by_hand():
    """For native/every_change.py: all answers but those of model.py."""
    hand(); return [(q, a) for _, _, q, a in asked]
def all_cases(count, seed): hand(); by_chance(count, seed); return asked
def main(folder, count=3000, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}; met = {}
    if len({(g, n) for g, n, _, _ in l}) != len(l): print('two examples have one name:', [x for x in {(g, n) for g, n, _, _ in l} if sum(x == (g, n) for g, n, _, _ in l) > 1][:5]); wrong += 1
    with tempfile.TemporaryDirectory() as t: got = answers(folder, [x[2] for x in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1; ours = model.crop(q)
        if g == 'by chance': k = ('refused' if len(ours) < 2 else ours[2] if ours[2] else 'class and next' if ours[5] is not M else 'class'); met[k] = met.get(k, 0) + 1
        if text(want) != a or want != ours:
            wrong += 1
            if wrong < 25: print(g, '|', name, '\n  ', text(q)[:200], '\n   wanted', want[:24], 'got', a[:140], 'model', ours[:24])
    if count >= 2000 and not all(met.get(k, 0) >= 20 for k in ('refused', 1, 2, 'class', 'class and next')): print('too few of a kind by chance:', met); wrong += 1
    print('crop: ' + ', '.join(f'{n} {g}' for g, n in tally.items()) + f'; {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
