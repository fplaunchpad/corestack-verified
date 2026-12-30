"""The examples of section 4 of rule_10.md and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of
model.py. examples.py FOLDER [COUNT SEED] runs them all for the program image_chains_2_slopes in FOLDER. M is missing. A case has a name, a question and an answer. Where the
answer was not worked out by hand, [same] takes that of model.py: these are the groups `close` and `by chance`."""
import importlib.util, pathlib, random, sys, tempfile
from fractions import Fraction as F
here = pathlib.Path(__file__).resolve().parent
def load(name, path): s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
model = load('slopes_model', here / 'model.py')
M = None; G = 10 ** 9; DAY = 86_400_000; T13 = 10 ** 13; asked = []; group = ''
NOTHING, ZONE, SIZE, TIME, VALUE, LABEL, YEAR, HEIGHT, LATITUDE, GRID, LIMIT = 2, 12, 13, 14, 15, 27, 30, 31, 32, 33, 34
def case(name, question, *answer): asked.append((group, name, list(question), list(answer)))
def same(name, question): case(name, question, *model.answer(list(question)))

# {1 Questions}  The heights are west, east, south, north and then the cell itself, as in the table of the rule. In a line the cell itself comes first.
def slope(west=0, east=0, south=0, north=0, own=0, f=0, per=1200, degree=111_195_052, top=1, under=3): return [1, own, west, east, south, north, f, per, degree, top, under]
def five(west=0, east=0, south=0, north=0, own=0, f=0, **k): return slope(west, east, south, north, own, f, **({'per': 1, 'degree': 2500, 'top': 1, 'under': 1} | k))      # s is 5 m, and the limit 1
Y = 2020; JULY = 18_444                                                                                  # 1 July 2020 is this day, and 30 June 2021 day 18,808
NOON = JULY * DAY + DAY // 2
def image(green=M, t=NOON, share=0, qa=0, b3=0, b4=M, b8=M):
    """With [green] in millionths the bands 8 and 4 are 1,000,000 + green and 1,000,000 - green."""
    return [t, share, qa, b3, *((10 ** 6 - green, 10 ** 6 + green) if green is not M else (b4, b8))]
STEEP, FLAT, OPEN = (0, 107), (0, 106), (M, 107)
def label(start=5, scenes=(), h=FLAT, y=Y, zone=0, cloud=40, first=None, **k): return [2, *(first or slope(*h, **k))[1:], start, y, zone, cloud, len(scenes), *(v for s in scenes for v in s)]

# {1 By hand}
def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'of the rule'
    for h, n in ((106, 0), (107, 1), (-107, 1)): case(f'20, {h}', slope(0, h), 0, n, 0)
    for h, n in (((0, 53), 0), ((0, 54), 1), ((0, 0, 106), 0), ((0, 0, 107), 1)): case(f'20, 60 degrees, {h}', slope(*h, f=60 * G), 0, n, 0)
    case('20, on the limit', five(0, 3, 0, 4), 0, 1, 0); case('20, below it', five(0, 3, 0, 3), 0, 0, 0)
    case('20, no south', slope(0, 200, M, 0), 0, M, 0); case('20, no own height', slope(0, 200, own=M), 0, M, 0)
    case('21', slope(0, 103, 0, 22, f=10_372_916_667), 0, 0, 0); case('21, the label', label(5, [image(200_000)], (0, 103, 0, 22), f=10_372_916_667), 0, 0, 0, -10 ** 6, 200_000, 5, 0, 1, -1, 1, 50_000, 0, M)
    case('21, no slope', label(5, [image(149_999)], OPEN), 0, M, 0, -10 ** 6, 149_999, 7, 2, 3, M, 2, -1, 0, M); case('21, no green', label(5, [], STEEP), 0, 1, 0, M, M, 6, 1, 2, 0, 0, M, 3, M)
    case('21, no label', label(M, [image(149_999)], STEEP), 0, 1, 0, -10 ** 6, 149_999, M, 0, 5, M, 5, M, 5, M)
def worked():
    """Answers that a mistake made in the definition, the second statement, the laws and model.py alike would change."""
    global group; group = 'worked'
    # {2 The slope}  s is 5 m, so x^2 + y^2 = 25 is on the limit 1.
    for h, n in (((3, 0, 4, 0), 1), ((0, 3, 4, 0), 1), ((3, 0, 0, 4), 1), ((0, 5, 0, 0), 1), ((0, 0, 5, 0), 1), ((0, 0, 0, 5), 1), ((5, 0, 0, 0), 1), ((4, 0, 0, 0), 0), ((0, 0, 0, 4), 0), ((0, 0, 0, 0), 0), ((7, 7, 9, 9), 0), ((10, 13, 20, 24), 1), ((10, 13, 20, 23), 0),
                 ((-2, 3, 0, 0), 1), ((-2, 2, 0, 0), 0), ((0, 0, -2, 3), 1), ((0, 4, 0, 4), 1), ((4, 4, 0, 5), 1), ((3, 0, 0, 5), 1), ((5, 5, 5, 0), 1)): case(f'five, {h}', five(*h), 0, n, 0)
    for own in (-1000, 0, 5, 10_000): case(f'own height {own}, flat', five(0, 3, 0, 3, own), 0, 0, 0); case(f'own height {own}, steep', five(0, 3, 0, 4, own), 0, 1, 0)
    for i in range(5): h = [0, 3, 0, 4, 0]; h[i] = M; case(f'height {i} is M', five(*h), 0, M, 0); case(f'height {i} alone is there', five(*[9 if i == j else M for j in range(5)]), 0, M, 0)
    # A height of -1, 0 or -1,000 is a number, though such a number can stand for no height elsewhere. With one 5 m above another the cell is on the limit.
    for v in (-1, 0, -1000):
        for i in range(5): h = [v] * 5; h[i] = v + 5; case(f'all heights are {v}, number {i} is 5 more', five(*h), 0, int(i < 4), 0)
    # At 45 degrees x counts twice, at 60 four times and at 30 four thirds.
    for f, h, n in ((45, (0, 3, 0, 2), 0), (45, (0, 3, 0, 3), 1), (45, (0, 4), 1), (45, (0, 0, 0, 4), 0), (60, (0, 2, 0, 3), 1), (60, (0, 2, 0, 2), 0), (60, (0, 3), 1), (60, (0, 2), 0), (60, (0, 0, 3, 0), 0), (60, (0, 0, 0, 5), 1), (30, (0, 4), 0), (30, (0, 3, 0, 4), 1), (30, (0, 3, 0, 3), 0),
                    (30, (0, 4, 0, 2), 1), (30, (0, 4, 0, 1), 0)):
        for s in (1, -1): case(f'{s * f} degrees, {h}', five(*h, f=s * f * G), 0, n, 0)
    # On the limit at each of them: x^2 is s^2 c, and one mm less of a degree or more turns it over.
    for f, d, x in ((0, 2500, 5), (60, 5000, 5)):
        for s in (1, -1) if f else (1,):
            for e, n in ((-1, 1), (0, 1), (1, 0)): case(f'{s * f} degrees, a degree of {d + e} mm', five(0, x, f=s * f * G, degree=d + e), 0, n, 0)
    for f, top, under in ((45, 2, 1), (30, 4, 3), (0, 1, 1), (60, 4, 1)):
        for s in (1, -1) if f else (1,):
            for e, n in ((-1, 1), (0, 1), (1, 0)): case(f'{s * f} degrees, x = s, limit {top} / {under} and {e}', five(0, 5, f=s * f * G, top=top * 10 ** 8 + e, under=under * 10 ** 8), 0, n, 0)
            # One billionth nearer to the equator the cells are wider, and one farther off narrower. At the equator both are farther off.
            for e, n in ((-1, 1 if f == 0 else 0), (1, 1)):
                if f != 60 or e < 0: case(f'{s * f} degrees and {s * e} billionths, x = s, limit {top} / {under}', five(0, 5, f=s * (f * G + e), top=top, under=under), 0, n, 0)
    # Between them: cos^2 of 20 degrees is 0.88302222155948906..., and of 1 billionth of a degree it is 1 - 3.0461741978671e-22.
    for t, n in ((883_022_221, 0), (883_022_222, 1)): case(f'20 degrees, cos^2 against {t}', five(0, 5, f=20 * G, top=G, under=t), 0, n, 0)
    case('20 degrees from north to south', five(0, 0, 0, 5, f=20 * G), 0, 1, 0); case('20 degrees, y is not wider', five(0, 0, 0, 5, f=20 * G, top=G, under=G - 1), 0, 0, 0)
    case('one billionth of a degree, and a limit just above 1', five(0, 5, f=1, top=G, under=G - 1), 0, 0, 0)
    for f, x, n in ((37, 3, 0), (37, 4, 1), (36, 4, 0), (36, 5, 1)): case(f'{f} degrees, {x}', five(0, x, f=f * G), 0, n, 0)      # s cos 37 is 3.993, and s cos 36 is 4.045
    # What stands for s: cells in a degree, mm, and two cells from one side to the other.
    case('two cells in a degree', five(0, 2, 0, 2, per=2), 0, 1, 0); case('two cells in a degree, below', five(0, 2, 0, 1, per=2), 0, 0, 0); case('ten cells in a degree of 25 m', five(0, 3, 0, 4, per=10, degree=25_000), 0, 1, 0)
    case('the limit 4', five(0, 6, 0, 8, top=4), 0, 1, 0); case('the limit 4, below', five(0, 6, 0, 7, top=4), 0, 0, 0); case('the limit 1/4', five(0, 0, 0, 2, under=4), 0, 0, 0); case('the limit 1/4, above', five(0, 2, 0, 2, under=4), 0, 1, 0)
    # {2 Green}  The largest of the year, of images that are clear and below the share of clouds.
    def green(name, scenes, wet, g, zone=0, cloud=40, y=Y): k = 0 if g is None else 1; case(name, label(7, scenes, zone=zone, cloud=cloud, y=y), 0, 0, 0, wet, g, 7, 0, 0, M, 0, M, 0, M)
    green('no image', [], M, M); green('one image', [image(b3=2, b4=1, b8=3)], -200_000, 500_000); green('the largest of three', [image(b3=2, b4=1, b8=3), image(b3=9, b4=1, b8=9), image(b3=0, b4=5, b8=5)], 0, 800_000)
    green('the largest is below 0', [image(b3=0, b4=3, b8=1), image(b3=0, b4=7, b8=1)], -10 ** 6, -500_000); green('both bands are 0', [image(b3=0, b4=0, b8=0)], 0, 0); green('both 0 are above less', [image(b3=0, b4=0, b8=0), image(b3=0, b4=3, b8=1)], 0, 0)
    for a, b, g in ((2, 1, 333_333), (1, 2, -333_333), (5, 1, 666_667), (1, 5, -666_667), (1_000_001, 999_999, 1), (2_000_001, 1_999_999, 1), (1_999_999, 2_000_001, 0), (2_000_003, 1_999_997, 2), (1_999_997, 2_000_003, -1), (4_000_001, 3_999_999, 0)): green(f'green of {a} and {b}', [image(b3=a, b4=b, b8=a)], 0, g)
    for b4, b8, b3, wet, g in ((M, 3, 1, -500_000, M), (1, M, 1, M, M), (1, 3, M, M, 500_000), (-1, 3, 1, -500_000, M), (1, -3, 1, M, M), (1, 3, -1, M, 500_000), (0, 3, 0, -10 ** 6, 10 ** 6)): green(f'bands {b3} {b4} {b8}', [image(b3=b3, b4=b4, b8=b8)], wet, g)
    good = dict(b3=1, b4=1, b8=3); found, lost = (-500_000, 500_000), (M, M)
    for share, there in ((0, 1), (39, 1), (40, 0), (41, 0), (M, 0)): green(f'a share of clouds of {share}', [image(share=share, **good)], *(found if there else lost))
    green('no share is below 0', [image(**good)], *lost, cloud=0)
    for bit in range(16): green(f'bit {bit} of QA60', [image(qa=2 ** bit, **good)], *(lost if bit in (10, 11) else found)); green(f'all bits but {bit}', [image(qa=65_535 - 2 ** bit, **good)], *lost)
    green('all bits but 10 and 11', [image(qa=65_535 - 3072, **good)], *found); green('both bits', [image(qa=3072, **good)], *lost); green('no QA60', [image(qa=M, **good)], *lost)
    # Three images at different times, in each order: the largest is that of any of them.
    three = [image(t=NOON + d * DAY, b3=0, b4=1, b8=v) for d, v in ((0, 3), (1, 9), (2, 4))]
    for i, j, k in ((0, 1, 2), (2, 1, 0), (1, 0, 2), (0, 2, 1)): green(f'images in the order {i} {j} {k}', [three[i], three[j], three[k]], -10 ** 6, 800_000)
    end = JULY + 364
    for zone in (0, 330, -720, 840):
        for t, there in ((JULY * DAY, 1), (JULY * DAY - 1, 0), (end * DAY - 1, 1), (end * DAY, 0), ((end + 1) * DAY - 1, 0)): green(f'zone {zone}, {t - JULY * DAY} ms after 1 July', [image(t=t - zone * 60_000, **good)], *(found if there else lost), zone=zone)
    leap = 18_078                                                                                         # 1 July 2019; the year has 366 days
    for d, there in ((0, 1), (364, 1), (365, 0), (366, 0), (-1, 0)): green(f'the year of 2019, day {d}', [image(t=(leap + d) * DAY, **good)], *(found if there else lost), y=2019)
    # {2 The label}
    def run(name, start, h, g, *rest): n = {STEEP: 1, FLAT: 0, OPEN: M}[h]; case(f'{name}: start {start}, slope {n}, green {g}', label(start, [image(g, b3=M)] if g is not M else [], h), 0, n, 0, M, g, *rest)
    for g, a, b in ((-10 ** 6, 2, 2), (149_999, 2, 2), (150_000, 1, 2), (299_999, 1, 2), (300_000, 1, 1), (10 ** 6, 1, 1)):
        run('flat', 5, FLAT, g, *((7, 2) if a == 2 else (5, 0)), 1, -1, a, g - 150_000, 0, M); run('steep', 5, STEEP, g, *((7, 3) if b == 2 else (6, 1)), 2, 0, 0, M, b, g - 300_000)
        run('no slope', 5, OPEN, g, *((7, 2) if a == 2 else (5, 0)), 3, M, a, g - 150_000, 0, M)
        for h in (FLAT, STEEP, OPEN):
            run('trees', 6, h, g, *((7, 3) if b == 2 else (6, 0)), 0, M, 0, M, b, g - 300_000); run('shrubs', 7, h, g, 7, 0, 0, M, 0, M, 0, M); run('none', M, h, g, M, 0, 5, M, 5, M, 5, M)
    for v in (0, 1, 4, 8, 255): run('another class', v, STEEP, 0, v, 0, 0, M, 0, M, 0, M)
    run('no green', 5, FLAT, M, 5, 0, 1, -1, 3, M, 0, M); run('no green', 5, OPEN, M, 5, 0, 3, M, 3, M, 0, M); run('no green', 6, FLAT, M, 6, 0, 0, M, 0, M, 3, M)
def ends():
    """Each number of the question at both ends of its range and beyond, where the answer depends on it."""
    global group; group = 'ends'
    def put(name, bad, why, q, *want):
        """The numbers of a slope are refused in a question of a label in the same way."""
        case(name, q, *([why] if bad else want)); case(name + ', label', label(7, first=q), *([why] if bad else [*want, M, M, 7, 0, 0, M, 0, M, 0, M]))
    for i, n in enumerate(('west', 'east', 'south', 'north', 'own')):
        for v, bad in ((-1001, 1), (-1000, 0), (10_000, 0), (10_001, 1), (-10 ** 30, 1)): h = [v if j == i else 0 for j in range(5)]; put(f'{n} is {v}', bad, HEIGHT, five(*h), 0, int(i < 4), 0)
    for h, n in (((-1000, 10_000), 1), ((10_000, -1000), 1)): put(f'heights {h}', 0, 0, five(*h, degree=5_500_000), 0, n, 0); put(f'heights {h}, 1 mm more', 0, 0, five(*h, degree=5_500_001), 0, 0, 0)
    for f, bad in ((-60 * G - 1, 1), (-60 * G, 0), (60 * G, 0), (60 * G + 1, 1), (90 * G, 1)): put(f'latitude {f}', bad, LATITUDE, five(0, 5, f=f, top=4), 0, 1, 0)
    for f, n in ((-60 * G + 1, 0), (60 * G - 1, 0)): put(f'latitude {f}', 0, 0, five(0, 5, f=f, top=4), 0, n, 0)
    for v, bad, n in ((0, 1, 0), (-1, 1, 0), (1, 0, 0), (10 ** 6, 0, 1), (10 ** 6 + 1, 1, 0)): put(f'per is {v}', bad, GRID, slope(0, 1, per=v, degree=112_000_000), 0, n, 0)
    for v, bad, n in ((0, 1, 0), (-1, 1, 0), (1, 0, 1), (112_000_000, 0, 0), (112_000_001, 1, 0)): put(f'degree is {v}', bad, GRID, slope(0, 1, per=1, degree=v), 0, n, 0)
    for v, bad, n in ((0, 1, 0), (-1, 1, 0), (1, 0, 1), (G, 0, 0), (G + 1, 1, 0)): put(f'top is {v}', bad, LIMIT, five(0, 5, top=v), 0, n, 0)
    for v, bad, n in ((0, 1, 0), (-1, 1, 0), (1, 0, 0), (G, 0, 1), (G + 1, 1, 0)): put(f'under is {v}', bad, LIMIT, five(0, 1, under=v), 0, n, 0)
    good = dict(b3=1, b4=1, b8=3); ok = (0, 0, 0, -500_000, 500_000, 7, 0, 0, M, 0, M, 0, M); none = (0, 0, 0, M, M, 7, 0, 0, M, 0, M, 0, M)
    def more(name, bad, why, *want, start=7, s=(), **k): case(name, label(start, s, **k), *([why] if bad else want))
    for v, bad in ((-1, 1), (0, 0), (255, 0), (256, 1)): more(f'start is {v}', bad, LABEL, *none[:5], v, *none[6:], start=v)
    for y, bad, d in ((1969, 1, 0), (1970, 0, 181), (2199, 0, 84_004), (2200, 1, 0)): more(f'the year {y}', bad, YEAR, *ok, y=y, s=[image(t=d * DAY, **good)])
    for v, bad in ((-721, 1), (-720, 0), (840, 0), (841, 1)): more(f'the zone {v}', bad, ZONE, *ok, zone=v, s=[image(**good)])
    for v, bad in ((-1, 1), (0, 0), (T13, 0), (T13 + 1, 1)): more(f'an image at {v}', bad, TIME, *none, s=[image(t=v, **good)]); more(f'an image at {v}, no label', bad, TIME, *none[:5], M, 0, *[5, M] * 3, start=M, s=[image(**good), image(t=v)][1:])
    for v, bad in ((-1, 1), (0, 0), (10 ** 8, 0), (10 ** 8 + 1, 1)): more(f'the share is {v}', bad, VALUE, *(ok if v < 40 else none), s=[image(share=v, **good)]); more(f'cloud is {v}', bad, VALUE, *(ok if v else none), cloud=v, s=[image(**good)])
    for v, bad in ((-1, 1), (0, 0), (65_535, 0), (65_536, 1)): more(f'QA60 is {v}', bad, VALUE, *(ok if v == 0 else none), s=[image(qa=v, **good)])
    for b in ('b3', 'b4', 'b8'):
        for v, bad in ((-G - 1, 1), (-G, 0), (G, 0), (G + 1, 1)):
            want = (M if b != 'b4' else -500_000, M if b != 'b3' else 500_000) if v < 0 else {'b3': (10 ** 6, 500_000), 'b4': (-500_000, -10 ** 6), 'b8': (-10 ** 6, 10 ** 6)}[b]
            more(f'{b} is {v}', bad, VALUE, 0, 0, 0, *want, *none[5:], s=[image(**(good | {b: v}))])
    for n, bad in ((9_999, 0), (10_000, 0), (10_001, 1)): more(f'{n} images', bad, SIZE, 0, 0, 0, 0, 800_000, *none[5:], s=[image(**good)] * (n - 1) + [image(b3=9, b4=1, b8=9)])
def refusals():
    """One fault with little else to look at, and two faults: each of a name beside each of every name behind it."""
    global group; group = 'two faults'; bad = image(b3=1, b4=1, b8=G + 1)
    names = [(HEIGHT, *(dict([(n, v)]) for n in ('west', 'east', 'south', 'north', 'own') for v in (-1001, 10_001))), (LATITUDE, dict(f=-60 * G - 1), dict(f=60 * G + 1)), (GRID, dict(per=0), dict(per=10 ** 6 + 1), dict(degree=0), dict(degree=112_000_001)),
        (LIMIT, dict(top=0), dict(top=G + 1), dict(under=0), dict(under=G + 1)), (LABEL, dict(start=-1), dict(start=256)), (YEAR, dict(y=1969), dict(y=2200)), (ZONE, dict(zone=-721), dict(zone=841)), (SIZE, dict(scenes=[image()] * 10_001)),
        (TIME, dict(scenes=[image(t=-1)]), dict(scenes=[image(), image(t=T13 + 1)])), (VALUE, dict(cloud=-1), dict(cloud=10 ** 8 + 1), dict(scenes=[bad]), dict(scenes=[image(), image(share=-1)]), dict(scenes=[image(qa=65_536)]), dict(scenes=[image(b3=-G - 1)]), dict(scenes=[image(b4=G + 1)]))]
    four = ('west', 'east', 'south', 'north', 'own', 'f', 'per', 'degree', 'top', 'under')
    def make(k): return label(k.get('start', 5), k.get('scenes', ()), y=k.get('y', Y), zone=k.get('zone', 0), cloud=k.get('cloud', 40), first=slope(**{a: v for a, v in k.items() if a in four}))
    bare = {'': {}, 'no height': dict(west=M, east=M, south=M, north=M, own=M), 'no label': dict(start=M), 'shrubs': dict(start=7)}
    for i, (x, *l) in enumerate(names):
        for j, u in enumerate(l):
            for n, extra in bare.items():
                if u.keys() & extra.keys():
                    if x != HEIGHT: continue
                    extra = {a: v for a, v in extra.items() if a not in u}
                case(f'{x} {j}, {n}', make(extra | u), x)
                if i < 4: case(f'{x} {j}, {n}, slope', slope(**{a: v for a, v in (extra | u).items() if a in four}), x) if n in ('', 'no height') else None
        for y, *r in names[i + 1:]:
            for j, u in enumerate(l):
                for k, z in enumerate(r):
                    if 'scenes' in u and 'scenes' in z: z = dict(scenes=[*u['scenes'][:9_999], *z['scenes']] if x != SIZE else u['scenes'] + z['scenes'])
                    case(f'{x} {j}, {y} {k}', make(u | z), x)
                    if y in (LATITUDE, GRID, LIMIT): case(f'{x} {j}, {y} {k}, slope', slope(**(u | z)), x)
    # Each number of each image is looked at: the first, the second and the last of three.
    for b, low, high in (('share', 0, 10 ** 8), ('qa', 0, 65_535), ('b3', -G, G), ('b4', -G, G), ('b8', -G, G), ('t', 0, T13)):
        for i in range(3):
            for v in (low - 1, high + 1): l = [image()] * 3; l[i] = image(**{b: v}); case(f'{b} of image {i} is {v}', make(dict(scenes=l)), TIME if b == 't' else VALUE)
    case('the first image has a bad number and the last a bad time', make(dict(scenes=[bad, image(t=-1)])), TIME)
def forms():
    """Words that make no question."""
    global group; group = 'no question'; case('nothing', [], NOTHING); s = five(0, 3, 0, 4); l = label(7, [image(b3=1, b4=1, b8=3)] * 2)
    for name, q in (('slope', s), ('label', l)):
        for i in range(len(q)): case(f'{name}, cut before {i}', q[:i], NOTHING)
        for w in (0, M, 7): case(f'{name}, {w} more', q + [w], NOTHING)
        for k in (0, 3, -1, 7, M): case(f'{name} as question {k}', [k] + q[1:], NOTHING)
        may = {1, 2, 3, 4, 5, 11, *(16 + 6 * i + j for i in range(2) for j in range(1, 6))}
        for i in range(len(q)):
            if i not in may: case(f'{name}, word {i} is M', q[:i] + [M] + q[i + 1:], NOTHING)
        case(f'{name}, a word less and one changed', [q[0], 10_001, *q[2:-1]], NOTHING)
    case('a label as a slope', [1] + l[1:], NOTHING); case('a slope as a label', [2] + s[1:], NOTHING)
    for n in (-1, 0, 1, 3): case(f'{n} images said', l[:15] + [n] + l[16:], NOTHING)
    case('-1 images and no word', l[:15] + [-1], NOTHING); case('an image of five words', l[:-1], NOTHING); case('an image of seven words', l + [0], NOTHING)

def close():
    """With x = s and y = 0 a cell is steep when cos^2 is at most under / top. Here under / top is the last fractions with numbers up to 10^9 on the way to cos^2, one on each side."""
    global group; group = 'close'
    for f in (*range(1, 60), *(G * i + 123_456_789 for i in range(0, 60, 3))):
        f = f if f > 60 else f * G
        if f % (15 * G) == 0 and f != 15 * G: continue
        c = F(model.squared_cosine(f)); v = c; a, b, d, e = 0, 1, 1, 0; l = []
        while True:
            w = v.numerator // v.denominator; a, b, d, e = d, e, a + w * d, b + w * e
            if e > G: break
            l.append((d, e)); v = 1 / (v - w)
        for i, (under, top) in enumerate(l[-2:]): same(f'{f}, {i}', five(0, 5, f=f, top=top, under=under))
        if len({model.answer(q)[1] for g, _, q, _ in asked[-2:]}) != 2: sys.exit(f'{f}: both fractions are on one side')

def by_chance(count, seed):
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice
    for i in range(count):
        f = pick((0, 30 * G, -45 * G, 60 * G, r.randint(-60 * G, 60 * G), r.randint(-60 * G, 60 * G), r.randint(5, 38) * G)); x, y = r.randint(-150, 150), r.randint(-120, 120); w, s = r.randint(0, 2000), r.randint(0, 2000)
        h = [w, w + x, s, s + y, r.randint(0, 2000)]; per, degree = pick((1200, 3600, r.randint(1, 5000))), 111_195_052
        if i % 3 == 0 and (x or y):
            # A limit near the slope itself: the nearest fractions on both sides of it.
            t = (x * x / float(model.squared_cosine(f)) + y * y) / (2 * degree / 1000 / per) ** 2; under = r.randint(1, 10 ** 6) if t < 1000 else 1; top = max(1, min(G, int(t * under) + r.randint(0, 1)))
        else: top, under = pick(((1, 3), (132_474, 10 ** 6), (r.randint(1, 50), r.randint(1, 50))))
        if r.random() < .1: h[r.randrange(5)] = M
        q = slope(*h, f=f, per=per, degree=degree, top=top, under=under)
        if i % 2:
            band = lambda: M if r.random() < .05 else pick((r.randint(-5, 5000), r.randint(0, 9)))
            scenes = [[(JULY + r.randint(-3, 367)) * DAY + r.randint(0, DAY - 1), pick((r.randint(0, 60), M, 0, 0)), pick((0, 0, 1, 1024, 2048, 4096, M)), band(), band(), band()] for _ in range(r.randint(0, 6))]
            q = label(pick((5, 5, 6, 6, 7, 0, M)), scenes, zone=pick((0, 330)), cloud=pick((40, 20, 100)), first=q)
        if i % 9 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, G + 1, 11_000))
        same(f'{i}', q)

common = load('chains_examples', here.parent / 'examples.py'); text = common.text
def answers(folder, questions, work): return common.answers(folder, questions, work, 'slopes')
def all_cases(count, seed): asked.clear(); words(); worked(); ends(); refusals(); forms(); close(); by_chance(count, seed); return asked
def main(folder, count=3000, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}; met = {}
    if len({(g, n) for g, n, _, _ in l}) != len(l): print('two examples have one name:', [x for x in {(g, n) for g, n, _, _ in l} if sum(x == (g, n) for g, n, _, _ in l) > 1][:5]); wrong += 1
    with tempfile.TemporaryDirectory() as t: got = answers(folder, [x[2] for x in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1; ours = model.answer(q)
        if g == 'by chance': k = ours[0] if len(ours) < 2 else ('slope', ours[1]) if len(ours) == 3 else ('label', ours[5]); met[k] = met.get(k, 0) + 1
        if text(want) != a or want != ours:
            wrong += 1
            if wrong < 25: print(g, '|', name, '\n  ', text(q)[:200], '\n   wanted', want[:16], 'got', a[:100], 'model', ours[:16])
    if count >= 2000 and not all(met.get(k, 0) >= 20 for k in (NOTHING, *(('slope', v) for v in (0, 1, M)), *(('label', v) for v in (5, 6, 7, M)))): print('too few of a kind by chance:', met); wrong += 1
    print('slopes: ' + ', '.join(f'{n} {g}' for g, n in tally.items()) + f'; {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
