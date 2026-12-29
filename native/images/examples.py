"""The examples of the two rules and others at the ends of each range, with answers worked out from the words, and questions made by chance with the
answers of model.py. examples.py PROGRAM runs them all. Each stands as [case(name, question, answer)]; M is missing."""
import datetime, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
asked = []; group = ''; M = None; D = 86_400_000
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def case(name, question, *answer): asked.append((group, name, text(question), text(answer)))
def day(y, m, d=1): return datetime.date(y, m, d).toordinal() - 719_163
def flat(l): return [v for x in l for v in x]

# {1 The formats, one function for each question}
def one(p, q, zone=0): return [1, 0, p, q, 0, 0, 0, zone]
def months(y, m, n, zone=0): return [1, 1, y, m, n, 0, 0, zone]
def year(y, zone=0): return [1, 2, y, 0, 0, 0, 0, zone]
CUT, WHOLE, FIT = 0, 1, 2
def steps(a, b, s, l, how, zone=0): return [1, 3, a, b, s, l, how, zone]
def images(p, q, zone, im): return [2, p, q, zone, len(im), *flat(im)]
SUM, COUNT, MEAN, LARGEST, PERCENTILE = range(5); NONE, ZERO = 0, 1; ALL = (NONE,) * 3; ZEROS = (ZERO,) * 3
def figure(what, v, a=1, b=1, p=0, limit2=None, other=None, empty=ALL): how = (0, 0, 0) if limit2 is None and other is None else (1, limit2, 0) if other is None else (2, *other); return [3, what, p, *how, *empty, a, b, len(v), *v]
LOW, LATE, TIE_NONE = 0, 1, 2
def classes(tie, im, p=0, q=1000, zone=0): return [4, p, q, zone, tie, len(im), *flat(im)]
START, DAYS = 0, 1; TOTAL, MEAN_DAY = 0, 1
def month(window, by, what, im, least=1, a=1, b=1): return [5, *window, by, what, least, a, b, len(im), *flat(im)]
def span(p, q): return 0, p, q
def of_month(y, m): return 1, y, m
def by_mean(before, after, dates, a=1, b=1, least=None): return [9, 0, before, after, *marks(least), a, b, len(dates), *flat(dated(dates))]
COPY, SINGLE_NONE = 0, 1
def by_line(reach, dates, single=COPY, a=1, b=1, least=None): return [9, 1, reach, single, *marks(least), a, b, len(dates), *flat(dated(dates))]
def marks(least): return (0, 0) if least is None else (1, least)
def dated(dates): return [(*x, 0) if len(x) == 2 else x for x in dates]
NOTHING, WINDOW, ZONE, SIZE, TIME, VALUE, PERCENT, SCALE, CLASS, IMAGE, LEAST, DATE, MARK, REACH = 2, *range(11, 24)

def words():
    """The examples of the rules, by their numbers there."""
    global group; group = 'rule 1'; A, B = 19_174, 19_174 + 364
    case('1 February 2024', months(2024, 2, 1), 0, 1, 19_754, 19_783); case('1 February 2100', months(2100, 2, 1), 0, 1, day(2100, 2), day(2100, 2) + 28); case('1 month 14 of 2022', months(2022, 12, 3), 0, 3, 19_327, 19_358, 19_358, 19_389, 19_389, 19_417)
    def list_of(name, q, n, first, last): got = model.values(q); case(name, q, 0, n, *flat((x, min(x + q[5], q[3]) if q[6] == CUT else x + q[5]) for x in range(first, first + n * q[4], q[4]))); assert got[-2:] == list(last), (name, got[-2:])
    list_of('2 cut', steps(A, B, 14, 16, CUT), 27, A, (B, B)); list_of('2 whole', steps(A, B, 14, 16, WHOLE), 27, A, (B, B + 16)); list_of('2 fit', steps(A, B, 14, 16, FIT), 25, A, (A + 336, A + 352))
    list_of('3 cut', steps(A, B, 16, 16, CUT), 23, A, (A + 352, B)); list_of('3 whole', steps(A, B, 16, 16, WHOLE), 23, A, (A + 352, A + 368)); list_of('3 fit', steps(A, B, 16, 16, FIT), 22, A, (A + 336, A + 352))
    case('4 cut', steps(10, 10, 16, 16, CUT), 0, 1, 10, 10); case('4 fit', steps(10, 10, 16, 16, FIT), 0, 0); case('4 fit, 26', steps(10, 26, 16, 16, FIT), 0, 1, 10, 26); case('5 months', months(2022, 6, 2), 0, 2, 19_144, 19_174, 19_174, 19_205)
    case('5 year 2022', year(2022), 0, 1, 19_174, 19_539); case('5 year 2023', year(2023), 0, 1, 19_539, 19_905)
    t = [(0, 1), (D - 1, 2), (D, 3), (2 * D - 1, 4), (2 * D, 5)]; case('6 zone 0', images(1, 2, 0, t), 0, 2, D, 3, 2 * D - 1, 4); case('6 zone 330', images(1, 2, 330, t), 0, 2, D - 1, 2, D, 3); case('6 zone -300', images(1, 2, -300, t), 0, 2, 2 * D - 1, 4, 2 * D, 5)
    v = [4, M, 1, 10, 2]; n = (5, 4, 4)
    for name, what, a, p, w in (('sum', SUM, 2, 0, 34), ('mean', MEAN, 2, 0, 9), ('count', COUNT, 2, 0, 8), ('largest', LARGEST, 2, 0, 20), ('median', PERCENTILE, 2, 50, 6), ('25', PERCENTILE, 2, 25, 3), ('95', PERCENTILE, 2, 95, 20), ('0', PERCENTILE, 2, 0, 2), ('100', PERCENTILE, 2, 100, 20), ('mean, a = 100', MEAN, 100, 0, 425)): case(f'7 {name}', figure(what, v, a, p=p), 0, w, 0, *n)
    for k, w in ((19, 38), (20, 39), (21, 40), (39, 76), (40, 77)): case(f'8 {k} values', figure(PERCENTILE, range(1, k + 1), 2, p=95), 0, w, 0, k, k, k)
    for limit, w in ((1999, 3), (2000, 2), (2001, 2), (2002, 1), (2003, 1)): case(f'9 limit {limit}', figure(COUNT, [1000, 1001, M, 1002], limit2=limit), 0, w, 0, 4, 3, w)
    case('10 zero', figure(SUM, [1000, 999], limit2=2000, empty=(NONE, NONE, ZERO)), 0, 0, 3, 2, 2, 0); case('10 none', figure(SUM, [1000, 999], limit2=2000), 0, M, 3, 2, 2, 0); e = (ZERO, NONE, NONE)
    case('11 no image', figure(SUM, [], empty=e), 0, 0, 1, 0, 0, 0); case('11 no value', figure(SUM, [M], empty=e), 0, M, 2, 1, 0, 0); case('11 value 0', figure(SUM, [0], empty=e), 0, 0, 0, 1, 1, 1)
    for v, w in (([1, 2], 2), ([-1, -2], -1), ([-1, -1, -2], -1), ([0, 0, 1], 0)): case(f'12 {v}', figure(MEAN, v), 0, w, 0, len(v), len(v), len(v))
    v = [301, 300, 299, M, 5000]
    for what, b, w in ((SUM, 10, 530), (MEAN, 10, 265), (LARGEST, 10, 500), (COUNT, 1, 2)): case(f'13 figure {what}', figure(what, v, b=b, limit2=600), 0, w, 0, 5, 4, 2)
    case('14 the median', figure(PERCENTILE, [23_233, 23_232], 2, p=50), 0, 46_465, 0, 2, 2, 2); case('14 as a limit', figure(COUNT, [23_232, 23_233, 23_234], other=(46_465, 0)), 0, 2, 0, 3, 3, 2)
    def ties(name, cs, *answers, at=None):
        for tie, w in zip((LOW, LATE, TIE_NONE), answers): case(f'{name}, tie {tie}', classes(tie, list(zip(at or range(0, 10 * len(cs), 10), cs))), 0, *w)
    ties('15 4 0', [4, 0], (0, 0, 1, 2, 2), (0, 0, 1, 2, 2), (M, 3, 1, 2, 2)); ties('15 0 4', [0, 4], (0, 0, 1, 2, 2), (4, 0, 1, 2, 2), (M, 3, 1, 2, 2)); ties('16 4 1 4 1 7', [4, 1, 4, 1, 7], (1, 0, 2, 5, 2), (1, 0, 2, 5, 2), (M, 3, 2, 5, 2)); ties('16 1 4 1 4 7', [1, 4, 1, 4, 7], (1, 0, 2, 5, 2), (4, 0, 2, 5, 2), (M, 3, 2, 5, 2))
    ties('17 4 4 0', [4, 4, 0], *[(4, 0, 2, 3, 1)] * 3); ties('18 no image', [], *[(M, 1, 0, 0, 0)] * 3); ties('18 M M', [M, M], *[(M, 2, 0, 0, 0)] * 3); ties('18 M 6', [M, 6], *[(6, 0, 1, 1, 1)] * 3); ties('19 at the same time', [4, 1], (1, 0, 1, 2, 2), (1, 0, 1, 2, 2), at=[5, 5])
    # A year of images: one on each eighth day from 1 January on, the last up to 31 December, with 4 for each day.
    def of_year(y): a, b = day(y, 1), day(y + 1, 1); return [(d, 4 * min(8, b - d), min(8, b - d)) for d in range(a, b, 8)]
    for y, w, n in ((2023, 96, 3), (2024, 128, 4)): case(f'20 April {y}, start', month(of_month(y, 4), START, TOTAL, of_year(y)), 0, w, 0, n, 8 * n)
    for y, n in ((2023, 4), (2024, 5)): case(f'20 April {y}, days', month(of_month(y, 4), DAYS, TOTAL, of_year(y), 30), 0, 120, 0, n, 30)
    case('21 December 2022, start', month(of_month(2022, 12), START, MEAN_DAY, of_year(2022), a=1000), 0, 3625, 0, 4, 29); case('21 December 2024, start', month(of_month(2024, 12), START, MEAN_DAY, of_year(2024), a=1000), 0, 3750, 0, 4, 30); case('21 December 2022, days', month(of_month(2022, 12), DAYS, MEAN_DAY, of_year(2022), a=1000), 0, 4000, 0, 5, 31)
    im = [(97, 80, 8), (105, M, 8), (113, 16, 8), (121, 24, 8), (129, 40, 5)]; w = span(100, 131); case('22 start, total', month(w, START, TOTAL, im), 0, 80, 0, 3, 21); case('22 start, mean', month(w, START, MEAN_DAY, im, a=100), 0, 333, 0, 3, 21)
    for least in (1, 23): case(f'22 days, least {least}', month(w, DAYS, TOTAL, im, least), 0, 106, 0, 4, 23)
    case('22 days, least 24', month(w, DAYS, TOTAL, im, 24), 0, M, 3, 4, 23); case('22 days, mean', month(w, DAYS, MEAN_DAY, im, a=100), 0, 461, 0, 4, 23); none = (0, M, 1, 0, 0)
    case('23 no image', month(w, DAYS, TOTAL, []), *none); case('23 ends on day 99', month(w, DAYS, TOTAL, [(92, 5, 8)]), *none); case('23 ends on day 100', month(w, DAYS, TOTAL, [(93, 8, 8)]), 0, 1, 0, 1, 1); case('23 no value', month(w, DAYS, TOTAL, [(100, M, 8)]), 0, M, 2, 0, 0); case('23 begins on day 131', month(w, START, TOTAL, [(131, 5, 8)]), *none)
    for p, q, both, w in ((3, 1, 0, 500_000), (1, 3, 0, -500_000), (5, 0, 0, 10 ** 6), (2, 1, 0, 333_333), (1, 2, 0, -333_333), (0, 0, 0, M), (0, 0, 1, 0), (5, -1, 0, M)): case(f'24 {p} and {q}', [6, both, p, q], 0, w)
    for u, v, w in ((6_000_000, 8_000_000, 10_000_000), (6_000_000, 8_000_001, 10_000_001), (-3, 4, 5), (1, 1, 2), (0, 0, 0)): case(f'25 {u} and {v}', [7, u, v], 0, w)
    for v, w in ((-1, M), (32_701, M), (0, 0), (32_700, 32_700)): case(f'26 {v}', [8, 0, 32_700, v], 0, w)
    case('28 in order', month(span(0, 16), START, TOTAL, [(0, 1, 8), (8, 1, 8)]), 0, 2, 0, 2, 16); case('28 out of order', month(span(0, 16), START, TOTAL, [(8, 1, 8), (0, 1, 8)]), IMAGE)
    case('29 November 2199', months(2199, 11, 1), 0, 1, 83_945, 83_975); case('29 December 2199', months(2199, 12, 1), WINDOW); case('29 year 2198', year(2198), 0, 1, day(2198, 7), day(2199, 7)); case('29 year 2199', year(2199), WINDOW); case('29 both', months(2199, 1, 1001), WINDOW); case('29 no month', months(2022, 6, 0), SIZE)
    case('30 left out by fit', steps(0, 1000, 1, 366, FIT), SIZE); case('30 the last day, fit', steps(84_005, 84_005, 1, 1, FIT), 0, 0); case('30 the last day, whole', steps(84_005, 84_005, 1, 1, WHOLE), WINDOW)
    case('31 a missing one', figure(COUNT, [5], other=(M, 2)), 0, M, 2, M, M, M); case('31 no limit', figure(COUNT, [5]), 0, 1, 0, 1, 1, 1); case('31 10', figure(COUNT, [5], other=(10, 0)), 0, M, 3, 1, 1, 0); case('31 9', figure(COUNT, [5], other=(9, 0)), 0, 1, 0, 1, 1, 1)
    case('32 sum with p = 101', figure(SUM, [5], p=101), 0, 5, 0, 1, 1, 1); case('32 percentile 101', figure(PERCENTILE, [5], p=101), PERCENT); case('32 start with least 367', month(span(0, 16), START, TOTAL, [], 367), LEAST)
    case('33 class 256', classes(LOW, [(5 * D, 256)], 0, 1), CLASS); case('33 a time too late', classes(LOW, [(10 ** 13 + 1, 1)], 0, 1), TIME); case('33 the last time', classes(LOW, [(10 ** 13, 1)], 0, 1), 0, M, 1, 0, 0, 0); case('34 two faults', one(-1, 5, 841), WINDOW)
    case('35 over the end', month(span(84_000, 84_005), DAYS, TOTAL, [(84_004, 8, 8)]), 0, 1, 0, 1, 1); case('36 the difference', [6, 0, 5, -1], 0, M); case('36 its mean', figure(MEAN, [M]), 0, M, 2, 1, 0, 0)
    group = 'rule 2'; mid = [day(2022, 6) + 14, *(day(2022 + (m > 12), (m - 1) % 12 + 1) + 14 for m in range(7, 13))]
    case('1', by_mean(45, 45, list(zip(mid, [5, M, 8, M, M, M, 4]))), 0, 5, 0, 0, 7, 1, 2, 8, 0, 0, 8, 1, 1, M, 4, 0, 4, 1, 1, 4, 0, 0); m45 = lambda x: by_mean(45, 45, x)
    case('2 day 45', m45([(0, 9), (45, M)]), 0, 9, 0, 0, 9, 1, 1); case('2 day 46', m45([(0, 9), (46, M)]), 0, 9, 0, 0, M, 4, 0); case('2 behind, day 45', m45([(0, M), (45, 9)]), 0, M, 4, 0, 9, 0, 0); case('2 behind, day 44', m45([(0, M), (44, 9)]), 0, 9, 1, 1, 9, 0, 0)
    five = list(zip((0, 16, 32, 48, 64), (M, 100, M, M, 220))); middle = (100, 0, 0, 140, 1, 48, 180, 1, 48, 220, 0, 0); case('3', by_line(120, five), 0, 100, 3, 16, *middle); case('3 none', by_line(120, five, SINGLE_NONE), 0, M, 5, 0, *middle)
    three = [(0, M), (16, 100), (32, M)]; case('3 last', by_line(120, three), 0, 100, 3, 16, 100, 0, 0, 100, 2, 16); case('3 last, none', by_line(120, three, SINGLE_NONE), 0, M, 5, 0, 100, 0, 0, M, 5, 0)
    case('4', by_line(120, [(0, 10), (120, M), (240, 20), (360, M), (481, 90)]), 0, 10, 0, 0, 15, 1, 240, 20, 0, 0, 20, 2, 120, 90, 0, 0); case('4 day 121', by_line(120, [(0, 10), (121, M)]), 0, 10, 0, 0, M, 4, 0)
    for v, w in ((1, 0), (2, 1), (-2, 0), (-6, -1)): case(f'5 to {v}', by_line(120, [(0, 0), (1, M), (4, v)]), 0, 0, 0, 0, w, 1, 4, v, 0, 0)
    q = [(0, 5, 10), (300, 6, 8), (600, 7, 5), (900, 8, 2)]; case('6 least 3', by_line(9, q, least=3), 0, 5, 0, 0, 6, 0, 0, 7, 0, 0, M, 4, 0); case('6 least 6', by_line(9, q, least=6), 0, 5, 0, 0, 6, 0, 0, M, 4, 0, M, 4, 0); case('6 mark 3', by_line(9, [(0, 5, 3)], least=3), 0, 5, 0, 0)
    case('7 one date', by_line(120, [(0, M)]), 0, M, 4, 0); case('7 twice', by_line(120, [(16, 1), (16, 1)]), DATE); case('7 the value -1', by_line(120, [(0, -1)]), 0, -1, 0, 0); case('8', by_mean(45, 45, [(0, 1), (30, M), (60, 2)], a=100), 0, 100, 0, 0, 150, 1, 2, 200, 0, 0)
    case('9 mark 11', by_line(120, [(0, M, 11)], least=3), MARK); case('9 mark 0', by_line(120, [(0, M, 0)], least=3), 0, M, 4, 0); case('9 mark 2', by_line(120, [(0, 5, 2)], least=3), 0, M, 4, 0); case('10', by_line(120, [(16, 5, 11), (16, 5, 0)], least=3), DATE); case('11', by_line(401, [(0, 1)]), REACH); case('12', by_line(120, [(0, 5)], b=2), 0, 3, 0, 0)

def ends():
    """Both ends of each range, the next number outside, and small lists."""
    global group; group = 'ends'; L = 84_005; T = 10 ** 13; G = 10 ** 9
    for p, q, w in ((0, 0, (0, 1, 0, 0)), (0, L, (0, 1, 0, L)), (L, L, (0, 1, L, L)), (-1, 0, (WINDOW,)), (0, L + 1, (WINDOW,)), (L + 1, L + 1, (WINDOW,)), (5, 4, (WINDOW,)), (4, 5, (0, 1, 4, 5))): case(f'window {p} {q}', one(p, q), *w)
    for zone, w in ((-720, 0), (840, 0), (-721, ZONE), (841, ZONE)):
        ok = not w; case(f'zone {zone}', one(3, 9, zone), *((0, 1, 3, 9) if ok else (w,))); case(f'zone {zone}, months', months(1970, 1, 1, zone), *((0, 1, 0, 31) if ok else (w,))); case(f'zone {zone}, year', year(1970, zone), *((0, 1, 181, 546) if ok else (w,))); case(f'zone {zone}, steps', steps(0, 0, 1, 1, WHOLE, zone), *((0, 1, 0, 1) if ok else (w,)))
        case(f'zone {zone}, images', images(1, 2, zone, []), *((0, 0) if ok else (w,))); case(f'zone {zone}, class', classes(LOW, [], zone=zone), *((0, M, 1, 0, 0, 0) if ok else (w,)))
    edge = [(D * 5 - 720 * 60_000 - 1, 1), (D * 5 - 720 * 60_000, 2), (D * 6 - 720 * 60_000 - 1, 3), (D * 6 - 720 * 60_000, 4)]; case('edges, zone 720', images(5, 6, 720, edge), 0, 2, *flat(edge[1:3])); edge = [(t + 1440 * 60_000, v) for t, v in edge]; case('edges, zone -720', images(5, 6, -720, edge), 0, 2, *flat(edge[1:3]))
    case('before day 0 at zone -1', images(0, 1, -1, [(0, 7), (59_999, 8), (60_000, 9)]), 0, 1, 60_000, 9); case('equal times stay', images(0, 1, 0, [(5, 3), (5, M), (4, 3), (5, 3)]), 0, 4, 5, 3, 5, M, 4, 3, 5, 3); case('an empty window', images(1, 1, 0, [(D, 1)]), 0, 0)
    for y, m, n, w in ((1970, 1, 1, (0, 1, 0, 31)), (1969, 12, 1, (WINDOW,)), (2200, 1, 1, (WINDOW,)), (2022, 0, 1, (WINDOW,)), (2022, 13, 1, (WINDOW,)), (2022, 1, -1, (SIZE,)), (2199, 10, 2, (0, 2, 83_914, 83_945, 83_945, 83_975)), (2199, 11, 2, (WINDOW,)), (2000, 2, 1, (0, 1, 10_988, 11_017)), (1972, 2, 1, (0, 1, 761, 790)), (1971, 2, 1, (0, 1, 396, 424)), (2199, 12, 0, (SIZE,)), (2199, 13, 0, (WINDOW,))): case(f'month {y} {m} {n}', months(y, m, n), *w)
    every = [day(1970 + k // 12, k % 12 + 1) for k in range(1001)]; case('1,000 months', months(1970, 1, 1000), 0, 1000, *flat(zip(every, every[1:]))); case('1,001 months', months(1970, 1, 1001), SIZE)
    for y, w in ((1970, (0, 1, 181, 546)), (1969, (WINDOW,)), (1971, (0, 1, 546, 912)), (2099, (0, 1, day(2099, 7), day(2099, 7) + 365)), (1999, (0, 1, 10_773, 11_139))): case(f'year {y}', year(y), *w)
    for a, b, s, l, how, w in ((0, 0, 0, 1, CUT, WINDOW), (0, 0, 367, 1, CUT, WINDOW), (0, 0, 1, 0, CUT, WINDOW), (0, 0, 1, 367, CUT, WINDOW), (1, 0, 1, 1, CUT, WINDOW), (-1, 0, 1, 1, CUT, WINDOW), (0, L + 1, 366, 1, CUT, WINDOW), (0, 1000, 1, 1, CUT, SIZE), (0, 1000, 1, 1, FIT, SIZE)): case(f'steps {a} {b} {s} {l} {how}', steps(a, b, s, l, how), w)
    case('366 and 366', steps(0, 366, 366, 366, WHOLE), 0, 2, 0, 366, 366, 732); case('1 and 1', steps(0, 2, 1, 1, CUT), 0, 3, 0, 1, 1, 2, 2, 2); case('1,000 steps', steps(0, 999, 1, 1, WHOLE), 0, 1000, *flat((x, x + 1) for x in range(1000))); case('fit at the end', steps(L - 2, L, 1, 2, FIT), 0, 1, L - 2, L); case('cut at the end', steps(L - 2, L, 1, 2, CUT), 0, 3, L - 2, L, L - 1, L, L, L); case('whole at the end', steps(L - 2, L - 2, 1, 2, WHOLE), 0, 1, L - 2, L); case('whole over the end', steps(L - 2, L - 1, 1, 2, WHOLE), WINDOW)
    case('whole, end and size', steps(L - 1000, L, 1, 2, WHOLE), WINDOW); case('cut, zone and size', steps(L - 1000, L, 1, 2, CUT, 841), ZONE); case('cut, size', steps(L - 1000, L, 1, 2, CUT), SIZE)
    for t, w in ((0, (0, 1, 0, 5)), (-1, (TIME,)), (T + 1, (TIME,)), (T, (0, 0))): case(f'time {t}', images(0, 1, 0, [(t, 5)]), *w)
    case('a value of any size', images(0, 1, 0, [(0, -10 ** 40)]), 0, 1, 0, -10 ** 40)
    # Figures: 0 to 3 values, each figure; the ends of values, limits, p and the scale.
    for v, s, big, median in (([7], 7, 7, 14), ([7, -3], 4, 7, 4), ([7, -3, 5], 9, 7, 10)):
        n = (len(v),) * 3; case(f'sum {v}', figure(SUM, v), 0, s, 0, *n); case(f'count {v}', figure(COUNT, v), 0, n[0], 0, *n); case(f'largest {v}', figure(LARGEST, v), 0, big, 0, *n); case(f'median {v}', figure(PERCENTILE, v, 2, p=50), 0, median, 0, *n)
    for what in range(5):
        for e, w in ((ALL, M), (ZEROS, 0)): case(f'{what} of nothing', figure(what, [], p=50, empty=e), 0, w, 1, 0, 0, 0); case(f'{what} of M M', figure(what, [M, M], p=50, empty=e), 0, w, 2, 2, 0, 0); case(f'{what} of none kept', figure(what, [1, M], p=50, limit2=2, empty=e), 0, w, 3, 2, 1, 0)
    for r in range(3): e = tuple(int(i == r) for i in range(3)); [case(f'only argument {r}, reason {k + 1}', figure(SUM, v, limit2=2, empty=e), 0, 0 if k == r else M, k + 1, len(v), n, 0) for k, (v, n) in enumerate((([], 0), ([M], 0), ([1], 1)))]
    case('largest below 0', figure(LARGEST, [-5, -3, -9]), 0, -3, 0, 3, 3, 3); case('values in the way of a mark', figure(SUM, [-1, -9999, -10 ** 9]), 0, -1_000_010_000, 0, 3, 3, 3)
    for v, w in ((G, 0), (-G, 0), (G + 1, VALUE), (-G - 1, VALUE)): case(f'value {v}', figure(SUM, [v]), *((0, v, 0, 1, 1, 1) if not w else (w,)))
    for x, w in ((2 * G, (0, M, 3, 1, 1, 0)), (-2 * G, (0, M, 3, 1, 1, 0)), (2 * G + 1, (VALUE,)), (-2 * G - 1, (VALUE,))): v = [G if x > 0 else -G]; case(f'limit {x}', figure(SUM, v, limit2=x), *w); case(f'limit {x} of another', figure(SUM, v, other=(x, 0)), *w)
    case('just above the limit', figure(SUM, [G, -G], limit2=2 * G - 1), 0, G, 0, 2, 2, 1); case('just above -2 10^9', figure(SUM, [1 - G, -G], limit2=-2 * G), 0, 1 - G, 0, 2, 2, 1); case('largest sum', figure(SUM, [G] * 10_000, a=100_000), 0, 10 ** 18, 0, *(10_000,) * 3); case('10,001 images', figure(SUM, [1] * 10_001), SIZE); case('10,001 images without a value', figure(SUM, [M] * 10_001), SIZE)
    for p, w in ((0, 2), (1, 2), (33, 2), (34, 4), (50, 4), (66, 4), (67, 6), (99, 6), (100, 6), (-1, M), (101, M)): case(f'percentile {p} of 3', figure(PERCENTILE, [3, 1, 2], 2, p=p), *((0, w, 0, 3, 3, 3) if w else (PERCENT,)))
    for p, w in ((49, 2), (50, 3), (51, 4)): case(f'percentile {p} of 2', figure(PERCENTILE, [2, 1], 2, p=p), 0, w, 0, 2, 2, 2)
    case('percentile of equal values', figure(PERCENTILE, [4, 4, 1, 4], 2, p=25), 0, 5, 0, 4, 4, 4); case('percentile above a limit', figure(PERCENTILE, [4, 1, 9, 2], 2, p=50, limit2=2), 0, 8, 0, 4, 4, 3); case('half below 0', figure(PERCENTILE, [-1, -2], p=50), 0, -1, 0, 2, 2, 2); case('1 to 100, 99', figure(PERCENTILE, range(100, 0, -1), 2, p=99), 0, 199, 0, 100, 100, 100)
    for a, b, w in ((1, 1, 7), (100_000, 1, 700_000), (1, 100_000, 0), (1, 14, 1), (1, 15, 0), (0, 1, M), (1, 0, M), (100_001, 1, M), (1, 100_001, M), (-1, 1, M), (1, -1, M)): ok = w is not None; case(f'scale {a}/{b}', figure(SUM, [7], a, b), *((0, w, 0, 1, 1, 1) if ok else (SCALE,))); case(f'scale {a}/{b}, month', month(span(0, 9), START, TOTAL, [(0, 7, 8)], a=a, b=b), *((0, w, 0, 1, 8) if ok else (SCALE,))); case(f'scale {a}/{b}, gaps', by_line(9, [(0, 7)], a=a, b=b), *((0, w, 0, 0) if ok else (SCALE,)))
    case('the reason beside a number', figure(SUM, [5], other=(8, 3)), 0, 5, 0, 1, 1, 1); [case(f'the reason {r} of another', figure(SUM, [], other=(M, r), empty=ZEROS), 0, M, r, M, M, M) for r in (1, 2, 3)]; case('refused though the other is missing', figure(SUM, [5], 0, other=(M, 1)), SCALE)
    # Classes.
    im = lambda cs, at=None: list(zip(at or range(len(cs)), cs)); case('class 255', classes(LOW, im([255, 0, 255])), 0, 255, 0, 2, 3, 1); case('class 0', classes(LOW, im([0, 0, 255])), 0, 0, 0, 2, 3, 1); case('class -1', classes(LOW, im([-1])), CLASS); case('class 256', classes(LOW, im([256])), CLASS); case('255 and 254 late', classes(LATE, im([254, 255])), 0, 255, 0, 1, 2, 2); case('255 and 254 low', classes(LOW, im([255, 254])), 0, 254, 0, 1, 2, 2)
    case('late, in another order', classes(LATE, im([3, 9, 5], [30, 20, 10])), 0, 3, 0, 1, 3, 3); case('late, equal and later', classes(LATE, im([2, 9, 5], [10, 20, 20])), 0, 5, 0, 1, 3, 3); case('late, one leader at both', classes(LATE, im([9, 9, 5, 5, 1], [20, 1, 20, 1, 99])), 0, 5, 0, 2, 5, 2); case('all classes', classes(LATE, im(range(256))), 0, 255, 0, 1, 256, 256)
    case('the window', classes(LOW, [(0, 1), (D, 2), (2 * D - 1, 3), (2 * D, 1)], 1, 2), 0, 2, 0, 1, 2, 2); case('the window at zone 1', classes(LOW, [(0, 1), (D - 60_000, 7), (D, 7), (2 * D - 60_000, 1)], 1, 2, 1), 0, 7, 0, 2, 2, 1); case('100,001 images', classes(LOW, [(0, 1)] * 100_001), SIZE); case('100,001 images of a window', images(0, 1, 0, [(0, 1)] * 100_001), SIZE)
    # Months.
    w = span(10, 20); case('one day', month(w, DAYS, TOTAL, [(10, 6, 1)]), 0, 6, 0, 1, 1); case('one day before', month(w, DAYS, TOTAL, [(9, 6, 1)]), 0, M, 1, 0, 0); case('the last day', month(w, DAYS, TOTAL, [(19, 6, 1)]), 0, 6, 0, 1, 1); case('behind', month(w, DAYS, TOTAL, [(20, 6, 1)]), 0, M, 1, 0, 0); case('longer than the window', month(span(10, 13), DAYS, TOTAL, [(8, 8, 8)]), 0, 3, 0, 1, 3); case('an empty window', month(span(10, 10), DAYS, TOTAL, [(8, 8, 8)]), 0, M, 1, 0, 0); case('start, first and last', month(w, START, TOTAL, [(9, 1, 1), (10, 2, 2), (19, 4, 3), (22, 8, 1)]), 0, 6, 0, 2, 5)
    for s in range(1, 9): case(f'span {s}', month(span(11, 20), DAYS, TOTAL, [(10, 1, s)], a=840), *((0, 840 * (s - 1) // s, 0, 1, s - 1) if s > 1 else (0, M, 1, 0, 0)))
    for s, r in ((0, IMAGE), (9, IMAGE)): case(f'span {s}', month(w, DAYS, TOTAL, [(10, 1, s)]), r)
    for d, r in ((-1, (IMAGE,)), (L + 1, (IMAGE,)), (L, (0, M, 1, 0, 0)), (0, (0, M, 1, 0, 0))): case(f'first day {d}', month(w, DAYS, TOTAL, [(d, 1, 8)]), *r)
    case('side by side', month(w, DAYS, TOTAL, [(10, 1, 2), (12, 1, 1)]), 0, 2, 0, 2, 3); case('one day too early', month(w, DAYS, TOTAL, [(10, 1, 2), (11, 1, 1)]), IMAGE); case('overlap of the last two', month(w, DAYS, TOTAL, [(0, 1, 1), (10, 1, 2), (11, 1, 1)]), IMAGE)
    for v, r in ((10 ** 6, 0), (-10 ** 6, 0), (10 ** 6 + 1, VALUE), (-10 ** 6 - 1, VALUE)): case(f'month, value {v}', month(w, START, TOTAL, [(10, v, 8)]), *((0, v, 0, 1, 8) if not r else (r,)))
    for least, r in ((0, (LEAST,)), (1, (0, 1, 0, 1, 8)), (8, (0, 1, 0, 1, 8)), (9, (0, M, 3, 1, 8)), (366, (0, M, 3, 1, 8)), (367, (LEAST,))): case(f'least {least}', month(w, DAYS, TOTAL, [(10, 1, 8)], least), *r)
    case('start, least 366', month(w, START, TOTAL, [(10, 1, 8)], 366), 0, 1, 0, 1, 8); case('start, the mean of short ones', month(w, START, MEAN_DAY, [(10, 8, 1), (12, M, 8)], a=2), 0, 2, 0, 1, 1); case('both missing and not', month(w, DAYS, MEAN_DAY, [(10, M, 2), (12, 9, 3)]), 0, 3, 0, 1, 3)
    case('1,000 images', month(span(0, 1000), DAYS, TOTAL, [(d, 10 ** 6, 1) for d in range(1000)], a=100_000), 0, 10 ** 14, 0, 1000, 1000); case('1,001 images', month(span(0, 1000), DAYS, TOTAL, [(d, 1, 1) for d in range(1001)]), SIZE); case('December 2199', month(of_month(2199, 12), DAYS, TOTAL, []), WINDOW); case('January 1970', month(of_month(1970, 1), DAYS, TOTAL, [(30, 1, 1), (31, 1, 1)]), 0, 1, 0, 1, 1)
    # One image.
    for p, q, w in ((G, G, 0), (G, 0, 10 ** 6), (0, G, -10 ** 6), (0, 1, -10 ** 6), (-G, 1, M), (1, -G, M), (-1, 1, M), (M, 1, M), (1, M, M), (M, M, M), (3, 5, -250_000), (1, 2 * 10 ** 6 - 1, -999_999), (2 * 10 ** 6 - 1, 1, 999_999), (3, 4 * 10 ** 6 - 3, -999_998), (4 * 10 ** 6 - 3, 3, 999_999)): case(f'difference {p} {q}', [6, 0, p, q], 0, w)
    for both in (0, 1): case(f'-1 and 1, both {both}', [6, both, -1, 1], 0, M); case(f'0 and M, both {both}', [6, both, 0, M], 0, M)
    for l in ((G + 1, 0), (-G - 1, 0), (0, G + 1), (0, -G - 1), (M, G + 1)): case(f'difference {l}', [6, 0, *l], VALUE)
    H = 5 * 10 ** 8; case('largest speed', [7, H, -H], 0, 707_106_782); [case(f'speed {l}', [7, *l], VALUE) for l in ((H + 1, 0), (-H - 1, 0), (0, H + 1), (0, -H - 1), (M, H + 1))]
    for u, v, w in ((M, 1, M), (1, M, M), (0, 1, 1), (0, -2, 2), (1, 2, 3), (2, 2, 3), (H, 0, H), (H, 1, H + 1), (-H, -1, H + 1)): case(f'speed {u} {v}', [7, u, v], 0, w)
    for l, w in (((5, 5, 5), 5), ((5, 5, 4), M), ((5, 5, 6), M), ((-G, G, G), G), ((-G, G, -G), -G), ((-G, G, M), M), ((-3, -1, -2), -2)): case(f'valid {l}', [8, *l], 0, w)
    for l in ((6, 5, 5), (-G - 1, 0, 0), (0, G + 1, 0), (0, 0, G + 1), (0, 0, -G - 1), (G + 1, G + 1, 0)): case(f'valid {l}', [8, *l], VALUE)
    # Gaps.
    for v, w in ((G, 0), (-G, 0), (G + 1, VALUE), (-G - 1, VALUE)): case(f'gaps, value {v}', by_line(9, [(0, v)]), *((0, v, 0, 0) if not w else (w,)))
    case('no date', by_line(9, []), SIZE); case('1,000 dates', by_line(1, [(d, d if d % 2 else M) for d in range(1000)]), 0, *flat((d, 0, 0) if d % 2 else (d, 1, 2) if d else (1, 3, 1) for d in range(1000))); case('1,001 dates', by_line(9, [(d, 1) for d in range(1001)]), SIZE)
    for d, w in ((0, 0), (L, 0), (-1, DATE), (L + 1, DATE)): case(f'date {d}', by_line(9, [(d, 1)]), *((0, 1, 0, 0) if not w else (w,)))
    case('dates that fall', by_line(9, [(5, 1), (6, 1), (4, 1)]), DATE)
    for r, w in ((0, (0, 5, 0, 0, M, 4, 0)), (400, (0, 5, 0, 0, 5, 2, 1)), (-1, (REACH,)), (401, (REACH,))): case(f'reach {r}', by_line(r, [(0, 5), (1, M)]), *w)
    for x, y, w in ((0, 0, (0, 5, 0, 0, M, 4, 0)), (400, 400, (0, 5, 0, 0, 5, 1, 1)), (-1, 0, (REACH,)), (401, 0, (REACH,)), (0, -1, (REACH,)), (0, 401, (REACH,))): case(f'before {x}, after {y}', by_mean(x, y, [(0, 5), (1, M)]), *w)
    case('reach 400', by_line(400, [(0, 5), (400, M)]), 0, 5, 0, 0, 5, 2, 400); case('reach 400, day 401', by_line(400, [(0, 5), (401, M)]), 0, 5, 0, 0, M, 4, 0); case('before 400', by_mean(400, 0, [(0, 5), (400, M)]), 0, 5, 0, 0, 5, 1, 1); case('after 400', by_mean(0, 400, [(0, M), (399, 5), (400, 6)]), 0, 5, 1, 1, 5, 0, 0, 6, 0, 0); case('after 400, day 400', by_mean(0, 400, [(0, M), (400, 6)]), 0, M, 4, 0, 6, 0, 0)
    case('before and after differ', by_mean(1, 3, [(0, 100), (1, 1), (2, M), (4, 2), (5, 70)]), 0, 100, 0, 0, 1, 0, 0, 2, 1, 2, 2, 0, 0, 70, 0, 0); case('the near ones', by_line(100, [(0, 9), (1, 0), (2, M), (6, 8), (7, 9)]), 0, 9, 0, 0, 0, 0, 0, 2, 1, 5, 8, 0, 0, 9, 0, 0); case('one near, one far', by_line(3, [(0, 7), (3, M), (7, 9)]), 0, 7, 0, 0, 7, 2, 3, 9, 0, 0); case('one far, one near', by_line(3, [(0, 7), (4, M), (7, 9)]), 0, 7, 0, 0, 9, 3, 3, 9, 0, 0)
    case('a line that falls', by_line(9, [(0, 5), (1, M), (3, -4)], a=10), 0, 50, 0, 0, 20, 1, 3, -40, 0, 0); case('the largest numbers', by_line(400, [(0, -G), (400, M), (799, G)], a=100_000), 0, -10 ** 14, 0, 0, 125156445557, 1, 799, 10 ** 14, 0, 0)
    for mk, least, w in ((10, 10, (0, 5, 0, 0)), (9, 10, (0, M, 4, 0)), (0, 0, (0, 5, 0, 0)), (11, 3, (MARK,)), (-1, 3, (MARK,)), (5, 11, (MARK,)), (5, -1, (MARK,)), (0, 1, (0, M, 4, 0)), (1, 1, (0, 5, 0, 0))): case(f'mark {mk}, least {least}', by_line(9, [(0, 5, mk)], least=least), *w)
    case('a dropped value fills nothing', by_line(9, [(0, 5, 9), (1, 700, 2), (2, M, 0)], least=3), 0, 5, 0, 0, 5, 2, 1, 5, 2, 2); case('a dropped value, mean', by_mean(9, 9, [(0, 5, 9), (1, 700, 2), (2, 7, 3)], least=3), 0, 5, 0, 0, 6, 1, 2, 7, 0, 0)

def order():
    """Two reasons at once, for each pair of neighbours in the order of the refusals."""
    global group; group = 'two reasons'; X = [10 ** 13 + 1, 300]; many = [[0, 1]] * 100_000
    case('window, zone', one(5, 4, 841), WINDOW); case('zone, size', months(2022, 1, 0, 841), ZONE); case('images: window, zone', images(5, 4, 841, []), WINDOW); case('images: zone, size', images(0, 1, 841, many + [[0, 1]]), ZONE); case('images: size, time', images(0, 1, 0, many + [X]), SIZE)
    case('class: window, zone', classes(LOW, [], 5, 4, 841), WINDOW); case('class: zone, size', classes(LOW, many + [[0, 1]], zone=841), ZONE); case('class: size, time', classes(LOW, many + [X]), SIZE); case('class: time, class', classes(LOW, [X]), TIME)
    case('figure: size, value', figure(SUM, [10 ** 10] * 10_001), SIZE); case('figure: value, percent', figure(PERCENTILE, [10 ** 10], p=101), VALUE); case('figure: limit, percent', figure(PERCENTILE, [1], p=101, limit2=10 ** 10), VALUE); case('figure: percent, scale', figure(PERCENTILE, [1], 0, p=101), PERCENT)
    w = span(0, 9); bad = [(5, 10 ** 7, 9)]; case('month: window, size', month(span(5, 4), DAYS, TOTAL, [(0, 1, 1)] * 1001), WINDOW); case('month: size, image', month(w, DAYS, TOTAL, [(0, 1, 1)] * 1001), SIZE); case('month: image, value', month(w, DAYS, TOTAL, bad), IMAGE); case('month: value, least', month(w, DAYS, TOTAL, [(5, 10 ** 7, 8)], 0), VALUE); case('month: least, scale', month(w, DAYS, TOTAL, [], 0, 0), LEAST)
    case('gaps: size, date', by_line(9, [(0, 1)] * 1001), SIZE); case('gaps: date, value', by_line(9, [(-1, 10 ** 10)]), DATE); case('gaps: value, mark', by_line(9, [(0, 10 ** 10, 11)], least=0), VALUE); case('gaps: mark, reach', by_line(401, [(0, 1, 11)], least=0), MARK); case('gaps: least, reach', by_line(401, [(0, 1, 1)], least=11), MARK); case('gaps: reach, scale', by_line(401, [(0, 1)], a=0), REACH); case('gaps: reach of mean, scale', by_mean(0, 401, [(0, 1)], a=0), REACH)
    group = 'no question'
    for name, q in {'nothing': [], 'only the kind': [1], 'kind 0': [0, 1], 'kind 10': [10, 1], 'kind -1': [-1], 'kind M': [M, 0, 1, 1], 'way 4': [1, 4, 0, 1, 0, 0, 0, 0], 'way -1': [1, -1, 0, 1, 0, 0, 0, 0], 'end 3': steps(0, 1, 1, 1, 3), 'end of one': [1, 0, 0, 1, 0, 0, 1, 0], 'step of one': [1, 0, 0, 1, 1, 0, 0, 0], 'step of months': [1, 1, 2022, 1, 1, 1, 0, 0], 'month of a year': [1, 2, 2022, 1, 0, 0, 0, 0], 'M as a day': one(M, 5), 'M as zone': one(0, 5, M),
      'one word more': one(0, 5) + [0], 'one word less': one(0, 5)[:-1], 'images, one less': images(0, 1, 0, [(1, 1)])[:-1], 'images, one more': images(0, 1, 0, [(1, 1)]) + [1], 'images, a time M': images(0, 1, 0, [(M, 1)]), 'images, n of -1': [2, 0, 1, 0, -1], 'figure 5': figure(5, [1]), 'figure -1': figure(-1, [1]), 'figure, one less': figure(SUM, [1, 2])[:-1], 'figure, one more': figure(SUM, [1, 2]) + [3], 'no_image 2': figure(SUM, [], empty=(2, 0, 0)), 'no_value 2': figure(SUM, [], empty=(0, 2, 0)), 'none_kept 2': figure(SUM, [], empty=(0, 0, 2)),
      'limit without one': [3, 0, 0, 0, 5, 0, 0, 0, 0, 1, 1, 0], 'reason of a limit': [3, 0, 0, 1, 5, 1, 0, 0, 0, 1, 1, 0], 'limit M': [3, 0, 0, 1, M, 0, 0, 0, 0, 1, 1, 0], 'M with reason 0': figure(SUM, [], other=(M, 0)), 'M with reason 4': figure(SUM, [], other=(M, 4)), 'reason 4': figure(SUM, [], other=(5, 4)), 'p M': figure(SUM, [], p=M), 'how 3': [3, 0, 0, 3, 5, 0, 0, 0, 0, 1, 1, 0], 'tie 3': classes(3, []), 'tie -1': classes(-1, []), 'class, one less': classes(LOW, [(1, 1)])[:-1],
      'month, way 2': month((2, 2022, 1), DAYS, TOTAL, []), 'month, by 2': month(span(0, 1), 2, TOTAL, []), 'month, what 2': month(span(0, 1), DAYS, 2, []), 'month, a span M': month(span(0, 1), DAYS, TOTAL, [(0, 1, M)]), 'month, one less': month(span(0, 1), DAYS, TOTAL, [(0, 1, 1)])[:-1], 'both 2': [6, 2, 1, 1], 'both M': [6, M, 1, 1], 'difference of one': [6, 0, 1], 'speed of three': [7, 1, 1, 1], 'lo M': [8, M, 1, 1], 'valid of two': [8, 0, 1], 'method 2': [9, 2, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0], 'single 2': by_line(9, [(0, 1)], 2), 'marked 2': [9, 1, 9, 0, 2, 0, 1, 1, 1, 0, 1, 0],
      'a mark without marks': [9, 1, 9, 0, 0, 0, 1, 1, 1, 0, 1, 5], 'least without marks': [9, 1, 9, 0, 0, 3, 1, 1, 1, 0, 1, 0], 'gaps, a mark M': [9, 1, 9, 0, 1, 3, 1, 1, 1, 0, 1, M], 'gaps, one more': by_line(9, [(0, 1)]) + [5]}.items(): case(name, q, NOTHING)

def chance(n, seed):
    """Questions made by chance, small enough that ties, gaps and reasons are common, and some with one word changed. The answers are those of model.py."""
    global group; group = 'by chance'; r = random.Random(seed); few = lambda *l: r.choice(l); some = lambda k, low, high: [M if r.random() < .25 else r.randint(low, high) for _ in range(k)]
    def scale(): return few((1, 1), (2, 1), (1, 10), (1000, 1), (r.randint(1, 100_000), r.randint(1, 100_000)))
    def made(kind):
        k = few(0, 1, 1, 2, 3, 4, 5, 8, 12); wide = r.random() < .3; size = 10 ** 9 if wide else few(1, 3, 10, 100)
        if kind == 1: y = r.randint(1970, 2199); a = few(r.randint(0, 500), r.randint(83_500, 84_005), r.randint(0, 84_005)); return few(one(*sorted((a, r.randint(0, 84_005))), r.randint(-720, 840)), months(y, r.randint(1, 12), r.randint(1, 15)), year(y), steps(a, min(84_005, a + r.randint(0, 60)), r.randint(1, 20), r.randint(1, 40), r.randint(0, 2)))
        times = [few(r.randint(0, 6), 5) * D + few(0, -1, r.randint(0, D), 19_800_000 * few(1, -1)) for _ in range(k)]; times = [max(0, t) for t in times]; w = sorted((r.randint(0, 6), r.randint(0, 6))); zone = few(0, 330, -330, r.randint(-720, 840))
        if kind == 2: return images(*w, zone, list(zip(times, some(k, -size, size))))
        if kind == 3: a, b = scale(); lim = few({}, {'limit2': r.randint(-2 * size, 2 * size)}, {'other': few((M, r.randint(1, 3)), (r.randint(-2 * size, 2 * size), r.randint(0, 3)))}); return figure(r.randint(0, 4), some(k, -size, size), a, b, p=few(0, 25, 50, 95, 100, r.randint(0, 100)), empty=[r.randint(0, 1) for _ in range(3)], **lim)
        if kind == 4: top = few(1, 2, 4, 255); return classes(r.randint(0, 2), list(zip([few(t, times[0]) for t in times], some(k, 0, top))), *w, zone)
        if kind == 5:
            a, b = scale(); y = few(1970, 2023, 2024, 2100); start = few(0, day(y, 3) - 20); d = start + r.randint(0, 9); im = []
            for _ in range(k): s = few(8, 8, r.randint(1, 8)); im.append((d, few(M, r.randint(-min(size, 10 ** 6), min(size, 10 ** 6)), 8), s)); d += s + few(0, 0, r.randint(0, 9))
            p = start + r.randint(0, 30); return month(few(of_month(y, 3), of_month(y, 2), span(p, p + r.randint(0, 40))), r.randint(0, 1), r.randint(0, 1), im, few(1, 1, r.randint(1, 40)), a, b)
        v = lambda n: few(M, 0, r.randint(-3, 30), r.randint(-n, n))
        if kind == 6: return [6, r.randint(0, 1), v(10 ** 9), v(10 ** 9)]
        if kind == 7: return [7, v(5 * 10 ** 8), v(5 * 10 ** 8)]
        if kind == 8: return [8, *sorted((r.randint(-size, size), r.randint(-size, size))), few(M, r.randint(-size, size))]
        a, b = scale(); days = sorted(r.sample(range(few(20, 60, 400) + k), k + 1)); v = some(k + 1, -size, size); least = few(M, r.randint(0, 10)); reach = lambda: few(5, 16, 45, 120, r.randint(0, 400)); im = [(d, x) if least is M else (d, x, r.randint(0, 10)) for d, x in zip(days, v)]
        return by_mean(reach(), reach(), im, a, b, least) if r.random() < .5 else by_line(reach(), im, r.randint(0, 1), a, b, least)
    for i in range(n):
        q = list(made(i % 9 + 1))
        if r.random() < .15: j = r.randrange(len(q)); q[j] = few(M, -1, 0, 1, 2, 3, 367, 84_006, 10 ** 9 + 1, 10 ** 13 + 1, (q[j] or 0) + 1, (q[j] or 0) - 1); group = 'one word changed'
        else: group = 'by chance'
        case(f'{seed}/{i}', q, *model.values(q))

def everything(n=60_000, seed=1): asked.clear(); words(); ends(); order(); chance(n, seed); return asked
def check(run, n=60_000, seed=1):
    every = everything(n, seed)
    with tempfile.TemporaryDirectory(prefix='images-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, _, q, _ in every)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[3] != g]; mine = sum(model.answer([None if v == 'M' else int(v) for v in q.split()]) != w for g, _, q, w in every if g not in ('by chance', 'one word changed')); count = {}
    for x in every: count[x[0]] = count.get(x[0], 0) + 1
    for (g, name, q, w), v in bad[:10]: print(f'WRONG {g}, {name}: {q[:200]}\n  {v[:200]}\n  and not {w[:200]}')
    print('examples: ' + ', '.join(f'{v} {k}' for k, v in count.items()) + f'; {len(bad)} wrong, {mine} wrong in model.py'); return len(bad) + mine
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
