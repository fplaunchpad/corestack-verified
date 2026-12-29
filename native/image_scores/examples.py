"""The examples of the rule and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of
model.py. examples.py PROGRAM [COUNT SEED] runs them all. Each stands as [case(name, question, answer)]; M is missing. The longest lines are in long_lines.py."""
import itertools, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
asked = []; group = ''; M = None; G, D, C = 10 ** 9, 84_005, 10 ** 7
NOTHING, SIZE, WINDOW, DAY, RAIN, BAND, QUALITY, WEIGHT, LEAST, SCALE = 2, *range(11, 20)
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def case(name, question, *answer): asked.append((group, name, text(question), text(answer)))
def flat(l): return [v for x in l for v in x]

# {1 The formats, one function for each question}
def rain(now, past, days, cells=(1,), least=3, less=0, a=100, b=1, flat_=0, cell=None):
    """[days] is a list of pairs of a day and the rain of each cell. With [cell], the pair of [short] and [fine], it is the question about the mean of the cells."""
    return [1 if cell is None else 3, least, less, flat_, *(cell or ()), a, b, *now, len(past), *flat(past), len(cells), *cells, len(days), *(v for d, l in days for v in (d, *l))]
def drops(x, past, **more):
    """One cell, and each window is one day: the past ones from day 0 on and then the season. A day that is None is not in the list."""
    return rain((len(past), len(past) + 1), [(i, i + 1) for i in range(len(past))], [(i, [v]) for i, v in enumerate([*past, x]) if v != 'none'], **more)
PAST = (2, 4, 4, 4, 5, 5, 7, 9)
def fields(now, *past, short=0, fine=1000, weights=(3, 1), **more):
    """The mean of the scores of the cells. Each cell has a list of past years, one day each, and [now] has a rain for each cell."""
    n = len(past[0]); return rain((n, n + 1), [(i, i + 1) for i in range(n)], [*((i, [p[i] for p in past]) for i in range(n)), (n, now)], cells=weights[:len(past)], cell=(short, fine), **more)
DEFAULT = dict(inside=4, third=0, lo=0, hi=16_000, zero=0, clouds=0, figure=0, past_clouds=0, least=2, flat=0, one=0, gone=0, half=0, a=100, b=1)
LAST, NEVER, ALL = 0, 1, 2
def green(windows, starts, pixels, **more):
    """[pixels] is a list of pairs of a weight and the shots, each red, near, third and quality."""
    k = DEFAULT | more; inside = [0] if k['inside'] == 'start' else [1, k['inside']]
    return [2, *inside, k['third'], k['lo'], k['hi'], k['zero'], k['clouds'], k['figure'], k['past_clouds'], k['least'], k['flat'], k['one'], k['gone'], k['half'], k['a'], k['b'], len(windows), *flat(windows), len(starts), *starts, len(pixels), *(v for w, l in pixels for v in (w, *flat(l)))]
BANDS = {0: (1, 1), .2: (2, 3), .4: (3, 7), .6: (1, 4), M: (M, M)}
def shot(v, quality=0, third='red'): red, near = BANDS[v] if not isinstance(v, tuple) else v; return red, near, red if third == 'red' else third, quality
def series(*pixels, weights=None, **more):
    """Windows of 8 days one after another, with one image each. A pixel is a list of values or shots."""
    pixels = [[v if isinstance(v, tuple) and len(v) == 4 else shot(v) for v in p] for p in pixels]; n = len(pixels[0]); return green([(8 * i, 8 * i + 8) for i in range(n)], [8 * i for i in range(n)], list(zip(weights or [1] * len(pixels), pixels)), **more)

def words():
    """The examples of the rule, by their numbers there. Those of [gamma], 4 to 6, are none of this program."""
    global group; group = 'of the rule'; E = (2, 4, 4, 4, 5, 5, 7, 9)
    for x, w in ((9, 200), (5, 0), (2, -150)): case(f'1 {x}', drops(x, E), 0, w, 0, 8, 8)
    case('1 n-1', drops(9, E, less=1), 0, 187, 0, 8, 8)
    for x, w in ((4, 0), (6, 1), (3, -1), (7, 1), (2, -1), (8, 2)): case(f'2 {x}', drops(x, E, a=1), 0, w, 0, 8, 8)
    case('3 equal', drops(5, (3, 3, 3)), 0, M, 4, 3, 3); case('3 root of 2', drops(3, (0, 0, 3)), 0, 141, 0, 3, 1); case('3 two years', drops(5, (3, 4)), 0, M, 3, 2, 2)
    for x in (5, 3): case(f'3 flat, zero, {x}', drops(x, (3, 3, 3), flat_=1), 0, 0, 0, 3, 3)
    case('3 two years, zero', drops(3, (3, 3), flat_=1), 0, M, 3, 2, 2)
    case('7 x', drops(M, (M, 10, 20)), 0, M, 1, 2, 2); case('7 past', drops(5, (M, 10, 20)), 0, M, 2, 2, 2); case('7 last', drops(5, (10, 20, 30, M)), 0, M, 2, 3, 3)
    two = lambda now: rain((3, 4), [(0, 1), (1, 2), (2, 3)], [(0, (4, 0)), (1, (1, 1)), (2, (2, 4)), (3, now)], cells=(1, 3), a=1000); case('8', two((1, 2)), 0, -71, 0, 3, 3); case('8 missing', two((1, M)), 0, M, 1, 3, 3)
    case('9 no day', rain((0, 1), [(1, 2)], []), 0, M, 1, 0, 0); case('9 half a window', rain((0, 1), [(1, 3)], [(0, [5]), (1, [5])]), 0, M, 2, 0, 0)
    case('10', series([.2, .6, .4]), 0, 5000, 0, 1, 0); case('10 highest', series([.2, .4, .6]), 0, 10_000, 0, 1, 0); case('10 lowest', series([.6, .4, .2]), 0, 0, 0, 1, 0)
    case('11', series([shot(v, third=t) for v, t in ((.2, 2), (.6, 0), (.4, 3))]), 0, 2500, 0, 1, 0)
    for one, w in ((0, (5000, 0, 1, 0)), (1, (M, 1, 0, 0))): case(f'12 {one}', series([shot(v, third=M) for v in (.2, .6, .4)], one=one), 0, *w)
    case('13', series([.4] * 3), 0, M, 1, 0, 0); case('13 zero', series([.4] * 3, flat=1), 0, 0, 0, 1, 0); case('13 alone', series([.4], flat=1), 0, M, 1, 0, 0); case('13 alone, least 1', series([.4], flat=1, least=1), 0, 0, 0, 1, 0)
    case('14 no season', series([.2, .6, M]), 0, M, 1, 0, 0); case('14 no past', series([.2, M, .4]), 0, 10_000, 0, 1, 0); case('14 least 3', series([.2, M, .4], least=3), 0, M, 1, 0, 0)
    A, B, N = [.2, .6, .4], [0, .6, .2], [M] * 3
    for half, w in ((0, 4166), (1, 4167)): case(f'15 round {half}', series(A, B, half=half), 0, w, 0, 2, 0)
    case('15 weights', series(A, B, weights=(3, 1)), 0, 4583, 0, 4, 0); case('15 leave', series(A, N, weights=(1, 3)), 0, 5000, 0, 1, 0); case('15 gone', series(A, N, weights=(1, 3), gone=1), 0, 1250, 0, 1, 0); case('15 all gone', series(N, N, gone=1), 0, M, 1, 0, 0); case('15 always', series(A, N, weights=(1, 3), gone=2), 0, 1250, 0, 1, 0)
    for gone, w in ((0, (M, 1, 0, 0)), (1, (M, 1, 0, 0)), (2, (0, 0, 0, 0))): case(f'15 none has a value, {gone}', series(N, N, gone=gone), 0, *w)
    case('15 always, no image', green([(0, 8)], [], [(1, [])], gone=2), 0, 0, 0, 0, 0)
    # Pixels without cropland have the weight 0. An area that has no other pixel has no cropland.
    cloudy = [.2, .4, shot(.6, 1)]
    for gone, w in ((0, (M, 1, 0, 0)), (1, (M, 1, 0, 0)), (2, (0, 0, 0, 0))):
        case(f'37 two pixels, {gone}', series(A, B, weights=(0, 0), gone=gone), 0, *w); case(f'37 one pixel, {gone}', series(A, weights=(0,), gone=gone), 0, *w); case(f'37 no image, {gone}', green([(0, 8)], [], [(0, [])], gone=gone), 0, *w)
        case(f'38 beside one with cropland, {gone}', series(A, B, weights=(0, 5), gone=gone), 0, 3333, 0, 5, 0); case(f'38 beside one without a value, {gone}', series(A, N, weights=(0, 3), gone=gone), 0, *w)
    case('38 cloudy without cropland', series(A, cloudy, weights=(1, 0)), 0, 5000, 0, 1, 0); case('38 cloudy with cropland', series(A, cloudy, weights=(0, 1)), 0, 10_000, 0, 1, 1)
    y = [.2, shot(.6, 1), .4]; case('16', series(y), 0, 5000, 0, 1, 0); case('16 leave', series(y, past_clouds=1), 0, 10_000, 0, 1, 0); case('16 never', series(y, clouds=NEVER), 0, 10_000, 0, 1, 0)
    y = [.2, .4, shot(.6, 1)]; case('17', series(y), 0, 10_000, 0, 1, 1); case('17 leave', series(y, past_clouds=1), 0, 10_000, 0, 1, 1); case('17 never', series(y, clouds=NEVER), 0, M, 1, 0, 0); case('17 all', series(y, clouds=ALL), 0, 10_000, 0, 1, 0)
    for name, w, k in (('', 0, {}), (' all', 10_000, {'clouds': ALL}), (' all and mean', 5000, {'clouds': ALL, 'figure': 1})): case('18' + name, green([(0, 8), (8, 16), (16, 32)], [0, 8, 16, 24], [(1, [shot(.2), shot(.6), shot(.2), shot(.6, 4)])], **k), 0, w, 0, 1, 0)
    for q in (0, 3, 8, 1, 2, 4, 1024, 65_535, M): case(f'19 {q}', series([.2, .6, shot(.4, q)], clouds=NEVER), 0, *((5000, 0, 1, 0) if q in (0, 3, 8) else (M, 1, 0, 0))); case(f'19 last {q}', series([.2, .6, shot(.4, q)]), 0, 5000, 0, 1, 0 if q in (0, 3, 8) else 1)
    for inside, l in ((4, (20, 28)), ('start', (24, 31))):
        for f in (19, 20, 24, 28, 29, 31, 32): ok = l[0] <= f <= l[1]; case(f'20 {inside} {f}', green([(0, 8), (8, 16), (24, 32)], [0, 8, f], [(1, [shot(.2), shot(.6), shot(.4)])], inside=inside), 0, *((5000, 0, 1, 0) if ok else (M, 1, 0, 0)))
    for x, w in (((-1, 3), 10_000), ((4000, 16_000), 5000), ((4001, 16_001), 10_000), ((0, 0), 10_000)): case(f'21 {x}', series([.2, x, .4]), 0, w, 0, 1, 0)
    case('21 zero', series([.4, (0, 0), .2], zero=1), 0, 5000, 0, 1, 0)
    case('22', series(A, third=1), 0, 5000, 0, 1, 0); case('22 falls', series([.2, .6, .6], third=1), 0, 0, 0, 1, 0)
    one, P = [(0, [5])], [(1, 2)]
    for days in (one, []): case('23 no cell', rain((0, 1), P, [(d, []) for d, _ in days], cells=()), SIZE); case('23 no window', rain((0, 1), [], days), SIZE); case('23 201 windows', rain((0, 1), P * 201, days), SIZE)
    case('23 200 windows', rain((0, 1), P * 200, []), 0, M, 1, 0, 0); case('23 empty season', rain((5, 5), P, []), WINDOW); case('23 long season', rain((5, 372), P, []), WINDOW); case('23 366 days', rain((5, 371), P, []), 0, M, 1, 0, 0); case('23 late', rain((0, 1), [(84_005, 84_006)], []), WINDOW)
    case('24 same day', rain((0, 1), P, one * 2), DAY); case('24 rain', rain((0, 1), P, [*one, (9, [C + 1])]), RAIN); case('24 below 0', rain((0, 1), P, [(0, (M, -1))], cells=(1, 0)), RAIN)
    case('24 weight', rain((0, 1), P, [], cells=(0,)), WEIGHT); case('24 least', rain((0, 1), P, [], least=1), LEAST); case('24 scale', rain((0, 1), P, [], a=1001), SCALE)
    V = [(0, 8)]; case('25 no pixel', green(V, [], []), SIZE); case('25 no image', green(V, [], [(1, [])]), 0, M, 1, 0, 0); case('25 no window', green([], [], [(1, [])]), SIZE); case('25 inside', green(V, [], [(1, [])], inside=9), WINDOW); case('25 empty', green([(5, 5)], [], [(1, [])]), WINDOW)
    none = [(1, [])]; far = lambda *s: green(V, [100], [(1, [s])]); case('26 same day', green(V, [8, 8], [(1, [(M,) * 4] * 2)]), DAY); case('26 band', far(M, M, 32_768, 0), BAND); case('26 quality', far(1, M, M, 65_536), QUALITY)
    case('26 quality, all', green(V, [100], [(1, [(1, 1, 1, -1)])], clouds=ALL), QUALITY); case('26 both', far(1, 1, 32_768, 65_536), BAND)
    for name, k, no in (('lo', dict(lo=1, hi=0), BAND), ('least', dict(least=0), LEAST), ('scale', dict(b=0), SCALE)): case(f'26 {name}', green(V, [], none, **k), no)
    case('26 weight', green(V, [], [(-1, [])]), WEIGHT)
    # The mean of the scores of the cells. A is [PAST], with the mean 5 and the deviation 2.
    A = PAST; five = (5,) * 8; gap = (2, 4, M, 4, 5, 5, 7, 9)
    case('27', fields((9, 3), A, A), 0, 125, 0, 4, 0); case('27 weights', fields((9, 3), A, A, weights=(1, 3)), 0, -25, 0, 4, 0)
    twice = [2 * v for v in A]; case('28', fields((9, 14), A, twice, weights=(1, 1)), 0, 150, 0, 2, 0); case('28 of the rain', rain((8, 9), [(i, i + 1) for i in range(8)], [*((i, (v, 2 * v)) for i, v in enumerate(A)), (8, (9, 14))], cells=(1, 1)), 0, 133, 0, 8, 8)
    case('29', fields((9, 7), A, A, weights=(1, 1), a=1), 0, 2, 0, 2, 0); case('29 below 0', fields((1, 3), A, A, weights=(1, 1), a=1), 0, -1, 0, 2, 0)
    for short in (0, 1):
        one = lambda *w: (0, M, 2, *w[2:]) if short else (0, *w)
        case(f'30 {short}', fields((9, 5), A, gap, short=short), *one(200, 0, 3, 0)); case(f'30 now, {short}', fields((9, M), A, A, short=short), *one(200, 0, 3, 0))
        case(f'31 {short}', fields((9, 9), gap, gap, short=short), 0, M, 1, 0, 0); case(f'31 least, {short}', fields((9, 9), A, A, short=short, least=9), 0, M, 1, 0, 0); case(f'31 no day, {short}', rain((0, 1), [(1, 2)], [], cell=(short, 1000)), 0, M, 1, 0, 0)
        for x in (9, 5): case(f'32 {x} {short}', fields((9, x), A, five, short=short), *one(200, 0, 3, 1)); case(f'32 zero, {x} {short}', fields((9, x), A, five, short=short, flat_=1), 0, 150, 0, 4, 1)
        case(f'33 {short}', fields((9, M), A, five, short=short), *one(200, 0, 3, 0)); case(f'33 least, {short}', fields((9, 9), A, five, short=short, least=9), 0, M, 1, 0, 0)
        case(f'34 {short}', fields((9, 9), five, five, short=short), 0, M, 1, 0, 4); case(f'34 zero, {short}', fields((9, 9), five, five, short=short, flat_=1), 0, 0, 0, 4, 4)
    for fine, a, w in ((10, 100, 140), (1, 100, 100), (10 ** 12, 1000, 1414)): case(f'35 {fine}', fields((3,), (0, 0, 3), fine=fine, a=a), 0, w, 0, 3, 0)
    for x, w in ((8, 200), (2, -100)): case(f'35 half, {x}', fields((x,), A, fine=1), 0, w, 0, 3, 0)
    for x, w in ((9, 200), (5, 0), (2, -150)): case(f'36 {x}', fields((x,), A, fine=100, weights=(1,)), 0, w, 0, 1, 0)
    case('39', fields((2, 1), (0, 2), (0, 2), weights=(1, 1), least=2, fine=1, a=2), 0, 1, 0, 2, 0); case('40', fields((9,), A, fine=100, weights=(1,), less=1), 0, 187, 0, 1, 0)
    for z, w in ((0, (M, 1, 0, 1)), (1, (0, 0, 1, 1))): case(f'41 {z}', fields((0,), (0, 0), weights=(1,), least=2, flat_=z), 0, *w)
    for fine in (0, 10 ** 12 + 1): case(f'36 fine {fine}', fields((9,), A, fine=fine), SCALE); case(f'36 fine {fine}, no day', rain((0, 1), [(1, 2)], [], cell=(0, fine)), SCALE); case(f'36 fine {fine} and weight', fields((9,), A, fine=fine, weights=(0,)), WEIGHT)

CHOICES = dict(third=(0, 1), zero=(0, 1), clouds=(0, 1, 2), figure=(0, 1), past_clouds=(0, 1), flat=(0, 1), one=(0, 1), gone=(0, 1, 2), half=(0, 1)); EVERY = [dict(zip(CHOICES, l)) for l in itertools.product(*CHOICES.values())]
EVERY_CELL = [dict(less=l, flat_=f, short=s, fine=n, a=a, b=b) for l, f, s in itertools.product((0, 1), repeat=3) for n, a, b in ((1, 1, 1), (3, 1, 2), (10, 5, 1))]
def refusals():
    """Each refusal with each choice of the other arguments, and with lists that are empty, that have nothing but M, or in which the part that is wrong has no effect."""
    global group; group = 'refusals'; m4 = (M,) * 4; s = shot(.2); P = [(0, 8), (8, 16)]
    # The parts of a question that is accepted: windows, starts, pixels. In the first two nothing is known, in the third the last image is outside all windows, and in the fourth all counts.
    STATES = {'no image': (P, [], [(1, []), (2, [])]), 'all M': (P, [0, 8, 100], [(1, [m4] * 3), (2, [m4] * 3)]), 'outside': (P, [0, 8, 100], [(1, [s, shot(.4), s]), (2, [s] * 3)]), 'known': (P, [0, 8], [(1, [s, shot(.4)]), (2, [s, shot(.6)])])}
    def without(l, i, v): l = list(l); l[i] = v; return l
    def wrong():
        """Each way to be wrong, as a function from the parts and arguments to those of a question that is refused, or None when there is no such part."""
        for i in (0, 1):
            for w in ((5, 5), (6, 5), (0, 367), (-1, 1), (84_004, 84_006), (84_005, 84_005)): yield f'window {i + 1} {w}', WINDOW, lambda W, S, X, k, i=i, w=w: (without(W, i, w), S, X, k)
        for n in (0, 9, -1): yield f'inside {n}', WINDOW, lambda W, S, X, k, n=n: (W, S, X, k | {'inside': n})
        for j in (0, -1):
            for f in (-1, 84_005): yield f'image {j} on {f}', DAY, lambda W, S, X, k, j=j, f=f: (W, without(S, j, f), X, k) if S else None
        yield 'the same day', DAY, lambda W, S, X, k: (W, without(S, -1, S[-2]), X, k) if S else None
        for p in (0, 1):
            for j in (0, -1):
                for b in range(3):
                    for v in (-32_769, 32_768): yield f'band {b} of image {j} of pixel {p}: {v}', BAND, lambda W, S, X, k, p=p, j=j, b=b, v=v: (W, S, without(X, p, (X[p][0], without(X[p][1], j, tuple(without(X[p][1][j], b, v))))), k) if S else None
                for v in (-1, 65_536): yield f'quality of image {j} of pixel {p}: {v}', QUALITY, lambda W, S, X, k, p=p, j=j, v=v: (W, S, without(X, p, (X[p][0], without(X[p][1], j, tuple(without(X[p][1][j], 3, v))))), k) if S else None
            for v in (-1, -G, G + 1): yield f'weight {p}: {v}', WEIGHT, lambda W, S, X, k, p=p, v=v: (W, S, without(X, p, (v, X[p][1])), k)
        for lo, hi in ((1, 0), (-32_769, 0), (0, 32_768), (32_767, -32_768), (32_768, 32_768)): yield f'from {lo} to {hi}', BAND, lambda W, S, X, k, lo=lo, hi=hi: (W, S, X, k | {'lo': lo, 'hi': hi})
        for v in (0, 201, -1): yield f'least {v}', LEAST, lambda W, S, X, k, v=v: (W, S, X, k | {'least': v})
        for c in 'ab':
            for v in (0, -1, G + 1): yield f'{c} {v}', SCALE, lambda W, S, X, k, c=c, v=v: (W, S, X, k | {c: v})
        yield 'no pixel', SIZE, lambda W, S, X, k: (W, S, [], k)
        yield 'no window', SIZE, lambda W, S, X, k: ([], S, X, k)
        yield '201 windows', SIZE, lambda W, S, X, k: (W * 100 + W[:1], S, X, k)
    every = list(wrong()); r = random.Random(1)
    for i, (name, no, make) in enumerate(every):
        for state, (W, S, X) in STATES.items():
            # All choices for one image outside the windows, and for the other lists as many that each pair of choices is there.
            for k in EVERY if (state == 'outside') and i % 5 == 0 else EVERY[:: 97] + r.sample(EVERY, 24):
                for inside in ('start', 4): 
                    if q := make(W, S, X, k | {'inside': inside}): case(f'{name}, {state}, {k}', green(*q[:3], **q[3]), no)
    # The same for rain.
    one = lambda *l: [(i, list(v)) for i, v in enumerate(l)]; P = [(0, 1), (1, 2)]
    RAINS = {'no day': (P, []), 'all M': (P, one((M, M), (M, M), (M, M), (M, M))), 'outside': (P, one((1, 2), (3, 4), (5, 6), (7, 8))), 'known': (P, one((1, 2), (3, 4), (5, 6))), 'one M': (P, one((1, M), (3, 4), (M, 6)))}
    def rainy():
        for w in ((5, 5), (6, 5), (0, 367), (-1, 1), (84_004, 84_006), (84_005, 84_005)):
            yield f'season {w}', WINDOW, lambda n, W, L, c, k, w=w: (w, W, L, c, k)
            for i in (0, 1): yield f'past window {i + 1} {w}', WINDOW, lambda n, W, L, c, k, i=i, w=w: (n, without(W, i, w), L, c, k)
        for j in (0, -1):
            for f in (-1, 84_005): yield f'day {j} is {f}', DAY, lambda n, W, L, c, k, j=j, f=f: (n, W, without(L, j, (f, L[j][1])), c, k) if L else None
            for i in (0, 1):
                for v in (-1, C + 1): yield f'rain of day {j} in cell {i}: {v}', RAIN, lambda n, W, L, c, k, i=i, j=j, v=v: (n, W, without(L, j, (L[j][0], without(L[j][1], i, v))), c, k) if L else None
        yield 'the same day', DAY, lambda n, W, L, c, k: (n, W, without(L, -1, (L[-2][0], L[-1][1])), c, k) if L else None
        for i in (0, 1):
            for v in (0, -1, G + 1): yield f'weight {i}: {v}', WEIGHT, lambda n, W, L, c, k, i=i, v=v: (n, W, L, without(c, i, v), k)
        for v in (1, 0, -1, 201): yield f'least {v}', LEAST, lambda n, W, L, c, k, v=v: (n, W, L, c, k | {'least': v})
        for a, b in ((0, 1), (-1, 1), (G + 1, G), (1, 0), (1, -1), (1, G + 1), (1001, 1), (5001, 5), (G, 999_999)): yield f'scale {a} {b}', SCALE, lambda n, W, L, c, k, a=a, b=b: (n, W, L, c, k | {'a': a, 'b': b})
        yield 'no cell', SIZE, lambda n, W, L, c, k: (n, W, [(d, []) for d, _ in L], (), k)
        yield 'no past', SIZE, lambda n, W, L, c, k: (n, [], L, c, k)
        yield '201 past windows', SIZE, lambda n, W, L, c, k: (n, W * 100 + W[:1], L, c, k)
    for name, no, make in rainy():
        for state, (W, L) in RAINS.items():
            for less in (0, 1):
                for least in (2, 3):
                    for a, b in ((100, 1), (1, 7)):
                        for more in (dict(), dict(flat_=1), dict(cell=(less, 1000), flat_=less)):
                            if q := make((2, 3), W, L, (1, 3), dict(less=less, least=least, a=a, b=b)): case(f'{name}, {state}', rain(q[0], q[1], q[2], cells=q[3], **q[4], **more), no)
    for state, (W, L) in RAINS.items():
        for fine in (0, -1, 10 ** 12 + 1):
            for short in (0, 1): case(f'fine {fine}, {state}', rain((2, 3), W, L, cells=(1, 3), cell=(short, fine)), SCALE)
    # Two reasons at once: each pair, and each one with all behind it.
    def all_wrong(f): return green([(0, 9 if WINDOW in f else 8), (5, 5) if WINDOW in f else (8, 16)] * (101 if SIZE in f else 1), [0, 0 if DAY in f else 8], [(-1 if WEIGHT in f else 1, [(M, M, 32_768 if BAND in f else 1, -1 if QUALITY in f else 0), m4])], least=0 if LEAST in f else 1, a=0 if SCALE in f else 1)
    def all_rain(f, **k): return rain((5, 5) if WINDOW in f else (0, 1), [(1, 2)] * (201 if SIZE in f else 1), [(0, (M, -1 if RAIN in f else 1)), (0 if DAY in f else 1, (M, M))], cells=(1, 0 if WEIGHT in f else 1), least=1 if LEAST in f else 2, a=0 if SCALE in f else 1, **k)
    def all_cells(f): return all_rain(f, cell=(0, 1000))
    def all_fine(f): return all_rain([x for x in f if x != SCALE], cell=(1, 0 if SCALE in f else 1))
    for make, l in ((all_wrong, [SIZE, WINDOW, DAY, BAND, QUALITY, WEIGHT, LEAST, SCALE]), *((f, [SIZE, WINDOW, DAY, RAIN, WEIGHT, LEAST, SCALE]) for f in (all_rain, all_cells, all_fine))):
        for i, x in enumerate(l):
            for y in l[i:]: case(f'{x} and {y}', make((x, y)), x)
            case(f'{x} and all behind it', make(l[i:]), x)
    # Two reasons why there is no score: 1 unknown season, 2 unknown past, 3 too few, 4 all equal.
    for x in (5, M, 'none'):
        for past in ((3, 3), (3, M), (3, 'none'), (3, 3, M), (3, 3, 3), (0, 0, 0), (M, M, M), (0, 3, 3), (0, 0, 7)):
            for least in (2, 3, 4): unknown = any(v in (M, 'none') for v in past); known = [v for v in past if v not in (M, 'none')]; w = 1 if x != 5 else 2 if unknown else 3 if len(past) < least else 4 if len(set(past)) == 1 else 0; q = drops(x, past, least=least); case(f'reason {w}, {x} {past} {least}', q, 0, *((M,) if w else (model.values(q)[1],)), w, len(known), sum(v > 0 for v in known)); case(f'reason {w} with flat, {x} {past} {least}', drops(x, past, least=least, flat_=1), 0, *((0, 0) if w == 4 else (M, w) if w else model.values(q)[1:3]), len(known), sum(v > 0 for v in known))

def ends():
    """Both ends of each range, and the next number outside of it. The two innermost numbers of an end lead to other answers, but where it is said."""
    global group; group = 'ends'
    def range_(name, low, high, make, no, same_=False):
        for v, ok in ((low, 1), (low + 1, 1), (high - 1, 1), (high, 1), (low - 1, 0), (high + 1, 0)): case(f'{name} {v}', make(v), *(model.values(make(v)) if ok else (no,)))
        for v, w in ((low, low + 1), (high, high - 1)):
            if model.values(make(v))[0] or model.values(make(w))[0] or not same_ and model.values(make(v)) == model.values(make(w)): raise SystemExit(f'{name}: {v} and {w} have one answer')
    wide = dict(a=G, b=1, lo=-32_768, hi=32_767)
    for third in (0, 1):
        for b in range(3):
            for j in range(3):
                def make(v): s = [(900, 1000, 800, 0), (100, 900, 200, 0), (500, 1000, 600, 0)]; s[j] = tuple(v if i == b else w for i, w in enumerate(s[j])); return green([(0, 8), (8, 16), (16, 24)], [0, 8, 16], [(1, s)], third=third, figure=1, **wide)
                range_(f'band {b} of image {j}, third {third}', -32_768, 32_767, make, BAND, same_=True)
    range_('red alone', -32_768, 32_767, lambda v: series([(900, 1000), (100, 900), (v, 32_000)], **(wide | {'a': G})), BAND, same_=True)
    # A quality number at its ends is clear or not: 0 is, 65,535 and 65,534 are not, 1 is not. Those that are, up to the largest one.
    range_('quality', 0, 65_535, lambda v: series([.2, .6, shot(.4, v)]), QUALITY, same_=True)
    for v in (0, 3, 8, 11, 64_507, 64_504, 63_488, 65_535 - 1024 - 4): case(f'clear {v}', series([.2, .6, shot(.4, v)], clouds=NEVER), 0, 5000, 0, 1, 0)
    for v in (1, 2, 4, 5, 6, 7, 1024, 1027, 64_505, 64_506, 64_508, 65_531, 65_535): case(f'not clear {v}', series([.2, .6, shot(.4, v)], clouds=NEVER), 0, M, 1, 0, 0)
    for p in (0, 1): range_(f'weight of pixel {p}', 0, G, lambda v: series([.2, .6, .4], [0, .6, .2], weights=(v, 5) if p == 0 else (5, v)), WEIGHT)
    # A cloudy season outside a range that leaves it out is cut to 0 or 1. The pixel beside it has 1/2.
    for name, y, w in (('below', [.4, .6, shot(.2, 1)], 2500), ('above', [.2, .4, shot(.6, 1)], 7500)): case(f'a season {name} the range', series([.2, .6, .4], y, past_clouds=1), 0, w, 0, 2, 1)
    range_('a of 62', 1, G, lambda v: series([.2, .6, .4], a=v), SCALE); range_('b of 62', 1, G, lambda v: series([.2, .6, .4], a=G, b=v, half=1), SCALE, same_=True)
    for v in range(1, 9):
        for f in (*range(-3, 1), *range(17 - 1, 40)):
            if f >= 0: q = green([(20, 30), (24, 32)], [1, *([f] if f > 9 else [])], [(1, [shot(.2)] * (2 if f > 9 else 1))], inside=v, least=1, flat=1); w = f > 9 and sum(24 <= d < 32 for d in range(f, f + 8)) >= v; case(f'inside {v}, image on {f}', q, 0, *((0, 0, 1, 0) if w else (M, 1, 0, 0)))
    # A window that is shorter than an image: at most its days are inside.
    for n in (1, 3, 7, 8, 9):
        for v in range(1, 9): case(f'inside {v} of {n} days', green([(50, 50 + n)], [50], [(1, [shot(.2)])], inside=v, least=1, flat=1), 0, *((0, 0, 1, 0) if v <= n else (M, 1, 0, 0)))
    range_('inside', 1, 8, lambda v: green([(0, 9), (16, 31)], [0, 8, 16, 25], [(1, [shot(x) for x in (.2, .4, .2, .6)])], inside=v), WINDOW, same_=True)
    for lo, w in ((1, 5000), (2, 5000), (3, 0)): case(f'lo {lo}', series([(2, 3), (5, 20), (3, 7)], lo=lo), 0, w, 0, 1, 0)
    for hi, w in ((8, (5000, 0, 1, 0)), (7, (10_000, 0, 1, 0)), (6, (M, 1, 0, 0))): case(f'hi {hi}', series([(2, 3), (2, 8), (3, 7)], hi=hi), 0, *w)
    for v in (-32_768, 32_767): case(f'lo and hi {v}', series([(v, v), (v, v)], lo=v, hi=v, flat=1), 0, 0, 0, 1, 0)
    # A season with one image for each index: clear or not for the first index and for the second. One of them is enough for a cloudy pixel, also when that index has
    # no condition: with [least] = 3 and cloudy values left out its range has two values.
    for c1, c2 in itertools.product((0, 1), repeat=2):
        for swap in (0, 1):
            l = [(3, 7, M, c1), (M, 7, 3, c2)]; q = lambda **k: green([(0, 8), (8, 16), (16, 32)], [0, 8, 16, 24], [(5, [shot(.2), shot(.6), *(l[::-1] if swap else l)])], **k); k = 5 if c1 or c2 else 0
            case(f'clouds {c1} {c2}', q(), 0, 5000, 0, 5, k); case(f'clouds {c1} {c2}, both needed', q(one=1), 0, 5000, 0, 5, k)
            case(f'clouds {c1} {c2}, left out', q(past_clouds=1, least=3), 0, *((M, 1, 0, 0) if c1 and c2 else (5000, 0, 5, k)))
    # The number of values in the range against [least].
    for n in (1, 2, 199):
        for least in (n, n + 1, n + 2): case(f'{n + 1} values, least {least}', series([.2] * n + [.6], least=least), *((0, 10_000, 0, 1, 0) if least <= n + 1 else (0, M, 1, 0, 0)) if least <= 200 else (LEAST,))
    # Worked out by hand: a half goes up, both bands have to be usable, a sum below 0 or of two bands that are not 0, a band of 0 with green, and n - 1 for two years.
    for half in (0, 1): case(f'half a unit, {half}', series([.2, .6, .4], half=half, a=1, b=100), 0, half, 0, 1, 0)
    case('hi for the lower band', series([.4, (8, 6), .2], hi=7), 0, 0, 0, 1, 0); case('a sum below 0', series([.2, (-3, 1), .4], lo=-5), 0, 10_000, 0, 1, 0)
    case('a sum of 0 of two bands', series([.4, (-1, 1), .2], lo=-5, zero=1), 0, 5000, 0, 1, 0); case('a sum of 0 with green', series([(7, 7, 3, 0), (0, 0, 0, 0), (0, 3, 2, 0)], zero=1, third=1), 0, 5000, 0, 1, 0)
    for less, w in ((0, 600), (1, 424)): case(f'two years, {less}', drops(9, (2, 4), least=2, less=less), 0, w, 0, 2, 2)
    # Each place that rounds, at a half and at the next number on both sides, with each sign that it can have. The deviation of 0 and 2 is 1, and that of [PAST] 2.
    for a, b, l in ((1, 2, ((-1, 0), (0, 0), (1, 1), (2, 1), (3, 2), (4, 2))), (3, 2, ((-1, -1), (0, 0), (1, 2), (2, 3), (3, 5)))):
        for up, w in l: case(f'a half of the score, {up} {a}/{b}', drops(1 + up, (0, 2), least=2, a=a, b=b), 0, w, 0, 2, 1)
    for x, w in ((3, -1), (1, -2), (2, -1), (0, -2), (6, 1), (8, 2), (10, 3)): case(f'a half of the score of eight years, {x}', drops(x, PAST, a=1), 0, w, 0, 8, 8)
    # -1/2 goes to 0, and what is below it does not, however little: with 1,000,000 for the mean one unit is 10^-6 of a deviation.
    T = 10 ** 6; two = (0, 2 * T)
    for x, w in ((T // 2, 0), (T // 2 - 1, -1), (T // 2 + 1, 0), (3 * T // 2, 1), (3 * T // 2 - 1, 0), (3 * T // 2 + 1, 1)): case(f'beside a half, {x}', drops(x, two, least=2, a=1), 0, w, 0, 2, 1)
    # The condition is 1/2, 1/4 and 3/4 of 100, in units that make halves and neighbours of halves.
    for a, b, low, near in ((1, 100, 0, 1), (3, 100, 1, 2), (1, 20, 2, 3), (49, 5000, 0, 0), (51, 5000, 0, 1), (149, 5000, 1, 1), (151, 5000, 1, 2)):
        for half, w in ((0, low), (1, near)): case(f'50 times {a}/{b}, {half}', series([.2, .6, .4], half=half, a=a, b=b), 0, w, 0, 1, 0)
    # The mean of the cells, where each cell and the mean are rounded. The rain of a past of 0 and 2 is the score and 1.
    P = (0, 2)
    for x, y, fine, a, b, w in ((2, 1, 1, 1, 1, 1), (3, 2, 1, 1, 1, 2), (0, 1, 1, 1, 1, 0), (0, 0, 1, 1, 2, 0), (0, 0, 1, 3, 2, -1), (0, 0, 1, 1, 1, -1), (2, 2, 1, 1, 2, 1), (2, 2, 1, 49, 100, 0), (2, 2, 1, 51, 100, 1), (0, 0, 1, 51, 100, -1), (0, 0, 1, 49, 100, 0)):
        case(f'the mean of {x - 1} and {y - 1} times {a}/{b}', fields((x, y), P, P, weights=(1, 1), least=2, fine=fine, a=a, b=b), 0, w, 0, 2, 0)
    for x, w in ((T // 2, 0), (T // 2 - 1, -1), (3 * T // 2, 1), (3 * T // 2 - 1, 0)): case(f'a half of a cell, {x}', fields((x,), two, weights=(1,), least=2, fine=1, a=1), 0, w, 0, 1, 0)
    # Rain.
    range_('rain of the season', 0, C, lambda v: drops(v, (0, 10, 20), a=1000), RAIN); range_('rain of a past window', 0, C, lambda v: drops(5, (v, 10, 20), a=1000), RAIN, same_=True); range_('rain of a cell', 0, C, lambda v: rain((3, 4), [(0, 1), (1, 2), (2, 3)], [(0, (4, 0)), (1, (1, 1)), (2, (2, 4)), (3, (1, v))], cells=(1, 3), a=1000), RAIN)
    for i in (0, 1): range_(f'weight of cell {i}', 1, G, lambda v: rain((2, 3), [(0, 1), (1, 2)], [(0, (1, 90)), (1, (100, 2)), (2, (30, 40))], cells=(v, 7) if i == 0 else (7, v), least=2, a=1000), WEIGHT, same_=True)
    range_('a of 57', 1, 1000, lambda v: drops(90_000, (0, 10, 20), a=v), SCALE); range_('b of 57', 1, G, lambda v: drops(C, (0, 1, 1), a=1000, b=v), SCALE, same_=True)
    for a, b, ok in ((G, 10 ** 6, 1), (G, 10 ** 6 - 1, 0), (G - 1, 10 ** 6, 1), (G, 10 ** 6 + 1, 1), (999, 1, 1), (2000, 2, 1), (2001, 2, 0), (1999, 2, 1), (1, G, 1)): q = drops(C, (0, 1, 1), a=a, b=b); case(f'scale {a} {b}', q, *(model.values(q) if ok else (SCALE,)))
    for n in (2, 3, 199, 200):
        for least in (n - 1, n, n + 1): q = drops(5, [i % 7 for i in range(n)], least=least); case(f'{n} past windows, least {least}', q, *((LEAST,) if not 2 <= least <= 200 else model.values(q)))
    # The same limits for the cells, and [fine]. In the last lines no cell has a day, so that only the refusal shows.
    ones = dict(least=2, weights=(1, 1)); range_('fine', 1, 10 ** 12, lambda v: fields((3, 1), (0, 0, 3), (0, 1, 1), fine=v, a=1000), SCALE, same_=True)
    range_('rain of a cell, cells', 0, C, lambda v: fields((3, v), PAST, PAST), RAIN); range_('rain of a past year, cells', 0, C, lambda v: fields((3, 9), PAST, (v, *PAST[1:]), a=1000), RAIN, same_=True)
    for i in (0, 1): range_(f'weight of cell {i}, cells', 1, G, lambda v: fields((3, 9), PAST, PAST, weights=(v, 7) if i == 0 else (7, v), a=1000), WEIGHT, same_=True)
    range_('a of the cells', 1, 1000, lambda v: fields((90_000, 5), (0, 10, 20), (1, 2, 3), a=v), SCALE); range_('b of the cells', 1, G, lambda v: fields((C, 5), (0, 1, 1), (1, 2, 3), a=1000, b=v), SCALE, same_=True)
    for a, b, ok in ((G, 10 ** 6, 1), (G, 10 ** 6 - 1, 0), (1000, 1, 1), (1001, 1, 0)): q = fields((3,), (0, 1, 1), a=a, b=b, fine=1); case(f'scale of the cells {a} {b}', q, *(model.values(q) if ok else (SCALE,)))
    for n in (2, 3, 199, 200):
        for least in (n - 1, n, n + 1):
            for flat_ in (0, 1): q = fields((5, 5), [i % 7 for i in range(n)], [4] * n, least=least, flat_=flat_); case(f'{n} past windows of cells, least {least}', q, *((LEAST,) if not 2 <= least <= 200 else model.values(q)))
    for flat_ in (0, 1):
        for x in (0, 5, M): case(f'all rains 0, {flat_} {x}', drops(x, (0, 0, 0), flat_=flat_), 0, *((M, 1) if x is M else (0, 0) if flat_ else (M, 4)), 3, 0)
    for less in (0, 1): case(f'1 past window, least 2, {less}', drops(5, (3,), least=2, less=less), 0, M, 3, 1, 1)
    # Days: the first and the last there are, each day of a window, and a day of none.
    one = [(0, [2]), (1, [5]), (84_003, [9]), (84_004, [4])]
    for days in (one, [(-1, [2]), *one[1:]], [*one[:3], (84_005, [4])], [*one, (84_005, [4])]): q = rain((84_004, 84_005), [(0, 1), (1, 2), (84_003, 84_004)], days); case(f'days {days[0][0]} to {days[-1][0]}', q, *((DAY,) if days is not one else model.values(q)))
    for d in range(6):
        for v in (M, 'none'): q = rain((3, 6), [(0, 2), (1, 3)], [(i, [M if i == d and v is M else i * i]) for i in range(7) if i != d or v is M], least=2); case(f'day {d} is {v}', q, 0, M, 1 if d >= 3 else 2, *((2, 2) if d >= 3 else (sum(d not in range(*w) for w in ((0, 2), (1, 3))),) * 2))
    for lengths in ((1, 1, 1), (366, 366, 366), (365, 366, 1)): t = [(0, lengths[0]), (366, 366 + lengths[1]), (732, 732 + lengths[2])]; q = rain(t[2], [t[0], t[1], (5, 6)], [(i, [i * i % 97]) for i in range(1100)]); case(f'windows of {lengths} days', q, *model.values(q))
    for f in (0, 84_003, 84_004): q = green([(0, 366), (f and f - 5, 84_005) if f else (0, 366)], [f], [(1, [shot(.4)])], inside='start', least=1, flat=1); case(f'an image on {f}', q, *model.values(q)); case(f'the last day of a window, {f}', green([(f, f + 1)], [f], [(1, [shot(.4)])], inside='start', least=1, flat=1), 0, 0, 0, 1, 0)
    for f in (84_004, 84_003, 84_001, 84_000, 83_997): q = green([(83_990, 84_005)], [f], [(1, [shot(.4)])], inside=4, least=1, flat=1); case(f'the end of time, {f}', q, *model.values(q))
    # The largest numbers.
    for less in (0, 1):
        for a, b in ((1, 1), (1000, 1), (G, 10 ** 6), (G, G), (1, G)):
            for x, p in ((C, (0, 0, 1)), (0, (C, C, C - 1)), (C, (C, C, 0)), (C, (0,) * 199 + (1,)), (0, (C,) * 199 + (C - 1,)), (1, (0, 1, 2)), (C, (C - 1, C, C))): q = drops(x, p, less=less, a=a, b=b, cells=(G,)); case(f'large {x} {len(p)} {a} {b}', q, *model.values(q))

def small():
    """All small questions of some forms, so that ties, halves, equal values and roots without a remainder are among them."""
    global group; group = 'small'
    for p in itertools.combinations_with_replacement(range(5), 3):
        for x in range(6):
            for less in (0, 1):
                for a, b in ((1, 1), (2, 1), (1, 2), (3, 2)): q = drops(x, p, less=less, a=a, b=b); case('rain', q, *model.values(q))
    for p in itertools.combinations_with_replacement((0, 1, 3), 2):
        for o in ((0, 2), (1, 1), (1, M)):
            for x, y in itertools.product((0, 1, 4, M), repeat=2):
                for k in EVERY_CELL: q = fields((x, y), p, o, least=2, **k); case('cells', q, *model.values(q))
    values_ = (M, .2, .6, .4)
    for l in itertools.product(values_, repeat=3):
        for c in itertools.product((0, 1), repeat=3):
            for k in (dict(), dict(past_clouds=1), dict(clouds=1), dict(clouds=2), dict(past_clouds=1, flat=1, least=1), dict(least=3)): q = series([shot(v, c) for v, c in zip(l, c)], **k); case('green', q, *model.values(q))
    for red, near, third in itertools.product((M, *range(-2, 4)), repeat=3):
        for k in EVERY[::111]: q = series([.2, .6, (red, near, third, 0)], lo=-1, hi=3 + 1, **k); case('one image', q, *model.values(q))

def nothing():
    """Lines that are no question."""
    global group; group = 'no question'; R = drops(5, (3, 4)); V = series([.2, .4])
    X = fields((5, 6), (3, 4), (1, 2))
    for q in (R, V, X):
        for i in range(len(q)): case(f'the first {i} words', q[:i], NOTHING)
        case('a word more', [*q, 0], NOTHING); case('M more', [*q, M], NOTHING)
        for i, v in enumerate(q):
            r = model.values([*q[:i], M, *q[i + 1:]]); case(f'M in place {i}', [*q[:i], M, *q[i + 1:]], *r)
            for w in (3, -1, 10 ** 30): p = [*q[:i], w, *q[i + 1:]]; case(f'{w} in place {i}', p, *model.values(p))
    for i, most in ((3, 1), (6, 1), (7, 2), (8, 1), (9, 1), (11, 1), (12, 1), (13, 2), (14, 1)):
        for v in (most + 1, -1, M): p = list(V); p[i] = v; case(f'place {i} is {v}', p, NOTHING)
    for q, i in ((R, 2), (R, 3), (X, 2), (X, 3), (X, 4)):
        for v in (2, -1, M): p = list(q); p[i] = v; case(f'place {i} of kind {q[0]} is {v}', p, NOTHING)
    for q in ([M], [0], [3], [4], [-1], [10 ** 40], [1], [2], [1, M]): case(str(q), q, NOTHING)
    case('no count of days', R[:R.index(1, 12)], NOTHING); case('two cells and one rain', rain((0, 1), [(1, 2)], [(0, [5]), (1, [5])], cells=(1, 1)), NOTHING); case('two cells and one rain, cells', rain((0, 1), [(1, 2)], [(0, [5]), (1, [5])], cells=(1, 1), cell=(0, 9)), NOTHING); case('one shot too few', green([(0, 8)], [0, 8], [(1, [shot(.2)])]), NOTHING)
    case('wrong and out of range', [*rain((0, 1), [(1, 2)], [], a=0), 5], NOTHING); case('an index of 0', [2, 2, *V[2:]], NOTHING)

def chance(n, seed):
    """Questions made by chance, small enough that ties and reasons are common, some of the size of real numbers, and some with one word changed. The answers are those of model.py."""
    global group; r = random.Random(seed); few = lambda *l: r.choice(l)
    def windows(k, last, most): return [(f, f + r.randint(1, most)) for f in (r.randint(0, last) for _ in range(k))]
    for i in range(n):
        group = 'by chance'
        if r.random() < .4:
            days = r.randint(0, 24); c = few(1, 1, 2, 3); top = few(1, 3, 9, 9, 200_000, C); lost = few(0, 0, 0, .03, .2); l = [(d, [M if r.random() < lost else few(0, r.randint(0, top)) for _ in range(c)]) for d in range(days) if r.random() > few(0, 0, .05)]
            least = few(2, 2, 3, r.randint(2, 9)); past = windows(few(1, 2, 3, 4, 6, 8), max(days - 4, 0), 4); a, b = few((100, 1), (100, 1), (1, 1), (2, 1), (1, 3), (1000, 1), (r.randint(1, 1000), r.randint(1, 9)))
            q = rain(few(*windows(3, max(days - 4, 0), 4)), past, l, cells=[few(1, 1, 2, r.randint(1, 9), r.randint(1, G)) for _ in range(c)], least=least, less=few(0, 1), a=a, b=b, flat_=few(0, 1), cell=few(None, (few(0, 1), few(1, 10, 1000, 10 ** 12, r.randint(1, 10 ** 12)))))
        else:
            f = 0; starts = []
            for _ in range(few(0, 1, 2, 4, 6, 9, 12)): starts.append(f); f += few(1, 3, 8, 8, 8, 5)
            m = few(3, 9, 30, 16_000); low = few(0, 0, 0, -3); lost = few(0, 0, .1); cloud = few(0, .3, .6, 1)
            def one(): return *(M if r.random() < lost else r.randint(low, m) for _ in range(3)), M if r.random() < lost / 3 else few(1, 4, 1024, r.randint(0, 65_535)) if r.random() < cloud else few(0, 3, 8)
            q = green(windows(few(1, 2, 3, 5, 8), max(f - 6, 1), few(8, 20)), starts, [(few(0, 1, 1, 2, 7, r.randint(1, G)), [one() for _ in starts]) for _ in range(few(1, 1, 2, 3, 5))], **few(*EVERY), inside=few('start', 1, 4, 4, 5, 8), lo=few(0, 0, -5, 1), hi=few(16_000, m, m - 1), least=few(1, 1, 2, 2, 3), a=few(1, 100, 100, r.randint(1, G)), b=few(1, 1, 3, r.randint(1, 50)))
        if r.random() < .1: j = r.randrange(len(q)); q[j] = few(M, 0, 1, 2, -1, 9, 65_536, G + 1, 84_005, (q[j] or 0) + 1, (q[j] or 0) - 1); group = 'one word changed'
        case(f'{seed}/{i}', q, *model.values(q))

def everything(n=40_000, seed=1): asked.clear(); words(); refusals(); ends(); small(); nothing(); chance(n, seed); return asked
def check(run, n=40_000, seed=1):
    every = everything(n, seed)
    with tempfile.TemporaryDirectory(prefix='scores-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, _, q, _ in every)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[3] != g]; mine = [(g, name) for g, name, q, w in every if g not in ('by chance', 'one word changed', 'small') and text(model.values([None if v == 'M' else int(v) for v in q.split()])) != w]; count = {}
    for x in every: count[x[0]] = count.get(x[0], 0) + 1
    for (g, name, q, w), v in bad[:10]: print(f'WRONG {g}, {name}: {q[:200]}\n  {v[:200]}\n  and not {w[:200]}')
    if mine: print('model.py:', mine[:10])
    print('examples: ' + ', '.join(f'{v} {k}' for k, v in count.items()) + f'; {len(bad)} wrong, {len(mine)} wrong in model.py'); return len(bad) + len(mine)
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
