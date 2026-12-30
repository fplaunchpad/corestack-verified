"""Made-up questions for image_places_month.py and for the program that it is compared with.

    python3 made_up.py SEED COUNT              the questions, one in a line, and how often each case is among them on standard error
    python3 made_up.py SEED COUNT PROGRAM      the answers of image_places_month.py against those of `PROGRAM IN OUT`; exit code 1 when one differs

The limit of a tree is often exactly the feature of a scene, or a billionth beside it, so a wrong weight, cell or hour gives another leaf.
"""
import collections, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
from math import floor
import image_places_month as s

HOUR = 3_600_000
TWELVE = 12 * HOUR


def words(q):
    way, n = q['windows']
    n = list(n)
    out = [way] + (n + [0] * (5 - len(n)))
    out += [q['x'], q['y'], *q['block'], int(q['degree']), int(q['leave']), q['a'], q['b'], len(q['scenes'])]
    for t, pixel in q['scenes']: out += [t, *pixel]
    out.append(len(q['weather']))
    for t, lists in q['weather']:
        out.append(t)
        for l in lists: out += l
    out.append(len(q['trees']))
    for t in q['trees']:
        if isinstance(t, bytes): out += [-1, len(t), *t]
        else:
            out.append(len(t))
            for node in t: out += [0, *node] if len(node) == 1 else [1, *node]
    return ' '.join('M' if w is None else str(w) for w in out)


def decimal(r, n, digits):
    sign, n = '-' if n < 0 else '', abs(n)
    head, tail = divmod(n, 10 ** digits)
    tail = str(tail).zfill(digits)
    if r.random() < .5: tail = tail.rstrip('0')
    return sign + r.choice(['', '', '0']) + str(head) + ('.' + tail if tail else '')


def as_text(r, nodes):
    """The stored text of a list of nodes."""
    out, waiting = [], [(1, 0, 0, '')]
    while waiting:
        k, i, depth, question = waiting.pop()
        node = nodes[i]
        value = decimal(r, node[0], 6) if len(node) == 1 else r.choice(['3', '1.25', '-0.1234567', '.5', '7.'])
        front = '1) root' if k == 1 else '  ' * depth + f'{k}) {question}'
        out.append(f'{front} {r.randint(0, 99)} {r.choice(["1.5", "0", ".25"])} {value}' + (' (0.1)' if k == 1 else '') + (' *' if len(node) == 1 else ''))
        if len(node) == 4:
            limit = decimal(r, node[1], 9)
            waiting.append((2 * k + 1, node[3], depth + 1, f'{s.NAMES[node[0]]} > {limit}'))
            waiting.append((2 * k, node[2], depth + 1, f'{s.NAMES[node[0]]} <= {limit}'))
    return ('\n'.join(out) + '\n').encode()


def a_place(r, degree, tell):
    """A longitude and a latitude in billionths, from a column and a row between centres."""
    per = 1 if degree else 4
    def one(size, name):
        k = r.choice([0, 1, size - 2, size - 1, -1]) if r.random() < .12 else r.randrange(size - 1)
        kind = r.choice(['centre', 'middle', 'first half', 'second half', 'just behind', 'just before'])
        tell(f'{name}: {kind}')
        if k in (-1, size - 1): tell(f'{name}: an end of the grid')
        parts = 10 ** 9 // per
        rest = {'centre': 0, 'middle': parts // 2, 'first half': r.randrange(1, parts // 2), 'second half': r.randrange(parts // 2 + 1, parts), 'just behind': r.choice([1, 2]), 'just before': parts - r.choice([1, 2])}[kind]
        return k, k * parts + parts // 2 + rest
    _, x = one(360 * per, 'column')
    _, y = one(150 * per, 'row')
    x, y = x - 180 * 10 ** 9, 90 * 10 ** 9 - y
    if x < 0: tell('west')
    if y < 0: tell('south')
    if abs(x) >= 179 * 10 ** 9: tell('within a degree of 180')
    if r.random() < .02: x = r.choice([-1, 1]) * 180 * 10 ** 9; tell('at 180')
    if r.random() < .02: y = r.choice([-1, 1]) * 60 * 10 ** 9; tell('at 60')
    return min(max(x, -180 * 10 ** 9), 180 * 10 ** 9), min(max(y, -60 * 10 ** 9), 60 * 10 ** 9)


def a_block(r, needed, tell):
    """A block with the cells that are needed, as (column, row) of GLDAS, and at times without one of them."""
    c0, c1 = min(c for c, _ in needed), max(c for c, _ in needed)
    r0, r1 = min(c for _, c in needed), max(c for _, c in needed)
    if r.random() < .5:
        c0 -= r.choice([0, 1, 2]); r0 -= r.choice([0, 1, 2]); c1 += r.choice([0, 1, 2]); r1 += r.choice([0, 1])
        tell('a block with more cells')
    if r.random() < .06:
        side = r.randrange(4); tell('a block that misses a side')
        if side == 0: c0 += 1
        if side == 1: r0 += 1
        if side == 2: c1 -= 1
        if side == 3: r1 -= 1
    c0, r0 = min(max(c0, 0), 1439), min(max(r0, 0), 599)
    c1, r1 = max(min(c1, 1439), c0), max(min(r1, 599), r0)
    return c0, r0, c1 - c0 + 1, r1 - r0 + 1


def some_windows(r, tell):
    way = r.choice([0, 0, 1, 1, 2, 3, 3])
    tell(('one window', 'months', 'a year', 'steps')[way])
    if way == 0:
        a = r.randrange(0, 80_000); return way, [a, a + r.choice([0, 1, 5, 31])]
    if way == 1: return way, [r.randrange(1970, 2198), r.randrange(1, 13), r.choice([1, 2, 3, 14])]
    if way == 2: return way, [r.randrange(1970, 2199)]
    a = r.randrange(0, 80_000); return way, [a, a + r.randrange(0, 40), r.choice([5, 8, 14, 16]), r.choice([1, 8, 16, 20]), r.randrange(3)]


def a_question(r, tell):
    q = {'windows': some_windows(r, tell), 'degree': r.random() < .4, 'leave': r.random() < .6}
    tell('whole degrees' if q['degree'] else 'quarters'); tell('leave' if q['leave'] else 'none')
    q['x'], q['y'] = a_place(r, q['degree'], tell)
    q['a'], q['b'] = r.choice([(1, 1), (1, 1000), (10, 7), (1, 10 ** 4), (10 ** 9, 10 ** 9), (3, 2), (10 ** 9, 1)])
    cells = s.four_cells(q['x'], q['y'], q['degree'])
    tell(f'{len(cells)} cells with a weight')
    needed = {p for c, w, _ in cells for p in s.stored_cells(c, w, q['degree'])}
    q['block'] = c0, r0, width, height = a_block(r, needed, tell)
    # The scenes and the images: near the ends of the windows, and 12 hours beside each other.
    both = s.windows(*q['windows'])
    ends = [d * s.DAY for w in both for d in w] or [q['windows'][1][0] * s.DAY]
    times, scenes = set(), []
    for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4])):
        t = r.choice(ends) + r.choice([0, -1, 1, r.randrange(-5 * s.DAY, 5 * s.DAY), r.randrange(0, 3 * s.DAY)])
        if scenes and r.random() < .3: t = scenes[-1][0] + r.choice([0, 1, 20_000, TWELVE, s.DAY])
        t = max(0, min(t, 10 ** 13))
        pixel = [r.choice([0, 1, 65_535, r.randrange(65_536), r.randrange(5000, 20_000)]) for _ in range(8)]
        if r.random() < .1: pixel[r.randrange(8)] = None; tell('a scene with a missing number')
        scenes.append((t, pixel))
        for _ in range(r.choice([0, 1, 1, 2, 3])): times.add(t + r.choice([-TWELVE, -TWELVE - 1, TWELVE, TWELVE - 1, 0, r.randrange(-TWELVE, TWELVE), r.randrange(-s.DAY, s.DAY)]))
    if r.random() < .3: times.add(r.randrange(10 ** 13))
    times = sorted(t for t in times if 0 <= t <= 10 ** 13)
    r.shuffle(scenes); q['scenes'] = scenes
    holes = r.choice(['no hole', 'no hole', 'the same holes in all images', 'holes of each image', 'holes only in cells of weight 0', 'a whole image', 'nearly all'])
    if q['degree'] and len(times) > 1 and r.random() < .9: holes = 'holes of each image'
    if times: tell(holes)
    fixed = [r.random() < .35 for _ in range(width * height)]
    if holes == 'holes only in cells of weight 0':
        fixed = [(c0 + i % width, r0 + i // width) not in needed for i in range(width * height)]
        if any(fixed) and times: tell('a cell of weight 0 that is missing')
    size = r.choice([3, 1000, 10 ** 9, 10 ** 12, 10 ** 18])
    q['weather'] = []
    for t in times:
        empty = holes == 'a whole image' and r.random() < .5
        one = r.randrange(17)
        lists = []
        for i in range(17):
            l = [r.randint(-size, size) for _ in range(width * height)]
            if holes == 'nearly all': l = [n if r.random() < .15 else None for n in l]
            if holes == 'holes of each image': l = [n if r.random() < .75 else None for n in l]
            if holes in ('the same holes in all images', 'holes only in cells of weight 0'): l = [None if f else n for n, f in zip(l, fixed)]
            if empty: l = [None] * len(l)
            lists.append(l)
        q['weather'].append((t, lists))
    # The trees.
    known = []
    for t0, pixel in scenes:
        day = [l for t, l in q['weather'] if t0 - TWELVE <= t < t0 + TWELVE]
        try: numbers = [s.quantity([l[i] for l in day], q['block'], cells, q['degree'], q['leave'], 'image') for i in range(17)] if day else [None] * 17
        except IndexError: numbers = [None] * 17
        for f in range(1, 26):
            if None in pixel or None in numbers: break
            known.append((f, s.features(pixel, [n / s.BILLION for n in numbers])[f]))
    def a_split():
        if known and r.random() < .85:
            f, v = r.choice([k for k in known if k[0] >= 9] if r.random() < .8 else known)
            limit = floor(v * s.BILLION) + r.choice([0, 0, 0, 1, -1])
            tell('a limit exactly at a feature' if F(limit, s.BILLION) == v else 'a limit beside a feature')
        elif scenes and r.random() < .3:
            f, pixel = 0, r.choice(scenes)[1]
            b4, b5 = pixel[3] or 0, pixel[4] or 0
            v = (2 * b5 + 1 - ((2 * b5 + 1) ** 2 - 8 * (b5 - b4)) ** .5) / 2
            limit = r.choice([round(v * 10 ** 9), b5 * 10 ** 9 + 5 * 10 ** 8, 10 ** 9]); tell('the root')
        else: f, limit = r.randrange(26), r.choice([0, r.randint(-10 ** 9, 10 ** 9), r.randint(-10 ** 18, 10 ** 18)])
        return f, max(-10 ** 18, min(limit, 10 ** 18))
    def a_leaf(): return (r.choice([r.randint(0, 10 ** 8), r.randint(-10 ** 9, 10 ** 9), 0, 1, 5 * 10 ** 5]),)
    q['trees'] = []
    for _ in range(r.choice([1, 1, 2, 3, 7])):
        nodes = [None]; open_ = [0]
        for _ in range(r.choice([0, 1, 1, 2, 4])):
            i = open_.pop(r.randrange(len(open_))); f, limit = a_split(); n = len(nodes)
            nodes += [None, None]; to = [n, n + 1]; r.shuffle(to); nodes[i] = (f, limit, *to); open_ += to
        for i in open_: nodes[i] = a_leaf()
        if r.random() < .4: q['trees'].append(as_text(r, nodes)); tell('a tree as text')
        else: q['trees'].append(nodes); tell('a tree as nodes')
    return q


# --- the faults ----------------------------------------------------------------------------------------------------------------------------------------------------

def put(l, i, v): l = list(l); l[i] = v; return l


def fault_window(r, q):
    q['windows'] = r.choice([(0, [5, 4]), (0, [-1, 3]), (0, [0, 84_006]), (1, [2000, 13, 1]), (1, [2000, 0, 1]), (1, [1969, 5, 1]), (1, [2200, 1, 1]), (1, [2199, 12, 1]), (1, [2199, 11, 2]), (1, [1970, 1, 10 ** 30]), (2, [2199]), (2, [1969]),
                             (3, [0, 5, 0, 1, 0]), (3, [0, 5, 367, 1, 0]), (3, [0, 5, 1, 0, 1]), (3, [0, 5, 1, 367, 1]), (3, [9, 5, 1, 1, 1]), (3, [84_000, 84_005, 1, 1, 1]), (3, [-1, 5, 1, 1, 1])])
def fault_size(r, q):
    k = r.randrange(5)
    if k == 0: q['windows'] = r.choice([(1, [1990, 1, 0]), (1, [1990, 1, 1001]), (1, [1990, 1, -3]), (3, [0, 1000, 1, 1, 0]), (3, [0, 84_005, 1, 1, 2])])
    elif k < 4: q['scenes'] = q['scenes'] + [(5, [1] * 8)] * (401 - len(q['scenes']))
    else:
        q['block'] = (*q['block'][:2], 1, 1); q['weather'] = [(t, [[1]] * 17) for t in range(5001)]
def fault_scene(r, q):
    q['scenes'] = q['scenes'] + [(r.choice([0, 7]), put([1] * 8, r.randrange(8), r.choice([-1, 65_536, 10 ** 20])))]
def fault_time(r, q):
    if q['weather'] and r.random() < .6:
        t, l = r.choice(q['weather']); k = r.randrange(3)
        if k == 0: q['weather'] = q['weather'] + [(q['weather'][-1][0], l)]
        elif k == 1: q['weather'] = [(-1, l)] + q['weather']
        else: q['weather'] = q['weather'] + [(10 ** 13 + 1, l)]
    else: q['scenes'] = [(r.choice([-1, 10 ** 13 + 1]), [1] * 8)] + q['scenes']
def fault_position(r, q):
    if r.random() < .5: q['x'] = r.choice([-1, 1]) * (180 * 10 ** 9 + r.choice([1, 10 ** 9]))
    else: q['y'] = r.choice([-1, 1]) * (60 * 10 ** 9 + r.choice([1, 10 ** 10]))
def fault_block(r, q):
    k = r.randrange(6); c, w, width, height = q['block']
    if k == 0: q['block'] = -1, w, width, height
    elif k == 1: q['block'] = c, -1, width, height
    elif k == 2: q['block'] = 1441 - width, w, width, height
    elif k == 3: q['block'] = c, 601 - height, width, height
    else:
        q['block'] = (c, w, 0, height) if k == 4 else (c, w, 0, 0); q['weather'] = [(t, [[]] * 17) for t, _ in q['weather']]
        if r.random() < .3 and len(q['weather']) < 2:
            q['block'] = r.choice([(0, 0, 401, 1), (0, 0, 1, 401)]); q['weather'] = [(t, [[1] * 401] * 17) for t, _ in q['weather']]
def fault_weather(r, q):
    cells = q['block'][2] * q['block'][3]
    if not q['weather']: q['weather'] = [(3, [[4] * cells for _ in range(17)])]
    if cells < 1: return
    i = r.randrange(len(q['weather'])); t, l = q['weather'][i]; j = r.randrange(17)
    q['weather'] = put(q['weather'], i, (t, put(l, j, put(l[j], r.randrange(cells), r.choice([-1, 1]) * (10 ** 18 + r.choice([1, 10 ** 5]))))))
def fault_cells(r, q):
    c, w, width, height = q['block']
    q['block'] = ((c + 20) % (1440 - width), w, width, height) if r.random() < .5 else (c, (w + 20) % (600 - height), width, height)
def fault_tree(r, q):
    bad = r.choice([None, 'many', [], [(1, 0, 1, 1), (4,), (5,)], [(1, 0, 1, 2), (4,)], [(26, 0, 1, 2), (4,), (5,)], [(-1, 0, 1, 2), (4,), (5,)], [(1, 10 ** 18 + 1, 1, 2), (4,), (5,)], [(4,), (5,)], [(1, 0, 0, 1), (4,)], [(10 ** 9 + 1,)],
                    [(1, 0, 1, 2), (4,), (-10 ** 9 - 1,)], b'', b'1) root 1 1 1 (1) *', b'1) root 1 1 1 (1)\n', b'1) root 1 1 1 (1) *\n\n', b' 1) root 1 1 1 (1) *\n', b'1) root 1 1 1.0000000 (1) *\n', b'1) root 1 1 1 1 *\n',
                    b'1) root 1 1 1 (1)\n  2) NDVI <= 0.5 1 1 1 *\n  3) NDVI > 0.50 1 1 1 *\n', b'1) root 1 1 1 (1)\n  2) Ndvi <= 0.5 1 1 1 *\n  3) Ndvi > 0.5 1 1 1 *\n', b'1) root 1 1 1 (1)\n  3) NDVI > 0.5 1 1 1 *\n  2) NDVI <= 0.5 1 1 1 *\n',
                    b'1) root 1 1 1 (1)\n  2) NDVI <= 0.5000000000 1 1 1 *\n  3) NDVI > 0.5000000000 1 1 1 *\n', b'1) root 1 1 1 (1)\n 2) NDVI <= 0.5 1 1 1 *\n 3) NDVI > 0.5 1 1 1 *\n', b'1) root . 1 1 (1) *\n', b'1) root 1 1 1e3 (1) *\n'])
    if bad is None: q['trees'] = []
    elif bad == 'many': q['trees'] = [[(1,)]] * 1001
    else: q['trees'] = put(q['trees'] + [None], r.choice([-1, 0]) if q['trees'] else 0, bad); q['trees'] = [t for t in q['trees'] if t is not None]
def fault_scale(r, q): q[r.choice('ab')] = r.choice([0, -1, 10 ** 9 + 1])


FAULTS = [fault_window, fault_size, fault_scene, fault_time, fault_position, fault_block, fault_weather, fault_cells, fault_tree, fault_scale]


def questions(seed, count):
    """The lines and the cases of each."""
    r = random.Random(seed)
    pairs = [(f, g) for f in FAULTS for g in FAULTS]
    for i in range(count):
        cases = set(); q = a_question(r, cases.add)
        if i % 4 == 3:
            f, g = pairs[i // 4 % 100]
            cases = {f'fault {f.__name__[6:]}' + (f' and {g.__name__[6:]}' if f != g else ' alone')}
            for h in (g, f) if f != g else (f,): h(r, q)
            c = q['block'][2] * q['block'][3]
            q['weather'] = [(t, [(list(l) + [1] * max(c, 0))[:max(c, 0)] for l in lists]) for t, lists in q['weather']]
        line = words(q)
        if r.random() < .005:
            w = line.split(); k = r.randrange(len(w)); line = ' '.join(r.choice([w[:-1], w + ['0'], w[:k] + ['x'] + w[k + 1:], w[:k] + w[k + 1:]])); cases = {'a word more or less'}
        yield line, cases


if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    made = list(questions(seed, count)); often = collections.Counter(c for _, cases in made for c in cases)
    if len(sys.argv) == 3:
        for line, _ in made: print(line)
        for c, n in sorted(often.items()): print(n, c, file=sys.stderr)
        sys.exit()
    with tempfile.TemporaryDirectory() as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
        i.write_text(''.join(line + '\n' for line, _ in made)); subprocess.run([sys.argv[3], i, o], check=True, stdout=subprocess.DEVNULL); got = o.read_text().split('\n')[:-1]
    want = [s.answer(line) for line, _ in made]
    assert len(got) == len(want)
    wrong = [i for i in range(count) if got[i] != want[i]]
    for i in wrong[:10]: print('DIFFERENT', i, sorted(made[i][1]), 'program', got[i][:200], 'second', want[i][:200], 'question', made[i][0][:1500])
    kinds = collections.Counter('refused ' + w if ' ' not in w and w != '0' else 'no window' if w == '0' else 'figures' if '0' in w.split()[2::4] else 'no figure' for w in want)
    first = sum(w != s.answer(line, 'cell') for w, (line, _) in zip(want, made))
    for c, n in sorted({**often, **kinds}.items()): print(f'{n:7} {c}')
    print(f'{count} questions, {len(wrong)} different. With the mean over the images for each cell first {first} answers would be other ones.')
    if count >= 1000 and first < 10: print('too few questions tell the two orders apart'); sys.exit(1)
    sys.exit(bool(wrong))
