"""Made-up questions with gaps in some images only, answered by the proved program and by second.py. compare.py FOLDER SEED COUNT, with FOLDER that holds the program.
It counts how many questions tell the two orders of the means apart, in the exact value of a quantity and in the answer."""
import collections, os, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import second as s
G, DAY, HALF = s.G, s.DAY, s.HALF
def tree(r, cuts, deep=0):
    """A tree as a list of nodes. cuts gives a feature and a limit."""
    nodes = [None]
    def fill(i, d):
        if d >= 4 or (d and r.random() < .25): nodes[i] = (r.randint(-3_000_000, 90_000_000),); return
        f, l = cuts(r); a = len(nodes); nodes.extend([None, None]); order = [a, a + 1]; r.shuffle(order); nodes[i] = (f, l, *order)
        for c in (a, a + 1): fill(c, d + 1)
    fill(0, 0); return nodes
def question(r):
    degree, leave = r.random() < .65, r.random() < .7; per, n = (1, 4) if degree else (4, 1); step = G // per
    k, row = r.randint(240, 280), r.randint(52, 82)
    if not degree: k, row = 4 * k + r.randint(0, 3), 4 * row + r.randint(0, 3)
    # C = k + right, L = row + down, in billionths of a degree
    part = lambda: r.choice((0, 0, r.randrange(step), step // 2, 1, step - 1)); x = (2 * k + 1) * step // 2 - 180 * G + part(); y = 90 * G - (2 * row + 1) * step // 2 - part()
    q = dict(x=x, y=y, degree=degree, leave=leave); used = [c for c, w in s.place(q) if w]; spare = r.random() < .5
    if spare: used = [c for c, _ in s.place(q)]
    a, b = min(i for i, _ in used) * n, min(j for _, j in used) * n; w, h = (max(i for i, _ in used) + 1) * n - a, (max(j for _, j in used) + 1) * n - b
    e = r.choice((0, 0, 1)); q['block'] = (a - e, b, w + e, h + r.choice((0, 0, 1))); w, h = q['block'][2:]
    days = r.choice((1, 1, 2, 3)); from_ = r.randint(0, 20000); q['windows'] = (0, from_, from_ + days, 0, 0, 0)
    q['scenes'] = [(max(0, from_ * DAY + r.choice((0, days * DAY - 1, days * DAY, -1, r.randrange(days * DAY), r.randrange(days * DAY)))), [None if r.random() < .01 else r.choice((r.randint(5000, 30000), r.randint(0, 5), 65535)) for _ in range(8)]) for _ in range(r.choice((1, 1, 1, 2, 3)))]
    if r.random() < .1: q['scenes'].append(q['scenes'][0])
    times = set()
    for t, _ in q['scenes']:
        for _ in range(r.choice((1, 2, 2, 3))): times.add(t + r.choice((-HALF, -HALF - 1, HALF - 1, HALF, r.randrange(-HALF, HALF), r.randrange(-HALF, HALF))))
    times = sorted(t for t in times if t >= 0); size = w * h; gap = r.choice((.05, .3, .7, .95)); images = []; same = r.random() < .15; big = r.choice((20, 1000, G))
    for t in times:
        full = r.random() < .3; none = set() if r.random() < .7 else {r.choice([c for c, _ in s.place(q)])}     # an image with none of the numbers of one cell
        lists = []
        for _ in range(17):
            l = [None if not full and r.random() < gap else r.randint(-big, big) * r.choice((1, 1, 3)) for _ in range(size)]
            if r.random() < .6 and len(times) > 1 and all(v is None for v in l): l[r.randrange(size)] = r.randint(-big, big)
            for i, j in none:
                for d in range(n):
                    for f in range(n):
                        u, v = n * i + d - q['block'][0], n * j + f - b
                        if 0 <= u < w and 0 <= v < h: l[v * w + u] = None
            lists.append(l)
        images.append((t, lists))
    # At most three images with gaps in a quantity would leave few figures: the last image is filled in some questions.
    if images and r.random() < .75:
        m = r.randrange(len(images)); images[m] = (images[m][0], [[r.randint(-big, big) if v is None and r.random() < .9 else v for v in l] for l in images[m][1]])
    q['weather'] = images; near = []
    for t, z in q['scenes']:
        for order in ('images last', 'cells last'):
            for parts in ('alike', 'code'):
                for f, v in enumerate(s.quantities(q, t, order, parts) or ()):
                    if v is not None: near.append((f + 9, s.math.floor(v) + r.choice((-1, 0, 0, 1))))
    def cuts(r):
        if near and r.random() < .8: return r.choice(near)
        f = r.randrange(9); return f, r.choice((r.randint(-G, G), r.randint(0, 40000) * G, 0))
    q['trees'] = [tree(r, cuts) for _ in range(r.choice((1, 2, 5)))]; q['a'], q['b'] = r.choice(((1, 1), (1, 10 ** 4), (3, 7), (1, 2))); return q
def run(program, lines):
    with tempfile.TemporaryDirectory(prefix='review-') as t:
        t = pathlib.Path(t); (t / 'in').write_text('\n'.join(lines) + '\n'); subprocess.run([program, str(t / 'in'), str(t / 'out')], check=True, stdout=subprocess.DEVNULL); return (t / 'out').read_text().splitlines()
if __name__ == '__main__':
    folder, seed, count = pathlib.Path(sys.argv[1]), *map(int, sys.argv[2:4]); r = random.Random(seed); qs = [question(r) for _ in range(count)]; got = run(folder / 'image_places_month_et', [s.line(q) for q in qs]); n = collections.Counter(); wrong = 0
    for q, g in zip(qs, got, strict=True):
        want = s.answer(q); n['questions'] += 1; side = 'side 4' if q['degree'] else 'side 1'; n[side] += 1; n['leave' if q['leave'] else 'none'] += 1
        n['refused'] += len(want) == 1; n['with a figure'] += len(want) > 1 and want[2] == 0; n['a corner of weight 0'] += any(w == 0 for _, w in s.place(q))
        n['the other order gives another answer, ' + side] += s.answer(q, 'cells last') != want; n['the weights of code give another answer'] += s.answer(q, parts='code') != want
        n['the other order gives another quantity'] += any(s.quantities(q, t) != s.quantities(q, t, 'cells last') for t, _ in q['scenes'])
        if s.show(want) != g:
            wrong += 1
            if wrong < 4: print('asked', s.line(q)[:1500], '\n rule', s.show(want), '\n program', g)
    for k, v in sorted(n.items()): print(f'{v:7} {k}')
    print(wrong, 'of', count, 'differ'); sys.exit(wrong > 0)
