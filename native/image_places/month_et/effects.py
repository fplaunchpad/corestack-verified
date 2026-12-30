"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them, as each choice hides some others."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
LIMITS = [0, 0, 0, 0, 0, 0, 0, 5 * e.G, 149_025_000_000, *[9 * e.G // 2] * 17]
def question(r, n, w, degree, scenes, days):
    """One tree for each of the 26 features, with leaves that tell all of them apart. The limits are near to what the numbers of the question give, and each cell counts."""
    size = 64 if degree else 16; number = lambda: e.M if n % 4 > 1 and r.random() < .1 else r.randint(0, 9) * e.G; x, y = r.randint(77_950, 78_120), r.randint(13_380, 13_490)
    stored = [((i % len(days)) * e.DAY + r.randint(3, 17) * e.HOUR, [r.randint(1, 9) for _ in range(8)]) for i in range(scenes)]; weather = [(d * e.DAY + (6 + i) * e.HOUR, [[number() for _ in range(size)] for _ in range(17)]) for i, d in enumerate(days)]
    if degree and n % 4 > 1: far = r.choice((0, 4, 32, 36)); weather = [(t, [[e.M if i - far in {8 * a + b for a in range(4) for b in range(4)} else v for i, v in enumerate(l)] for l in lists]) for t, lists in weather]    # a cell without a number
    trees = [[(f, LIMITS[f] + r.randint(-3, 3) * (0 if f in (1, 2, 3, 5, 6) else e.G // 10 if f != 8 else 1_000_000), 1, 2), 2 ** f, 0] for f in range(26)]
    return e.ask(stored, weather, trees, w, (x * 10 ** 6 + r.randint(-9, 9), y * 10 ** 6), (1028, 304, 8, 8) if degree else (1030, 304, 4, 4), degree, n % 2, 1000, 3)
def kinds():
    r = random.Random(4)
    yield 'steps, quarter', [question(r, n, e.steps(0, 6, 3, 4, n % 3), 0, 3, (0, 1)) for n in range(24)]
    yield 'one window, degree', [question(r, n, e.one(0, 2), 1, 2, (0,)) for n in range(24)]
    yield 'months, quarter', [question(r, n, [1, 1970, 1, 1, 0, 0], 0, 2, (0,)) for n in range(24)]
def layout(scenes, images, size, trees=26):
    """The kind of the windows, the numbers that say how many things follow, the width and height of the block, and the kind of a node: another one is another layout, which the numbers behind it do not
    have. With another one alone of the two nodes that a split names, a node is named twice or not at all, and the tree is refused."""
    o = 17 + 9 * scenes; p = o + 1 + images * (1 + 17 * size); return {0, 10, 11, 16, o, p, *(p + 1 + 10 * i + j for i in range(trees) for j in (0, 1, 4, 5, 6, 8))}
# For one window the three numbers behind it have to be 0, and so have the two behind the months. With `degree` the block has the four cells alone, so it cannot begin elsewhere.
# With `quarter` the block is too small for the other grid, and 12 of its 16 cells do not count.
def few(scenes, images): return {12} | {17 + 9 * scenes + 1 + i * (1 + 17 * 16) + 1 + 16 * k + c for i in range(images) for k in range(17) for c in range(16) if c not in (5, 6, 9, 10)}
QUIET = {'steps, quarter': layout(3, 2, 16) | few(3, 2), 'one window, degree': layout(2, 1, 64) | {3, 4, 5, 8, 9}, 'months, quarter': layout(2, 1, 16) | few(2, 1) | {4, 5}}
def changed(base, skip):
    for i, v in enumerate(base):
        if i in skip: continue
        n = 0 if v is None else v
        for w in dict.fromkeys([e.E18, -e.E18, None] if 17 + 9 * base[16] < i < len(base) - 261 and abs(n) < 10 ** 11 and (v is None or n % e.G == 0) else [n + 1, n - 1, n + 4, n - 4, *range(-1, 4), 9, 2 * n, 1970, 65_535, e.G, n + e.G, n - e.G, n + e.G // 4, n - e.G // 4, n + 3 * 10 ** 7, n - 3 * 10 ** 7, n + e.DAY, n - e.DAY, n + 7 * e.HOUR, n - 7 * e.HOUR, None]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        for name, bases in kinds():
            size = len(bases[0]); other = set(); want = QUIET[name]
            for n, base in enumerate(bases):
                done = other | (want if n > 7 else set())
                if len(done) == size: break
                every = list(changed(base, done)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0': sys.exit(f'{name}: {first} for {base[:40]}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = set(range(size)) - other
            if quiet != want: bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(quiet - want)[:40]}; listed, and with an effect: {sorted(want - quiet)[:40]}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
