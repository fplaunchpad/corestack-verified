"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them, as each choice hides some others."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
def question(r, k, w, side, scenes, weather):
    """One tree for each of the 26 features, with leaves that tell all of them apart. The limits are near to what the numbers of the question give."""
    n = side * side; part = lambda: [None] * n if k % 4 > 1 and r.random() < .1 else [r.randint(0, 9) for _ in range(n)]; H = e.HOUR; days = 3 if weather > 4 else 2
    stored = [[(r.randint(1, 9)) for _ in range(8)] for _ in range(scenes)]; limits = [r.randint(-3, 8) * e.G // 10, 0, 0, 0, 0, 0, 0, 5 * e.G, 149_010_000_000 + r.randint(0, 9) * 3_418_020, *(r.randint(3, 6) for _ in range(17))]
    return e.ask([((i % days) * e.DAY + r.randint(3, 17) * H, v) for i, v in enumerate(stored)], [((i * 12 + 6) * H, [[part() for _ in range(4)] for _ in range(17)]) for i in range(weather)],
        [[(f, limits[f], 1, 2), 2 ** f, 0] for f in range(26)], w, right=r.randint(1, e.G - 1), up=r.randint(1, e.G - 1), leave=k % 2, a=1000, b=3, side=side)
def kinds():
    r = random.Random(4)
    yield 'steps, side 1', [question(r, k, e.steps(0, 6, 3, 4, k % 3), 1, 4, 5) for k in range(8)]
    yield 'one window, side 2', [question(r, k, e.one(0, 2), 2, 2, 3) for k in range(8)]
    yield 'months, side 1', [question(r, k, [1, 1970, 1, 1, 0, 0], 1, 3, 3) for k in range(8)]
def layout(scenes, weather, side, trees=26):
    """The numbers that say how many things follow, and the kind of a node: another one is another layout, which the numbers behind it do not have.
    With another one alone of the two nodes that a split names, a node is named twice or not at all, and the tree is refused."""
    o = 13 + 9 * scenes; p = o + 1 + weather * (1 + 68 * side ** 2); return {0, 11, 12, o, p, *(p + 1 + 10 * i + j for i in range(trees) for j in (0, 1, 4, 5, 6, 8))}
# For one window the three numbers behind it have to be 0, and so have the two behind the months.
QUIET = {'steps, side 1': layout(4, 5, 1), 'one window, side 2': layout(2, 3, 2) | {3, 4, 5}, 'months, side 1': layout(3, 3, 1) | {4, 5}}
def changed(base):
    for i, v in enumerate(base):
        n = 0 if v is None else v
        for w in dict.fromkeys([n + 1, n - 1, n + 4, n - 4, *range(-1, 4), 9, 2 * n, 1970, 10 ** 6, 5 * 10 ** 8, 10 ** 9, 2 * 10 ** 11, -10 ** 11, n + e.DAY, n - e.DAY, n + e.DAY // 2, n - e.DAY // 2, n + 7 * e.HOUR, n - 7 * e.HOUR, None]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        for name, bases in kinds():
            size = len(bases[0]); other = set()
            for base in bases:
                every = list(changed(base)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0': sys.exit(f'{name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = set(range(size)) - other
            if quiet != QUIET[name]: bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(quiet - QUIET[name])}; listed, and with an effect: {sorted(QUIET[name] - quiet)}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
