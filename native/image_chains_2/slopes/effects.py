"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them, as each choice hides some others."""
import importlib.util, pathlib, random, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; s = importlib.util.spec_from_file_location('slopes_examples', here / 'examples.py'); e = importlib.util.module_from_spec(s); s.loader.exec_module(e)
def kinds():
    r = random.Random(4); near = lambda: dict(west=0, east=r.choice((103, 104, 105)), south=0, north=r.choice((9, 13, 18)), own=r.randint(-9, 9), row=r.randint(57_600, 66_000), top=10 ** 6 // 3 + r.randint(-9, 9), under=10 ** 6)
    yield 'slope', [e.slope(**near()) for _ in range(12)]
    image = lambda: e.image(t=(e.JULY + r.choice((0, 5, 363))) * e.DAY + r.randint(0, 9), share=r.randint(36, 39), qa=r.choice((0, 1)), b3=r.randint(1, 9), b4=(b := r.randint(5, 9)), b8=b + r.randint(1, 5))
    yield 'label', [e.label(5 + i % 2, [image(), image()], first=e.slope(**near())) for i in range(12)]
# How many images follow is another layout.
QUIET = {'slope': {0}, 'label': {0, 16}}
def changed(base):
    for i, v in enumerate(base):
        n = 0 if v is None else v
        for w in dict.fromkeys([n + 1, n - 1, n + 4, n - 4, *range(-1, 7), 40, 330, 1024, 2048, 2 * n, n // 2, 10 * n, n + 200, n - 200, n + 2 * e.DAY, n - 2 * e.DAY, 60 * e.G, e.G, None]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        for name, bases in kinds():
            other = set()
            for base in bases:
                every = list(changed(base)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if first.split()[0] != '0': sys.exit(f'{name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = set(range(len(bases[0]))) - other
            if quiet != QUIET[name]: bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(quiet - QUIET[name])}; listed, and with an effect: {sorted(QUIET[name] - quiet)}')
    print(f'slopes, effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
