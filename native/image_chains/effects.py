"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them, as each choice hides some others."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
def kinds():
    """Questions of each kind, made by chance with a fixed seed, all with the layout of the first."""
    r = random.Random(4); D = e.DAY
    def values(what, w, days, k):
        # Every fourth question has bands of 0 and no change by a line, so that p + q = 0 is met, and every fourth one has bands below 0.
        num = lambda: (0, 0) if k % 4 == 0 else (r.randint(-20 if k % 4 == 1 else 1, 40), r.randint(0, 3)); c = lambda: 0 if k % 4 == 0 else r.randint(-4, 4)
        s = lambda: e.sensor([1, 2], [e.forth(3, c(), 2)], [e.back(2, c(), 3)], (-20, 30, 1))
        return e.ask(what, *(e.shot(num(), num(), r.randrange(days) * D + r.randrange(D), 1 + i % 2, (r.choice((0, 0, 4)), r.choice((0, 0, 1)))) for i in range(6)), w=w, zone=r.choice((330, -60)), below=r.randint(0, 1), zero=r.randint(0, 1), a=1000, b=3, sensors=[s(), s()])
    def cells(w, days): return e.cell(*((9 * i + r.randint(0, 4), 4, [r.randint(0, 60) for _ in range(4)]) for i in range(5)), w=w, right=r.randint(1, e.G - 1), up=r.randint(1, e.G - 1), lo=5, hi=50, leave=r.randint(0, 1), days=days, mean=r.randint(0, 1), least=r.randint(1, 9), a=1000, b=3)
    def dates(): return e.dated((3, 1, 2), [(2017, (8, 6, 9)), (2018, (6, 8, 8))], [(e.A0 + r.randrange(0, 700), [r.randint(0, 40) for _ in range(3)]) for _ in range(4)], lists=((8, 9), (6,)), lo=3, hi=35, least=r.choice((0, 600_000)), a=100, b=3, unit=(7, 5))
    for what in (1, 2, 3, 4):
        yield 'values', f'question {what}, steps', [values(what, e.steps(0, 6, 3, 4, k % 3), 7, k) for k in range(16)]
        yield 'values', f'question {what}, one window', [values(what, e.one(0, 5), 7, k) for k in range(16)]
    for days in (0, 1): yield 'cells', f'steps, by days {days}', [cells(e.steps(2, 45, 9, 12, k % 3), days) for k in range(20)]
    yield 'dates', 'two maps, four images', [dates() for _ in range(4)]
# What leads to no other answer. LAYOUT: how many sensors, masks, lines, images and quality numbers there are, whether there are limits, the way of the windows, how many
# pixels, groups and maps, and the kind of a question: another number there is another layout, which the numbers behind it do not have.
# For one window the three numbers behind it have to be 0. `least` is for the days alone. A year of a map is that of its images: any other one is refused, or no image has it.
LAYOUT = {1, 12, 13, 16, 21, 26, 30, 33, 38, 43, 47, *range(50, 102, 9)}
QUIET = {('values', f'question {k}, {w}'): sorted(LAYOUT | more) for k in (1, 2, 3, 4) for w, more in (('steps', set()), ('one window', {4, 5, 6}))} | {
  ('cells', 'steps, by days 0'): [0, 13, 16], ('cells', 'steps, by days 1'): [0, 16], ('dates', 'two maps, four images'): [0, 3, 4, 7, 8, 9, 10, 16, 17, 42, 43]}
def changed(base, missing):
    for i, v in enumerate(base):
        n = 0 if v is None else v
        for w in dict.fromkeys([n + 1, n - 1, n + 4, n - 4, *range(-1, 5), 6, 9, 16, 60, 366, 65_535, 10 ** 6, 5 * 10 ** 8, 10 ** 9, -1000, n + e.DAY, n - e.DAY, n + 3 * e.DAY, n + 365, n - 365, missing]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(folder):
    bad = count = 0; got = {}
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        for program, name, bases in kinds():
            size = len(bases[0]); other = set()
            for base in bases:
                every = list(changed(base, e.N if program == 'dates' else None)); first, *rest = e.answers(folder, program, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0': sys.exit(f'{program} {name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = sorted(set(range(size)) - other)
            if quiet != QUIET.get((program, name)): bad += 1; print(f'{program}, {name}: no effect on the answer: {quiet}, and listed are {QUIET.get((program, name))}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
