"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number has an
effect when it has one in one of them, as each choice hides some others."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
def kinds():
    """Questions of each kind, made by chance with a fixed seed, all with the layout of the first: five images and a block of 3 by 3 around the four cells."""
    r = random.Random(4)
    def pet(spot, block, w, days):
        return e.ask(spot, block, *((9 * i + r.randint(0, 4), 4, [r.randint(0, 60) for _ in range(9)]) for i in range(5)), w=w, lo=5, hi=50, leave=r.randint(0, 1), days=days, mean=r.randint(0, 1), least=r.randint(1, 9), a=1000, b=3)
    for days in (0, 1):
        yield f'a point, steps, by days {days}', [pet(e.point(78_050_000, 13_400_000, 10 ** 6), (61_420, 18_383, 3, 3), e.steps(2, 45, 9, 12, k % 3), days) for k in range(10)]
        yield f'a grid, one window, by days {days}', [pet(e.grid(78_049_800, 13_401_000, 100, 10 ** 6, 3, 12), (61_421, 18_382, 3, 3), e.one(r.choice((2, 12, 20)), r.choice((24, 30, 40))), days) for k in range(10)]
# What leads to no other answer. LAYOUT: the way of the windows and of the place, the width and height of the block and how many images there are, as another number there is another
# layout. For one window the three numbers behind it have to be 0. `least` is for the days alone. The other numbers are those of cells that do not count.
def quiet(name, way, block, first):
    others = [i for i in range(9) if i not in first]; return sorted({0, 6, block + 2, block + 3, block + 12, *({3, 4, 5} if 'one window' in name else ()), *({block + 9} if name.endswith('0') else ()), *(block + 13 + 11 * s + 2 + i for s in range(5) for i in others)})
def listed(name): return quiet(name, 0, 10, (1, 2, 4, 5)) if name.startswith('a point') else quiet(name, 1, 13, (3, 4, 6, 7))
def changed(base, block):
    for i, v in enumerate(base):
        n = 0 if v is None else v; stored = i > block + 12 and (i - block - 13) % 11 > 1
        for w in dict.fromkeys([n + 1, n - 1, 5, 40, 10 ** 6, None] if stored else [n + 1, n - 1, n + 4, n - 4, *range(-1, 5), 6, 9, 16, 60, 366, 65_535, 10 ** 6, 5 * 10 ** 8, 10 ** 9, -1000, n + 365, n - 365, 2 * n, None]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        for name, bases in kinds():
            size = len(bases[0]); other = set()
            for base in bases:
                every = list(changed(base, 10 if name.startswith('a point') else 13)); first, *rest = e.answers(folder, 'pet', [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0': sys.exit(f'{name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            silent = sorted(set(range(size)) - other)
            if silent != listed(name): bad += 1; print(f'{name}: no effect on the answer: {silent}, and listed are {listed(name)}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
