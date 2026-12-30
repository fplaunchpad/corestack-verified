"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them, as each choice hides some others."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M = None; D = e.D
def kinds():
    r = random.Random(4)
    def one(unknown, shared):
        l = [(4, [[e.box(0, 0, 10, 10), e.box(6, 6, 8, 8)], [e.ring((12, 2), (13, 2), (12, 3))]]), (2, [[e.box(5, 0, 20, 10), e.box(12, 2, 14, 8)], [e.ring((2, 2), (3, 2), (2, 3))]]), (9, [[e.box(0, 0, 30, 10), e.box(1, 1, 2, 2)], [e.ring((1, 1), (2, 1), (2, 2))]])]
        r.shuffle(l); p = lambda: r.choice(((r.randint(1, 29) * D // 2, r.randint(1, 19) * D // 2), *((x * D // 4, y * D // 4) for x, y in ((28, 28), (49, 9), (52, 20), (9, 9), (6, 7), (7, 5)))))
        w = [(p(), f'20{r.randint(17, 22)}-{r.randint(10, 12)}-{r.randint(10, 28)}', 'Plantation'), (p(), f'{r.randint(10, 28)}-Jul-{r.randint(17, 22)}', 'Household Livelihood'), *[(p(), '2020/1/9', M) for _ in range(2)], *[(p(), '2020/1/9', 'Plantation') for _ in range(6)]]
        return e.ask(l, w, 2018, 2021, unknown, shared, r.randint(0, 7))
    for u in (0, 1, 2):
        for s in (0, 1): yield f'unknown {u}, shared {s}', [one(u, s) for _ in range(16)]
def ponds():
    r = random.Random(5); g = lambda: [78 * D - r.randint(3, 5) * 10 ** 11, 27 * D // 2 + r.randint(3, 5) * 10 ** 11, *(r.randint(25, 35) * 10 ** 10 for _ in range(2)), 3, *(x for _ in range(3) for x in (3, *(r.choice((M, *range(9))) if k else r.randint(1, 9) for k in range(3))))]
    def one(touched):
        """Two parts, the first with a hole. `small` is near the area."""
        j = lambda v: v + r.randint(-9, 9) * 10 ** 9; o = [[[(78 * D + j(x), 27 * D // 2 + j(y)) for x, y in ((-3 * 10 ** 11, -3 * 10 ** 11), (3 * 10 ** 11, -3 * 10 ** 11), (3 * 10 ** 11, 3 * 10 ** 11), (-3 * 10 ** 11, 3 * 10 ** 11))], [(78 * D + j(x), 27 * D // 2 + j(y)) for x, y in ((-2 * 10 ** 11, -2 * 10 ** 11), (2 * 10 ** 11, -2 * 10 ** 11), (0, 2 * 10 ** 11))]], [[(78 * D + j(x), 27 * D // 2 + j(y)) for x, y in ((4 * 10 ** 11, 0), (5 * 10 ** 11, 0), (5 * 10 ** 11, 2 * 10 ** 11))]]]
        q = [5, 15_000, 0, touched, *e.put(o), *g(), *g()]; area = e.model.shape_chains(q)[7]; return [*q[:2], area + r.randint(0, 1), *q[3:]]
    for t in (0, 1): yield f'section 5, touched {t}', [one(t) for _ in range(6)]
def basins():
    r = random.Random(6)
    def one():
        """An outline of two parts, the first with a hole; five lines, of which two have one name and one has two parts; and two polygons, one with a hole. Each number of an outline, a line and a polygon is moved by
        up to 0.00009 degree, and the outline is 0.8 degrees wide and more."""
        X, Y = 78 * D, 27 * D // 2; j = lambda v: v + r.randint(-9, 9) * 10 ** 10; at = lambda *l: [(X + j(x * 10 ** 12), Y + j(y * 10 ** 12)) for x, y in l]
        o = [[at((-300, -300), (300, -300), (300, 300), (-300, 300)), at((-100, -100), (100, -100), (0, 100))], [at((400, 0), (500, 0), (500, 200))]]
        lines = [('ab', [at((-350, -200), (350, -200), (250, 250))]), ('c', [at((-350, 0), (550, 50))]), ('AB', [at((0, -350), (20, 350)), at((450, -50), (450, 250))]), ('ad', [at((-200, -350), (-200, 350))]), ('e', [at((200, 350), (210, -350))])]
        return e.river_question(lines, [('f', [[at((-350, -350), (0, -350), (0, 0)), at((-250, -300), (-150, -300), (-150, -200))]]), ('g', [[at((0, 0), (450, 0), (450, 350))]])], o)
    yield 'section 6', [one() for _ in range(6)]
def basin_counts(q):
    """The first word and all counts. The signs of the name of a polygon have no effect: it plays no part in the answer."""
    w = [0]; i = 1
    def rings():
        nonlocal i
        w.append(i); n = q[i]; i += 1
        for _ in range(n): w.append(i); i += 1 + 2 * q[i]
    def land():
        nonlocal i
        w.append(i); n = q[i]; i += 1
        for _ in range(n): rings()
    land(); w.append(i); n = q[i]; i += 1
    for _ in range(n): w.append(i); i += 1 + q[i]; rings()
    w.append(i); n = q[i]; i += 1
    for _ in range(n): w += range(i, i + 1 + q[i]); i += 1 + q[i]; land()
    return w
def pond_counts(q):
    """The first word, and the counts of the outline and of the maps."""
    w = [0, 4]; i = 5
    for _ in range(q[4]):
        w.append(i); k = q[i]; i += 1
        for _ in range(k): w.append(i); i += 1 + 2 * q[i]
    for _ in range(2):
        i += 4; w.append(i); k = q[i]; i += 1
        for _ in range(k): w.append(i); i += 1 + q[i]
    return w
def counts(q):
    """The places of the counts, and of a mark for a text: another count makes no question, or one of another layout."""
    if q[0] == 5: return pond_counts(q)
    if q[0] == 6: return basin_counts(q)
    w = [0, 6]; i = 7
    for _ in range(q[6]):
        w.append(i + 1); n = q[i + 1]; i += 2
        for _ in range(n):
            w.append(i); k = q[i]; i += 1
            for _ in range(k): w.append(i); i += 1 + 2 * q[i]
    w.append(i); n = q[i]; i += 1
    for _ in range(n):
        i += 2
        for _ in range(2): w.append(i); i += 1 + (q[i] or 0)
    return w
def changed(base):
    for i, v in enumerate(base):
        if v is M: continue
        far = [v + k * s for k in (1, -1, 3, -3) for s in (10 ** 9, 10 ** 11, 3 * 10 ** 11)] if base[0] > 4 and abs(v) > 10 ** 9 else []
        for x in dict.fromkeys(far + [v + k * D for k in (2, -2, 5, -5, 10, -10, 20, -20)] if abs(v) > D // 4 else [v + 1, v - 1, 0, 1, 2, 3, 9, 48, 50, 57, 5 * D, 15 * D, -5 * D]):
            if x != v: yield i, base[:i] + [x] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        for name, bases in [*kinds(), *ponds(), *basins()]:
            size = len(bases[0]); other = set(); still = set(counts(bases[0]))
            if name.startswith('unknown 2'): still |= {i - k for i, v in enumerate(bases[0]) if v is M for k in (11, 10)}  # a work without a kind is left out, wherever it is
            for base in bases:
                every = list(changed(base)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0' or counts(base) != counts(bases[0]): sys.exit(f'{name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = set(range(size)) - other
            if quiet != still: bad += 1; print(f'{name}: no effect on the answer: {sorted(quiet - still)}, and listed but with one: {sorted(still - quiet)}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
