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
def counts(q):
    """The places of the counts, and of a mark for a text: another count makes no question, or one of another layout."""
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
        for x in dict.fromkeys([v + k * D for k in (2, -2, 5, -5, 10, -10, 20, -20)] if abs(v) > D // 4 else [v + 1, v - 1, 0, 1, 2, 3, 9, 48, 50, 57, 5 * D, 15 * D, -5 * D]):
            if x != v: yield i, base[:i] + [x] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        for name, bases in kinds():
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
