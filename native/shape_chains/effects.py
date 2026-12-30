"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them, as each choice hides some others."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M = None; D = e.D
def kinds():
    r = random.Random(4)
    def area(source, some):
        o = lambda: [[e.box(78, '13.5', '78.003', '13.512'), e.box('78.001', '13.502', '78.002', '13.507')], [e.ring(('78.01', '13.5'), ('78.02', '13.512'), ('78.03', '13.505'))]]
        return e.ask([o(), o(), o()], [M if some == 0 else r.choice((M, r.randint(1, 10 ** 11))) for _ in range(3)], source, r.randint(1, 10 ** 11))
    def home(pick, among):
        l = [(4, e.rect(0, 0, 10, 10)), (2, [[e.box(10, 0, 20, 10), e.box(12, 2, 14, 8)]]), (9, e.rect(20, 0, 30, 10))]; r.shuffle(l); l = [(n, o + [[e.ring((2, 2), (3, 2), (2, 3))]]) if len(o[0]) == 1 else (n, [o[0], [e.ring((2, 2), (3, 2), (2, 3))]]) for n, o in l]
        l.sort(key=lambda x: -len(x[1][0])); p = lambda: (r.randint(1, 29) * D, r.randint(1, 9) * D); return e.told(l, [p(), p()], [p(), p()], pick, among)
    for s in (0, 1, 2): yield f'source {s}', [area(s, k % 2) for k in range(4)]
    for pick in (0, 1):
        for among in (0, 1): yield f'pick {pick}, among {among}', [home(pick, among) for _ in range(30)]
def counts(q):
    """The places of the counts: another count makes no question, or one of another layout."""
    w = [0]; i = 3
    def outline(i):
        w.append(i); n = q[i]; i += 1
        for _ in range(n):
            w.append(i); k = q[i]; i += 1
            for _ in range(k): w.append(i); i += 1 + 2 * q[i]
        return i
    w.append(i); n = q[i]; i += 1
    for _ in range(n): i = outline(i + (q[0] == 3))
    w.append(i)
    if q[0] == 3: w.append(i + 1 + 2 * q[i])
    return w
def changed(base):
    for i, v in enumerate(base):
        n = 0 if v is None else v; near = [n + 1, n - 1, n + D // 1000, n - D // 1000, M]
        # A corner of section 2 stays near, as an outline of a thousand strips takes long.
        for x in dict.fromkeys(near if base[0] == 2 and n > 10 ** 12 else [*near, *range(10), 10 ** 9, 10 ** 11, *(n + k * D for k in (1, -1, 5, -5, 10, -10, 20, -20))]):
            if x != v: yield i, base[:i] + [x] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        for name, bases in kinds():
            size = len(bases[0]); other = set(); still = set(counts(bases[0]))
            if name == 'source 2': still |= set(range(size - 3, size))  # with drawn no stored area plays a part
            for base in bases:
                every = list(changed(base)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0' or set(counts(base)) != set(counts(bases[0])): sys.exit(f'{name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = set(range(size)) - other
            if quiet != still: bad += 1; print(f'{name}: no effect on the answer: {sorted(quiet - still)}, and listed but with one: {sorted(still - quiet)}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
