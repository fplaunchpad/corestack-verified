"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them. The first word and the counts have none, as another one makes no question."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M = None; D = e.D; KIND = 8
def question(r, fill):
    """Two parts, the first with a hole, `M`, and a figure of eight with two holes: each corner is one of the answer, or an edge of it ends in a crossing."""
    x0, y0 = 78 * D, 20 * D; j = lambda v: v * D // 10 + r.randint(-9, 9) * D // 400; at = lambda *l: [(x0 + j(x), y0 + j(y)) for x, y in l]
    return e.ask(fill, [[at((-9, -9), (9, -9), (9, 9), (-9, 9)), at((-3, -3), (3, -3), (0, 4))], [at((12, 0), (15, 0), (15, 6))]], M, [[at((-9, -16), (3, -16), (3, -12), (-9, -12)), at((-8, -15), (-7, -15), (-7, -14)), at((-3, -14), (-1, -14), (-2, -13))], [at((8, -16), (11, -12), (11, -16), (8, -13))]])
def kinds():
    r = random.Random(4)
    for fill in e.FILLS: yield f'fill {fill}', [question(r, fill) for _ in range(KIND)]
def counts(q):
    """The places of the first word and of the counts, found by reading the question."""
    at = [0, 2]; i = 3
    for _ in range(q[2]):
        if q[i] is M: i += 1; continue
        at.append(i); n = q[i]; i += 1
        for _ in range(n):
            at.append(i); k = q[i]; i += 1
            for _ in range(k): at.append(i); i += 1 + 2 * q[i]
    return at
def changed(base):
    for i, v in enumerate(base):
        if v is not M:
            for x in dict.fromkeys([v + s * 10 ** k for k in (15, 14, 13, 0) for s in (1, -1)] if abs(v) > D else [0, 1, 2, v + 1, v - 1, v // 2, 10 ** 12]):
                if x != v: yield i, base[:i] + [x] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='outline-') as t:
        for name, bases in kinds():
            size = len(bases[0]); other = set(); still = set(counts(bases[0]))
            for base in bases:
                every = list(changed(base)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0' or counts(base) != counts(bases[0]): sys.exit(f'{name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = set(range(size)) - other - {i for i, v in enumerate(bases[0]) if v is M}
            if quiet != still: bad += 1; print(f'{name}: no effect on the answer: {sorted(quiet - still)}, and listed but with one: {sorted(still - quiet)}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
