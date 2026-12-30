"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number
has an effect when it has one in one of them. The counts and the first word have none, as another one makes no question."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M = None; D = e.D; KIND = 8
# What a choice does not use: with `drawn` the stored area; `axis` when no place is on an axis; and with `centre` one number of a place when the other one is that of the middle, and both of a
# place at the middle.
UNUSED = {'section 3, area 1': {52}, 'section 2, axis 0': {1}, 'section 2, axis 1': {1}, 'section 2, on the axes, axis 0': {16, 17, 19, 20}}
def shapes(r, scale, x0, y0):
    """Two outlines: one of two parts, the first with a hole, and one of one part with two holes."""
    j = lambda v: v * scale + r.randint(-9, 9) * scale // 40; at = lambda *l: [(x0 + j(x), y0 + j(y)) for x, y in l]
    return [[[at((-9, -9), (9, -9), (9, 9), (-9, 9)), at((-3, -3), (3, -3), (0, 4))], [at((12, 0), (15, 0), (15, 6))]], [[at((-9, -16), (3, -16), (3, -12), (-9, -12)), at((-8, -15), (-7, -15), (-7, -14)), at((-3, -14), (-1, -14), (-2, -13))]]]
def towns(r, axis):
    """The places lie so near the middle that a corner moves it past them, and one on it."""
    region = shapes(r, D // 10, 78 * D, 20 * D); x, y = map(round, e.model.middle([p for o in region for p in o])); near = [(x + r.choice((-1, 1)) * 10 ** k, y + s * 10 ** k) for k in (3, 6, 12) for s in (-1, 1)]; return e.sides(region, [*near, M], axis)
def basins(r, area):
    """The numbers of the outline show in the length, and with `drawn` in the area. The stored area is one with which the compactness is near a change."""
    o = [p for l in shapes(r, D // 100, 78 * D, 27 * D // 2) for p in l]; return e.compact(o, r.randint(10 ** 13, 10 ** 14), area)
def kinds():
    r = random.Random(4)
    for axis in (0, 1): yield f'section 2, axis {axis}', [towns(r, axis) for _ in range(KIND)]
    for axis in (0, 1): yield f'section 2, on the axes, axis {axis}', [e.sides([e.rect(0, 0, 10, 10)], [e.at(5, "5.5"), e.at("5.5", 5), e.at(5, 5)], axis)]
    for area in (0, 1): yield f'section 3, area {area}', [basins(r, area) for _ in range(KIND)]
def counts(q):
    """The places of the first word and of the counts, found by reading the question."""
    at = [0]; i = 2
    def outline():
        nonlocal i
        at.append(i); n = q[i]; i += 1
        for _ in range(n):
            at.append(i); k = q[i]; i += 1
            for _ in range(k): at.append(i); i += 1 + 2 * q[i]
    if q[0] == 3: outline(); return at
    at.append(i); n = q[i]; i += 1
    for _ in range(n): outline()
    return at + [i]
def changed(base):
    for i, v in enumerate(base):
        if v is not M:
            for x in dict.fromkeys([v + s * 10 ** k for k in (15, 14, 13, 12) for s in (1, -1)] if abs(v) > D else [0, 1, v + 1, v - 1, v // 2, v // 5, 10 ** 12]):
                if x != v: yield i, base[:i] + [x] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='outline-') as t:
        for name, bases in kinds():
            size = len(bases[0]); other = set(); still = set(counts(bases[0])) | UNUSED.get(name, set())
            for base in bases:
                every = list(changed(base)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0' or counts(base) != counts(bases[0]): sys.exit(f'{name}: {first} for {base}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            quiet = set(range(size)) - other - {i for i, v in enumerate(bases[0]) if v is M}
            if quiet != still: bad += 1; print(f'{name}: no effect on the answer: {sorted(quiet - still)}, and listed but with one: {sorted(still - quiet)}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
