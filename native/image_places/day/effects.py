"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a number has an
effect when it has one in one of them, as each choice hides some others. Of the stored weather only the quantities that the first node of a tree asks for are changed. The numbers that
are listed as those without an effect are changed in the first 8 questions of a kind, and the others until each has shown one."""
import pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
KINDS = 'a point, quarter', 'a grid, quarter', 'a point, degree', 'a grid, degree'
def kinds():
    """Questions of each kind, made by chance with a fixed seed: two images around the time of the pixel, or one with `degree`, two zones that touch the area, and a forest for each."""
    r = random.Random(4); part = lambda: [[(r.randint(2, 6) * e.E15, r.randint(2, 6) * e.E15) for _ in range(3)]]
    def tree(k): return [(k % 26, (r.randint(6, 12) if k % 26 > 8 else r.randint(-2, 9)) * e.G // 2, 1, 2), (r.randint(9, 25), r.randint(0, 9) * e.G, 3, 4), r.randint(1, 99) * 1000, r.randint(1, 99) * 1000, r.randint(1, 99) * 1000]
    for name in KINDS:
        degree = name.endswith('degree'); some = []
        for n in range(78):
            spot = e.grid(77_950_000 + r.randint(0, 90_000), 13_470_000, 20_000, 10 ** 6, 2, 3) if 'grid' in name else e.point(78_050_000 + r.randint(-50_000, 50_000), 13_400_000 + r.randint(-10_000, 90_000), 10 ** 6); block = (1028, 304, 8, 8) if degree else (1030, 304, 4, 4); size = block[2] * block[3]
            weather = [(e.T0 + t, [[e.M if n % 4 and r.random() < (.5 if degree else .1) else r.randint(0, 9) * e.G for _ in range(size)] for _ in range(17)]) for t in (-r.randint(1, 9), r.randint(1, 9))[degree:]]
            if degree and n % 4: far = r.choice((0, 4, 32, 36)); weather = [(t, [[e.M if i in {far + 8 * a + b for a in range(4) for b in range(4)} else v for i, v in enumerate(l)] for l in lists]) for t, lists in weather]    # a cell without a number
            some.append(e.ask(spot, block, weather, bands=[r.randint(1, 9) for _ in range(8)], degree=int(degree), code=n % 2, leave=int(n % 4 > 0), a=1, b=1000, area=[part()], zones=[(3, [part()]), (8, [part()])], forests=[(3, [tree(n), tree(n + 9)]), (8, [tree(n + 13), tree(n + 5)])]))
        if degree:    # each cell is that of example 10 of the rule: 18.025 with `code` and 18 with `alike`, and the limit is between them
            cell = lambda i: 10 * e.G if i % 8 % 4 < 2 and i // 8 % 4 < 2 else 50 * e.G if i % 8 % 4 == 2 and i // 8 % 4 == 0 else e.M; both = part(); near = [(9, 18_010_000_000, 1, 2), (9, 0, 3, 4), 1000, 2000, 90_000]
            some.append(e.ask(spot, block, [(e.T0, [[cell(i) for i in range(64)]] * 17)], bands=[1] * 8, degree=1, code=1, leave=1, a=1, b=1000, area=[both], zones=[(3, [both]), (8, [both])], forests=[(3, [near] * 2), (8, [near] * 2)]))
        yield name, some
def places(name):
    """Where the parts of a line begin: the block, the first image, the area, and the length of an image."""
    block = 9 + (7 if 'grid' in name else 4); size, images = (64, 1) if name.endswith('degree') else (16, 2); return block, block + 10, block + 10 + images * (1 + 17 * size), size
def listed(name):
    """What leads to no other answer. LAYOUT: the way of the place, the width and height of the block, and how many images, parts, rings, corners, zones, forests, trees and nodes there are and
    of which kind a node is, as another number there is another layout. The names of nodes: with another one some node is named twice or by none. With `degree` the block has the four cells
    alone, so it cannot begin elsewhere. With `quarter` also `cells`, as the block is too small for the other grid, `parts`, and the numbers of the 12 cells that do not count."""
    block, first, area, size = places(name); out = {9, block + 2, block + 3, first - 1}; zone = area + 9
    out |= {area, area + 1, area + 2, zone, *(zone + 1 + 10 * z + i for z in (0, 1) for i in (1, 2, 3))}; forest = zone + 21; out.add(forest); node = forest + 1
    for _ in (0, 1):
        out.add(node + 1); node += 2
        for _ in (0, 1): out |= {node + i for i in (0, 1, 4, 5, 6, 9, 10, 11, 13, 15)}; node += 17
    if size == 64: out |= {block, block + 1}
    else: out |= {block + 4, block + 5} | {first + 1 + s * (1 + 17 * 16) + 16 * k + i for s in (0, 1) for k in range(17) for i in range(16) if i not in (5, 6, 9, 10)}
    return sorted(out)
def changed(base, name):
    block, first, area, size = places(name)
    forest = area + 30; asked = {base[forest + 1 + z * 36 + 2 + t * 17 + 2] - 9 for z in (0, 1) for t in (0, 1)}
    for i, v in enumerate(base):
        n = 0 if v is None else v; stored = first <= i < area and (i - first) % (1 + 17 * size)
        if stored and (stored - 1) // size not in asked: continue
        for w in dict.fromkeys([e.E18, -e.E18, None] if stored else [n + 1, n - 1, n + 4, n - 4, *range(-1, 5), 6, 9, 25, 100, 366, 65_535, e.T0 - 10 ** 8, e.T0 + 10 ** 8, n + e.G, n - e.G, n + e.E15, n - e.E15, n + n // 400, n - n // 400, n - n // 50, 9 * e.E15, 3 * e.E15, 0, 2 * n, None]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(folder):
    bad = count = 0
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        for name, bases in kinds():
            size = len(bases[0]); other = set(); want = listed(name)
            for n, base in enumerate(bases):
                done = other | set(want if n > 7 else ())
                if len(done) == size: break
                every = [x for x in changed(base, name) if x[0] not in done]; first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1
                if len(base) != size or first.split()[0] != '0': sys.exit(f'{name}: {first} for {base[:40]}')
                other |= {i for (i, _), a in zip(every, rest) if a != first and a.split()[0] == '0'}
            silent = sorted(set(range(size)) - other)
            if silent != want: bad += 1; print(f'{name}: {len(silent)} of {size} numbers have no effect on the answer, and {len(want)} are listed. Not listed: {sorted(set(silent) - set(want))[:40]}, not silent: {sorted(set(want) - set(silent))[:40]}, parts {places(name)}')
    print(f'effects: each number of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
