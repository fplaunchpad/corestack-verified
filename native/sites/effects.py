"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The numbers that say how long the file
is have no other value that is accepted, so these have only to be refused. Each question lists the other numbers that do not show, and why
the rule wants that. The list has to be this one exactly."""
import pathlib, struct, subprocess, sys, tempfile
M, FLAT = -10 ** 18, 10 ** 18; U = 10 ** 6
def pixels(head, maps, weighted):
    """The numbers, and for each map where its values begin and how many there are."""
    l = head + [len(v) for v, _ in maps]; at = []
    for v, w in maps: at.append((len(l), len(v))); l = l + v + (w if weighted else [])
    return l, at
def places(at, k, part, *which): b, n = at[k]; return [b + (n if part == 'weights' else 0) + i for i in which]
def cases():
    """name, the numbers, how many at the start say how long the file is, and the numbers without an effect."""
    l, at = pixels([1, 1, 40 * U], [([5 * U, 0, 7 * U, M, 11 * U], [3, 4, 5, 6, 7])], True); yield 'figures', l, [0, 3], {}
    l, at = pixels([2, 1, 4, 0], [([1, 1, 2, 2, 3, 9, 0], [3, 4, 4, 2, 6, 100, 8])], True); yield 'the most frequent class', l, [0, 4], {'a missing pixel has no weight in this count': places(at, 0, 'weights', 5, 6)}
    soft = [[1000, 2 * U, 0, M]] * 8 + [[1, 2, 3]] * 3 + [[9, 9, 9, 1, 2, 3]]; l, at = pixels([3, 1, 0], [(v, None) for v in soft], False); yield 'soil', l, [0, *range(3, 15)], {}
    l, at = pixels([4], [([0, 30 * U, 10 * U, 77 * U], None)] * 5, False); yield 'nutrients', l, [0, *range(1, 6)], {}
    maps = [([5 * U, 0, 9 * U], [2, 3, 4])] * 14 + [([1, 2, 3], [5, 6, 5])] * 4 + [([6, FLAT, 1, 2], [5, 9, 6, 5])] + [([40 * U, 50 * U], [1, 2])] * 3; l, at = pixels([5, 1], maps, True)
    yield 'site', l, [0, *range(2, 24)], {'the smallest value has no weight': sum((places(at, k, 'weights', 0, 1) for k in (19, 20, 21)), []), 'a flat pixel has no weight beside one that is not': places(at, 18, 'weights', 1)}
    t = 'drainage' + 'Well drained, Poorly drained'; yield 'codes', [6, 1, 8, len(t) - 8, *map(ord, t)], [0, 2, 3], {'a letter more or less is another name, which is refused': [*range(4, 12)] + list(range(12, 12 + len(t) - 8))}
    h = [500, 480, 430, 470, 450, 420, 440, 445, 400]; yield 'directions', [7, 3, 3, 3, 3, 3, 3, *[30_000, 31_000, 32_000], *[29_000, 28_000, 27_000], *h], [*range(7)], {}
OTHERS = [0, 1, 2, 3, 4, 5, 6, 7, 9, -1, M, FLAT, 50 * U, 100 * U, 10 ** 12, 10 ** 13, 1000, 100_000, 32, 44, 65]
def check(run):
    bad = seen = 0
    with tempfile.TemporaryDirectory(prefix='sites-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
        def answer(l): a.write_bytes(struct.pack(f'<{len(l)}q', *l)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_bytes()
        for name, l, sizes, still in cases():
            first = answer(l); still = {i: why for why, places_ in still.items() for i in places_}; seen += len(l)
            if not first.startswith(b'0\n'): sys.exit(f'{name}: {first[:50]}')
            quiet = set()
            for i, v in enumerate(l):
                moved = other = False
                for w in dict.fromkeys([v + 1, v - 1, *OTHERS]):
                    if w == v: continue
                    got = answer(l[:i] + [w] + l[i + 1:]); moved |= got != first; other |= got != first and got.startswith(b'0\n')
                    if other or (moved and i in sizes): break
                if not (moved if i in sizes else other): quiet.add(i)
            if quiet != set(still): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(quiet - set(still))}; listed, and with an effect: {sorted(set(still) - quiet)}')
    print(f'effects: {seen} numbers of {len(list(cases()))} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
