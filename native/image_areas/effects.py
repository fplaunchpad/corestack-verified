"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The numbers that say how long the file
is have no other value that is accepted, so these have only to be refused. Each question lists the other numbers that do not show, and why
the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from examples import M, T, both, groups, packed, rings, series
def cases():
    """name, the numbers, those that say how long the file is, and the numbers without an effect."""
    l = groups([(4, 8), (3, 10), (2, 6), (1, M)], [[8, 10], None, [6]], [[10, 20, 30, 40], [-3, M, 7, 5]], lo=-3, hi=40, least=100_000, a=3, b=2)  # 9 to 11 lengths, 12 to 14 classes, 15 weights, 19 classes, 23 and 27 images
    yield 'groups', l, [0, 1, 2, 3, 9, 10, 11], {}
    l = groups([(4, 8), (3, 10), (2, 6), (1, M)], [[8, 8]], [[10, 20, 5, M]], lo=0, hi=30)
    yield 'a class twice', l, [0, 1, 2, 3, 9], {'the value of a pixel that is in no group': [21, 22, 23], 'least is met by the one pixel of the group': [6]}
    l = groups([(1, 1)], [None], [[5]]); yield 'one pixel', l, [0, 1, 2, 3, 9], {'the one pixel is known, so what is known is all': [6]}
    # The point, two pixels in rings, one without a height and one of a class that is not wanted.
    l = rings([(10 ** 6, 5, 8, 999), (1, 10 ** 6 + 1, 9, 5), (10 ** 6, 0, 8, M), (10 ** 6, 0, 7, 0)], h=1000, wanted=(8, 9))  # 11 and 12 wanted, 13 x, 17 y, 21 classes, 25 heights
    yield 'rings', l, [0, 1, 3], {'place and height of a pixel whose class is not wanted': [16, 20, 28]}
    # Two class maps, and each image names one. 1 the maps, 2 and 3 the unit, 4 to 12 the first nine of question 1, 13 to 15 the lengths, 16 to 18 the classes of the lists, 19 weights, 23 and 27 the maps, 31 and 35 the images, 39 the names.
    l = series([4, 3, 2, 1], [[8, 10], [6], None], [[8, 10, 6, M], [6, 8, 8, 10]], [[10, 20, 30, 40], [-3, M, 7, 5]], [2, 1], unit=(7, 3), lo=-3, hi=40, least=100_000, a=3, b=2)
    yield 'a series', l, [0, 1, 4, 5, 6, 7, 13, 14, 15], {}
    # The point and the pixels of the last question of rings, from 1 on, and groups of their codes: 30 the first nine of question 1, 39 three lengths, 42 two classes, 44 weights, 48 an image.
    l = both([(10 ** 6, 5, 8, 999), (1, 10 ** 6 + 1, 9, 5), (10 ** 6, 0, 8, M), (10 ** 6, 0, 7, 0)], [4, 3, 2, 1], [[1], [2], None], [[10, 20, 30, M]], ring=dict(h=1000, wanted=(8, 9)), lo=5, hi=40, least=100_000, a=3, b=2)
    yield 'rings with their groups', l, [0, 1, 2, 4, 30, 31, 32, 33, 39, 40, 41], {'place and height of a pixel whose class is not wanted': [17, 21, 29]}
OTHERS = [20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, -1, M, -T, T, 10 ** 6, 10 ** 9, 10 ** 12, 999, 1000, 1001, 50_000, 100_000, 500_000, 10 ** 8, 10 ** 10]
def check(run):
    bad = seen = 0
    with tempfile.TemporaryDirectory(prefix='image_areas-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
        def answer(l): a.write_bytes(packed(l)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_bytes()
        for name, l, sizes, still in cases():
            first = answer(l); still = {i for places in still.values() for i in places}; seen += len(l); quiet = set()
            if not first.startswith(b'0\n'): sys.exit(f'{name}: {first[:50]}')
            for i, v in enumerate(l):
                moved = other = False
                for w in dict.fromkeys([v + 1, v - 1, *OTHERS]):
                    if w == v: continue
                    got = answer(l[:i] + [w] + l[i + 1:]); moved |= got != first; other |= got != first and got.startswith(b'0\n')
                    if other or (moved and i in sizes): break
                if not (moved if i in sizes else other): quiet.add(i)
            if quiet != still: bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(quiet - still)}; listed, and with an effect: {sorted(still - quiet)}')
    print(f'effects: {seen} numbers of {len(list(cases()))} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
