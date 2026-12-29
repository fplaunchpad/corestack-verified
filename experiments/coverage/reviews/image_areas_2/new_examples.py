"""The examples that a fix would add, and the author's model as it is, on a program: new_examples.py PROGRAM"""
import sys, random, pathlib, tempfile; sys.path.insert(0, str(pathlib.Path(__file__).parent)); sys.path.insert(0, str(pathlib.Path(__file__).parent / 'base/native/image_areas'))
import array, subprocess, model
T = 10**13
def series(w, lists, maps, images, names, lo=-T, hi=T, least=0, a=1, b=1, ua=1, ub=1): return [3, len(maps), ua, ub, 1, len(w), len(lists), len(images), lo, hi, least, a, b, *(len(l) for l in lists), *(c for l in lists for c in l), *w, *(c for m in maps for c in m), *(v for i in images for v in i), *names]
N = [('a class of a later map, and limits', series([1], [[1]], [[1], [256]], [[5]], [1], lo=1, hi=0), '13'), ('a class of a later map, and a value', series([1], [[1]], [[1], [256]], [[T + 1]], [1]), '13'), ('a class of a later map, and least', series([1], [[1]], [[1], [256]], [[5]], [1], least=-1), '13'), ('a class of a later map, and the scale', series([1], [[1]], [[1], [256]], [[5]], [1], a=0), '13'),
     ('a weight, and a class of a later map', series([0], [[1]], [[1], [256]], [[5]], [1]), '12'), ('1,000 images, the first 512 with map 1 and the others with map 2', series([1], [[1]], [[1], [2]], [[5]] * 1000, [1] * 512 + [2] * 488), '0 1 1 0 1 1 1000000 1 0 0 0 0 0' + ' 5 0 1 1 1000000' * 512 + ' - 2 0 0 -' * 488),
     ('300 groups in two maps', series([3], [[1]] * 300, [[1], [2]], [], []), '0 1 3 0' + ' 1 3 1000000 3' * 300 + ' 0' + ' 0 0 0 0' * 300)]
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d)
    def ask(l): (d / 'i').write_bytes(array.array('q', l).tobytes()); assert subprocess.run([sys.argv[1], d / 'i', d / 'o'], capture_output=True).returncode == 0; return (d / 'o').read_text()
    for n, l, want in N:
        assert model.model(l).split() == want.split(), n
        got = ask(l).split(); print('right' if got == want.split() else 'WRONG', n, '' if got == want.split() else ' '.join(got)[:60])
    r = random.Random(5); bad = sum(ask(l) != model.model(l) for l in (model.made(r) for _ in range(12000))); print("the author's model and its made-up questions:", bad, 'of 12000 differ')
