"""Changes each number of a question alone, to each of some other values, and lists those that never change the answer.
usage: effects.py [RUN]. A proof cannot show that an input was forgotten in every statement of the rule; this can.
Each question here is one in which every number should matter. QUIET says which do not, and why the rule wants that."""
import pathlib, subprocess, sys, tempfile
from made import counted, outline, runs
RUN = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1] / 'build/near/near'
U = 110_000
# One tilted body with a hole, away from the axes, and lines and features whose nearest places depend on both ends.
B = [[[(100, 90), (131, 97), (125, 133), (92, 121)], [(105, 100), (112, 101), (110, 108)]]]
LINE = [[(140, 80), (104, 103), (107, 104)]]
QUIET = {   # the places of the numbers, counted from 0
 'a canal': {19: 'fields of a canal that is not the match', 20: 'the same', 21: 'the same'},
 'no name': {10: 'the third field does not decide whether a feature counts, and this one is not the match'},
 'an outline, coarse': {3: 'where the small pixels lie matters only for a body of pixels', 4: 'the same', 16: 'a pixel whose middle is outside', 28: 'the same'},
 'pixels, coarse': {16: 'a pixel whose middle is outside', 18: 'the same', 28: 'the same', 30: 'the same'},
 'no water': {6: 'on a map without water its corner only decides whether the map reaches far enough, which it does not here', 7: 'the same'},
 'water': {15: 'with this map the pixel has water in one map of the two that it needs', 19: 'the same, without this one', 20: 'the same, with it', 23: 'the third map with water, where two are needed', 25: 'one map of two'},
}
def named():
    river = [0, 11, 12, 13] + runs([[(170, 60), (177, 140)]]); canal = [0, 21, 22, 23] + runs([[(70, 60), (74, 141)]])
    far_canal = [1, 31, 32, 33] + outline([[[(20, 60), (40, 60), (30, 130)]]])
    small = [100, 100, 10, 10]; order = [2, 2, 95, 105, 30, 30, 1, 9, 9, 4, 3, 7]
    pixels = [[0, 4, 0, 1, 1, 3, 2, 2, 3, 0]]; wide = [1] + outline([[[(108, 92), (142, 88), (143, 48), (107, 58)]]]); area = [2, 2, 95, 105, 30, 30, 1, 90, 90, 72, 71, 9]
    yield 'on a line', [1, U] + counted([[[(107, 104), (108, 104)]]], runs) + counted([B], outline)
    yield 'a river', [2, U, 100, 0, 0, 0] + counted([river], list) + counted([], list) + counted([B], outline)
    yield 'a canal', [2, U, 100, 0, 0, 0] + counted([], list) + counted([canal, far_canal], list) + counted([B], outline)
    yield 'no name', [2, U, 100, 0, 0, 1] + counted([[0, -1, -1, 13] + runs([[(170, 60), (177, 140)]]), [0, -1, 12, 13] + runs([[(175, 60), (187, 140)]])], list) + [-1] + counted([B], outline)
    yield 'pixels, fine', [3, U, 0] + small + order + area + counted(pixels, list)
    yield 'an outline, coarse', [3, U, 1] + small + order + area + counted([wide], list)
    yield 'pixels, coarse', [3, U, 1, 100, 100, 20, 20] + order + area + counted([[0, 4, 0, 0, 0, 1, 1, 0, 1, 1]], list)
    yield 'years', [4, 0, 0] + counted([[3, 5, 9, 9, 3, 0, 4, 7, 3, 0, 0, 3], [3, 1, 8, 2, 3, 0, 8, 2, 3, 0, 2, 0]], list)
    yield 'years, sum and votes', [4, 1, 1] + counted([[3, 5, 9, 9, 3, 0, 4, 7, 3, 0, 0, 3], [3, 1, 8, 2, 3, 0, 8, 2, 3, 0, 2, 0], [2, 5, 4, 2, 5, 4, 2, 5, 4]], list)
    yield 'corner', [5, U, 0] + counted([B + [[[(200, 90), (231, 97), (225, 133)]]]], outline)
    yield 'water', [6, U, 995, 1008, 100, 2, 980, 1010, 9, 9] + counted([[1, 3, 3, 1, 1], [1, 3, 3, 3, 1], [1, 3, 1, 1, 1]], list)
    yield 'no water', [6, U, 995, 1008, 100, 1, 980, 1010, 9, 9] + counted([[2, 2, 0, 1, 5, 1], [2, 2, 1, 1, 1, 1]], list)
    yield 'a watershed', [7, U, 160, 80, 100] + counted([B], outline)
def changed(base):
    """Each number in turn with other values, those next to it first."""
    for i, v in enumerate(base):
        for w in [v + 1, v - 1, 0, 1, 2, 3, 4, 7, -1, v + 3, v - 3, v + 40, v - 40, 2 * v, 10 * v, v + 10 ** 7, v - 10 ** 7, 10 ** 12]:
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def quiet(run=RUN):
    out = {}
    with tempfile.TemporaryDirectory(prefix='near-effects-') as t:
        for name, base in named():
            every = [(-1, base), *changed(base)]; a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
            a.write_text(''.join(' '.join(map(str, l)) + '\n' for _, l in every)); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]
            if first[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; out[name] = [i for i in range(len(base)) if i not in moved]
            if __name__ == '__main__': print(f'{name}: {first}\n   {" ".join(map(str, base))}\n   quiet: {out[name]}')
    return out
def check(run=RUN):
    """What is quiet has to be what is listed, and nothing else."""
    got = quiet(run)
    for name, l in got.items():
        if l != sorted(QUIET.get(name, {})): sys.exit(f'effects: {name}: {l} do not change the answer, and listed are {sorted(QUIET.get(name, {}))}')
    return sum(len(b) for _, b in named())
if __name__ == '__main__': print(check(), 'numbers changed')
