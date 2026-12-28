"""Changes each number of a question alone, to each of some other values, and lists those that never change the answer to another answer.
usage: effects.py [RUN]. A proof cannot show that an input was forgotten in every statement of the rule; this can.
A refusal is no other answer. Counts and kinds of things (Count) have only to change the line: any other value of them makes a line that is
no question. A choice has to show in the question that CHOICES names. QUIET says which other numbers do not show, and why the rule wants that."""
import pathlib, subprocess, sys, tempfile
from made import Count, counted, outline, runs
C = Count
RUN = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1] / 'build/near/near'
U = 110_000
# One tilted body with a hole, away from the axes, and lines and features whose nearest places depend on both ends.
B = [[[(100, 90), (131, 97), (125, 133), (92, 121)], [(105, 100), (112, 101), (110, 108)]]]
LINE = [[(140, 80), (104, 103), (107, 104)]]
RIVER = 'fields of a river or canal that is not the match'; OUT = 'a pixel that is not under the body'; NEED = 'both ways the number of maps with water is on the same side of the need'
LATER = 'an earlier list decides, and this one has only to have a share in range'; DRY = 'nothing is near, whatever this is within its range'; SIZE = 'the one pixel of the map holds the middle of the body with any size'
QUIET = {   # the places of the numbers, counted from 0
 'a canal': {19: RIVER, 20: RIVER, 21: RIVER},
 'no name': {10: 'the third field does not decide whether a feature counts, and this one is not the match'},
 'nearest or first': {8: RIVER, 9: RIVER, 10: RIVER},
 'plain or unknown': {2: 'without features there is no distance to compare'},
 'an outline, coarse': {3: 'where the small pixels lie matters only for a body of pixels', 4: 'the same', 5: 'the same', 6: 'the same', 16: OUT, 28: OUT},
 'pixels, coarse': {16: OUT, 18: OUT, 28: OUT, 30: OUT},
 'fine or coarse': {1: 'the unit matters only for what is out of range, or too wide', 11: SIZE, 12: SIZE, 19: SIZE, 20: SIZE},
 'years': {5: LATER, 6: LATER, 7: LATER, 9: LATER, 10: LATER, 11: LATER, 17: LATER, 18: LATER, 19: LATER, 21: LATER, 22: LATER, 23: LATER},
 'lead or sum': {5: LATER, 6: LATER, 8: LATER, 9: LATER},
 'water': {15: NEED, 19: NEED, 20: NEED, 23: NEED, 25: NEED},
 'no water': {1: DRY, 2: DRY, 3: DRY, 5: DRY, 6: DRY, 7: DRY, 8: DRY, 9: DRY},
}
CHOICES = {'nearest or first': 4, 'plain or unknown': 3, 'accept or skip': 5, 'fine or coarse': 2, 'lead or sum': 1, 'top or votes': 2, 'all or first': 2}
PLACES = {2: (3, 4, 5), 3: (2,), 4: (1, 2), 5: (2,)}   # where the choices stand, by the kind of the question
shares = lambda s: [w for k in s for w in [C(len(k)), *k]]
def named():
    river = [C(0), 11, 12, 13] + runs([[(170, 60), (177, 140)]]); canal = [C(0), 21, 22, 23] + runs([[(70, 60), (74, 141)]])
    far_canal = [C(1), 31, 32, 33] + outline([[[(20, 60), (40, 60), (30, 130)]]])
    small = [100, 100, 10, 10]; order = [C(2), C(2), 95, 105, 30, 30, C(1), 9, 9, 4, 3, 7]
    pixels = [[C(0), C(4), 0, 1, 1, 3, 2, 2, 3, 0]]; wide = [C(1)] + outline([[[(108, 92), (142, 88), (143, 48), (107, 58)]]]); area = [C(2), C(2), 95, 105, 30, 30, C(1), 90, 90, 72, 71, 9]
    yield 'on a line', [1, U] + counted([[[(107, 104), (108, 104)]]], runs) + counted([B], outline)
    yield 'a river', [2, U, 100, 0, 0, 0] + counted([river], list) + counted([], list) + counted([B], outline)
    yield 'a canal', [2, U, 100, 0, 0, 0] + counted([], list) + counted([canal, far_canal], list) + counted([B], outline)
    yield 'no name', [2, U, 100, 0, 0, 1] + counted([[C(0), -1, -1, 13] + runs([[(170, 60), (177, 140)]]), [C(0), -1, 12, 13] + runs([[(175, 60), (187, 140)]])], list) + [C(-1)] + counted([B], outline)
    yield 'pixels, fine', [3, U, 0] + small + order + area + counted(pixels, list)
    yield 'an outline, coarse', [3, U, 1] + small + order + area + counted([wide], list)
    yield 'pixels, coarse', [3, U, 1, 100, 100, 20, 20] + order + area + counted([[C(0), C(4), 0, 0, 0, 1, 1, 0, 1, 1]], list)
    yield 'years', [4, 0, 0] + counted([[[5, 9, 9], [0, 4, 7], [0, 0, 3]], [[1, 8, 2], [0, 8, 2], [0, 2, 0]]], shares)
    yield 'years, sum and votes', [4, 1, 1] + counted([[[5, 9, 9], [0, 4, 7], [0, 0, 3]], [[1, 8, 2], [0, 8, 2], [0, 2, 0]], [[5, 4], [5, 4], [5, 4]]], shares)
    yield 'corner', [5, U, 0] + counted([B + [[[(200, 90), (231, 97), (225, 133)]]]], outline)
    yield 'water', [6, U, 995, 1008, 100, 2, 980, 1010, 9, 9] + counted([[C(1), C(3), 3, 1, 1], [C(1), C(3), 3, 3, 1], [C(1), C(3), 1, 1, 1]], list)
    yield 'no water', [6, U, 995, 1008, 100, 1, 980, 1010, 9, 9] + counted([[C(2), C(2), 0, 1, 5, 1], [C(2), C(2), 1, 1, 1, 1]], list)
    yield 'a watershed', [7, U, 160, 80, 100] + counted([B], outline)
    # one for each choice of the rule that the questions above do not show
    far = [C(0), 1, 2, 3] + runs([[(175, 60), (187, 140)]]); near = [C(0), 4, 5, 6] + runs([[(170, 60), (177, 140)]]); bare = [C(0), -1, -1, 6] + runs([[(170, 60), (177, 140)]])
    yield 'nearest or first', [2, U, 100, 0, 0, 0] + counted([far, near], list) + [C(-1)] + counted([B], outline)
    yield 'plain or unknown', [2, U, 100, 0, 0, 0] + counted([], list) + [C(-1)] + counted([B], outline)
    yield 'accept or skip', [2, U, 100, 0, 0, 0] + counted([bare], list) + [C(-1)] + counted([B], outline)
    yield 'fine or coarse', [3, 10, 0, 0, 0, 1, 1] + [C(1), C(1), 0, 0, 3, 3, C(0), 5] * 2 + [C(1), C(0), C(1), 0, 0]
    yield 'lead or sum', [4, 0, 0] + counted([[[9, 9], [0, 9], [1, 0]]], shares)
    yield 'top or votes', [4, 0, 0] + counted([[[9, 0], [0, 0], [0, 0]], [[0, 3], [0, 0], [0, 0]], [[0, 3], [0, 0], [0, 0]]], shares)
    yield 'all or first', [5, U, 0] + counted([B + [[[(200, 90), (231, 97), (225, 133)]]]], outline)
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
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.startswith('0 ')}
            choices = PLACES.get(base[0], ()); show = CHOICES.get(name)
            out[name] = [i for i, v in enumerate(base) if i not in (moved if i == 0 or isinstance(v, Count) or i in choices and i != show else other)]
            if __name__ == '__main__': print(f'{name}: {first}\n   {" ".join(map(str, base))}\n   quiet: {out[name]}')
    return out
def check(run=RUN):
    """What is quiet has to be what is listed, and nothing else."""
    got = quiet(run)
    for name, l in got.items():
        if l != sorted(QUIET.get(name, {})): sys.exit(f'effects: {name}: {l} do not change the answer, and listed are {sorted(QUIET.get(name, {}))}')
    return sum(len(b) for _, b in named())
if __name__ == '__main__': print(check(), 'numbers changed')
