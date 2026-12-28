"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. A count, a mark for missing and the
kind of a question often have no other value that alone makes a question, so these (the first list) have only to change the line. QUIET says which other numbers do not show, and why the
rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import flat
u = 10**14
box = lambda a, b, c, d: [(a, b), (c, b), (c, d), (a, d)]
WEIGHT = 'the weights are not used for the ratio'; TIMES = 'the median is given as it is'; TURN = 'the median is not rounded'
OLD = 'a tile that is not the newest'; OUT = 'not in the part, or its mask is 0'; ONE = 'the one tile that there is for its place counts, whatever it was made'
BASES = {  # the question, the places that have no other value alone, and the quiet places
 'areas': ([1, 2, *flat([[box(0, 0, 3 * u, 5 * u), box(u, u, 2 * u, 2 * u)]]), *flat([[box(u, u, 2 * u, 4 * u)]])], (0, 1, 2, 3, 4, 13, 22, 23, 24), {}),
 'inside, each': ([2, 0, 10, 0, 40, 4, 5, 2, *flat([[box(4, 4, 26, 26)]]), *flat([[box(14, 14, 36, 36)]])], (0, 7, 8, 9, 10, 19, 20, 21), {}),
 'inside, last': ([2, 1, 10, 0, 40, 4, 5, 2, *flat([[box(4, 4, 26, 26)]]), *flat([[box(14, 14, 36, 36)]])], (0, 7, 8, 9, 10, 19, 20, 21), {}),
 'touched': ([2, 0, 10, 0, 40, 4, 5, 1, *flat([[[(9, 3), (11, 12), (13, 3)]]])], (0, 7, 8, 9, 10), {1: 'claim plays no part for touched pixels'}),
 'mean': ([3, 1, 0, 10, 2, 3, 1, 1, 1, 5, 1, 2, 1, 7, 2, 3, 1, 4], (0, 5, 8, 12, 16), {15: 'the mean of one value has not its weight in it'}),
 'ratio': ([3, 2, 1, 10, 2, 3, 1, 1, 1, 5, 1, 2, 1, 2, 1, 7, 1, 5, 2, 3, 1, 4, 1, 3], (0, 1, 5, 8, 10, 14, 16, 20, 22), {7: WEIGHT, 13: WEIGHT, 19: WEIGHT}),
 'median': ([3, 3, 0, 10, 2, 4, 1, 2, 1, 5, 1, 1, 1, 7, 1, 2, 1, 9, 2, 3, 1, 4], (0, 5, 8, 12, 16, 20), {2: TURN, 3: TIMES, 11: 'the median stays when its own weight grows', 19: 'the median of one value has not its weight in it'}),
 'stored': ([4, 0, 0, 10, 1, 1, 4, 3, 1, 1, 4, 0, 0, 1, 1, 5, 20], (0, 7, 8, 11, 12, 13, 14), {}), 'stored, upto': ([4, 1, 1, 1, 2, 50, 1, 2, 1, 504, 10, 1, 5, 2], (0, 7, 8, 11), {2: 'both kinds keep these numbers'}),
 'mask': ([5, 10, 3, 94, 4, *flat([[box(24, 24, 58, 57), box(36, 36, 47, 46)]])], (0, 5, 6, 7, 16), {}),
 'tiles': ([6, 2, 2, 3, 1, 1, -9, 6, 1, 1, 1, 1, 1, 0, 4, 0, 0, 5, 2, 2, 11, 12, 13, 14, 1, 0, 5, 2, 2, 21, 22, 23, 24, 1, 0, 7, 2, 2, 31, 32, 33, 34, 0, 1, 5, 2, 2, 41, 42, 43, 44], (0, 1, 2, 3, 7, 14, 18, 19, 27, 28, 36, 37, 45, 46),
   {13: 'its tile is missing, and named for another pixel', 17: ONE, 44: ONE, **{i: OUT for i in (20, 21, 22, 38, 39, 47, 49, 50)}, **{i: OLD for i in (24, 29, 30, 31, 32)}}),
}
OTHERS = [0, 1, 2, 3, 4, -1, 5, 6, 7, 9, 10, 12, 15, 20, 24, 30, 35, 40, 50, 60, 100, 1000, -5, -10, -25, 10**6, 10**14, 3 * 10**14, 10**15, 10**17]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='drought-layers-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        for name, (base, counts, quiet) in BASES.items():
            every = [(-1, base), *changed(base)]; a.write_text(''.join(' '.join(map(str, l)) + '\n' for _, l in every)); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]; numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in counts else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
    print(f'effects: {numbers} numbers of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
