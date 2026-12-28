"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. A count and the number of a
section often have no other value that alone makes a question, so these (the first list) have only to change the line. QUIET says which other numbers do not show, and why the
rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import flat
box = lambda a, b, c, d: [(a, b), (c, b), (c, d), (a, d)]
M, B, DAY = -10**18, 18_078 * 86_400, 86_400
LESS = 'a record that is not kept, also with another number here'; ALONE = 'the only record of its farm that is left'; LEFT = 'left out by cut or by blank'; OTHER = 'of a prediction that is not taken'
BASES = {  # the question, the places that have no other value alone, and the quiet places
 'points': ([2, 2, *flat([[[[(0, 0), (12, 0), (12, 10), (0, 10)], [(3, 3), (9, 3), (9, 8), (3, 8)]]], [[[(15, 0), (24, 0), (20, 12)]]]]), 5, 13, 5, 6, 5, 1, 1, 16, 1, 20, 10], (0, 2, 3, 4, 5, 14, 23, 24, 25, 32), {}),
 'farms': ([3, 1, 0, 6, 5, 1, 100, 8, 50, 5, 1, 100, 8, 60, 5, 1, 100, 9, 1, 6, 1, 7, 7, 7, 6, 0, 9, 9, 9, 0, 1, 1, 1, 1], (0, 3), {**{i: LESS for i in (5, 8, 10, 13)}, 18: 'the number before it decides', **{i: ALONE for i in (21, 22, 23)}, **{i: LEFT for i in (24, 26, 27, 28, 31, 32, 33)}}),
 'year': ([4, B - 1000, B + 1000, 1], (0,), {}),
 'crops, long': ([5, 0, 0, 3, 7, B + 50, B + 150, 1, 2, 3, 5, 6, 7, 7, B + 50, B + 170, 2, 0, 0, 4, 0, 0, 8, B - DAY, B + 9, 3, 0, 0, M, 1, 1], (0, 3), {i: OTHER for i in (8, 9, 10, 11, 12)}),
 'crops, sure': ([5, 0, 1, 3, 7, B + 50, B + 150, 1, 2, 3, 5, 6, 7, 7, B + 50, B + 170, 2, 0, 0, 4, 0, 0, 8, B - DAY, B + 9, 3, 0, 0, M, 1, 1], (0, 3), {i: OTHER for i in (17, 18, 20, 21)}),
 'series': ([6, 17_348, 18_100], (0,), {}),
}
OTHERS = [0, 1, 2, 3, 4, -1, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 24, 30, 50, 100, 1000, -5, -10, 10**6, B, B + 10**7, B - 10**7, 19_800, -40_000, 17_000, 19_000, M]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='farm-crops-') as t:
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
