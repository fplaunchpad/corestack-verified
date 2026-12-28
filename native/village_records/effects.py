"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the numbers that say how the line is laid out
(places in LAYOUT) no other value makes a question, or only by chance, so these have only to change the line that is given out. QUIET says which other numbers
do not show, and why the rule wants that. The list has to be this one exactly. MOVES says, for some numbers, which numbers of the answer change and no other."""
import pathlib, subprocess, sys, tempfile
M = -10 ** 12
OTHER = 'the line is for another village'; NONE = 'nothing is missing'; BESIDE = 'a number stands beside it, and 0 or a mark has none'; ALL_OWN = 'the area own is used for all'
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'match': ([3, 2, 0, 0, 0, 1, 2, 5, 6, 1, 2, 5, 2, 40, 41, 9, 2, 50, 51], {0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 16}, {17: OTHER, 18: OTHER}),
 'animals': ([4, 1, 0, 0, 0, 1, 1, 5, 1, 1, 5, 1, 2, 3, 4, 5, 6, 7, 8, 9, M], {0, 2, 3, 4, 5, 6, 8, 9}, {}),
 'animals, nothing blank': ([4, 0, 0, 0, 0, 1, 1, 5, 1, 1, 5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], {0, 2, 3, 4, 5, 6, 8, 9}, {1: NONE}),
 'numbers': ([51, 1, 0, 1, 10, 1, 4, 1, -1, 0, 0, 2, 0, 1, 10, 0], {0, 5, 6, 15}, {3: BESIDE, 7: BESIDE, 13: BESIDE, 10: BESIDE, 12: BESIDE}), 'numbers without limits': ([51, 0, 0, 0, 0, 1, 1, 1, 5, 0], {0, 2, 4, 5, 6, 9}, {1: 'the limit 0 is met', 7: BESIDE, 8: 'no limit holds it back'}),
 'names': ([52, 0, 0, 0, 0, 1, 2, 1, 2, 97, 98, 1, 1, 99, 1, 3, 1, 2, 65, 98, 1, 1, 99, 1, 1, 100], {0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 17, 21, 24}, {16: BESIDE, 20: BESIDE, 23: BESIDE}),
 'groups, people': ([6, 0, 1, 1, 0, 1, 3, 1, 7, 2, 7, 1, 7, 1, 2, 1, 10, 200, 100, 1, 2, 20, 600, 350, 3], {0, 4, 5, 6, 13, 14}, {2: NONE}),
 'groups, a gap': ([6, 1, 1, 0, 0, 1, 2, 1, 7, 2, 7, 1, 2, 1, 10, 200, 100, 1, 2, 20, M, 350, 3], {0, 4, 5, 6, 11, 12}, {1: 'no village comes twice', 3: 'one place counts, and its index is the mean', 16: 'each place counts the same', 21: 'each place counts the same'}),
 'watersheds, each': ([7, 1, 2, 30, 0, 1, 1, 1, M, 40, 1, 1, 1, 0], {0, 4, 5, 6, 10, 11}, {}),
 'watersheds, column': ([7, 2, 3, 30, 0, 1, 2, 1, M, 40, 2, 50, 60, 1, 1, 2, 1], {0, 4, 5, 6, 13, 14}, {9: ALL_OWN, 12: ALL_OWN}),
 'heights': ([8, 1, 0, 0, 0, 1, 4, 3, 9, M, 5, 0], {0, 2, 3, 4, 5, 6, 11}, {}),
}
# question, a place in it, another number there, and the numbers of the answer that change, each as its place behind the 0 in front, from 1 on.
MOVES = [
 ('match', 13, 44, {12}), ('match', 14, M, {14, 15}), ('match', 17, 7, set()), ('animals', 11, 6, {1, 11, 15}), ('animals', 19, 6, {9, 13, 15}), ('animals', 1, 0, {9, 10, 13, 14, 15, 16}), ('animals', 15, M, {5, 13, 15, 17}),
 ('groups, people', 16, 11, {5}), ('groups, people', 19, 2, {11, 12}), ('groups, people', 18, 200, {8}), ('groups, people', 17, M, {8, 10}), ('groups, people', 1, 1, {3, 4, 5, 7, 8, 10, 11}), ('groups, a gap', 20, 400, {8, 10}), ('groups, a gap', 2, 0, {8, 9}),
 ('watersheds, column', 16, 0, {11}), ('watersheds, column', 12, 61, set()), ('heights', 7, 2, {1, 5}), ('heights', 8, 10, {3, 5}), ('heights', 1, 0, {1, 2, 3, 4, 5, 6}), ('numbers', 8, 0, {5, 7}), ('numbers', 14, 11, {6}), ('numbers', 8, 11, {5, 6}),
]
OTHERS = [0, 1, 2, 3, 4, -1, 5, 6, 7, 9, 10, 20, 30, 31, 45, 50, 95, 97, 100, 200, 1000, -9999, M, 10 ** 6, 10 ** 9]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, v + 32, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='village-records-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        def answers(lines): a.write_text(''.join(' '.join(map(str, l)) + '\n' for l in lines)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_text().split('\n')[:-1]
        for name, (base, layout, quiet) in BASES.items():
            every = [(-1, base), *changed(base)]; first, *rest = answers([l for _, l in every]); numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in layout else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
        for name, i, v, want in MOVES:
            base = BASES[name][0]; x, y = (l.split() for l in answers([base, base[:i] + [v] + base[i + 1:]])); got = {j for j in range(1, len(x)) if x[j] != y[j]} if len(x) == len(y) else y
            if got != want: bad += 1; print(f'{name}, number {i} is {v}: {got} change, and not {want}\n  {" ".join(x)}\n  {" ".join(y)}')
    print(f'effects: {numbers} numbers of {len(BASES)} questions changed alone, and {len(MOVES)} changes looked at closely, {bad} not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
