"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the numbers that say how the line is laid out
(places in LAYOUT) no other value makes a question, or only by chance, so these have only to change the line that is given out. QUIET says which other numbers
do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
M = -10 ** 12
GAPS = 'nothing is missing, or first asks for one village'; W = 'W decides only which watersheds may be asked for'; NOBODY = 'the line is outside the tehsil, and others are full'; ALONE = 'with equal weights the areas are left alone'
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'first': ([3, 0, 0, 0, 4, 1, 1, 1, 1, 1, 2, 11, 12, 1, 1, 11, 1, 2, 3, 4, 1, 1, 11, 1, 2, 1, 1, 11, 5], {0, 5, 7, 8, 10, 13, 14, 20, 21, 25, 26}, {3: GAPS, 4: W}),
 'largest, skip': ([3, 0, 1, 1, 4, 1, 1, 1, 1, 1, 2, 11, 12, 1, 2, 11, 1, 2, 3, 4, 12, 5, 6, 7, M, 1, 2, 11, 1, 2, 12, 3, M, 1, 1, 12, 5], {0, 5, 7, 8, 10, 13, 14, 25, 26, 33, 34}, {4: W, 31: 'the small animals beside it are missing'}),
 'largest, any': ([3, 1, 1, 0, 4, 2, 1, 2, 1, 2, 1, 1, 11, 2, 2, 11, 12, 1, 2, 11, 7, 6, 5, 9, 12, 8, 7, 4, 3, 1, 2, 11, 1, 2, 12, 3, 4, 1, 2, 11, 6, 12, 5], {0, 5, 8, 9, 11, 14, 17, 18, 29, 30, 37, 38}, {3: GAPS, 4: W}),
 'features': ([4, 2, 2, 1, 4, 1, 1, 2, 1, 0, M, 2, 1, 1, 9, 1, 1], {0, 3, 4}, {8: 'the line is not full, and is counted nowhere', 10: 'the line is not full', 15: NOBODY, 16: NOBODY}),
 'blank lines alone': ([4, 1, 1, 1, 2, 1, 0, M, 2, 0, 1], {0, 3, 4}, {5: 'the line is not full', 7: 'the line is not full', 8: 'the line is not full', 10: 'the line is not full'}),
 'heights, equal': ([5, 1, 0, 3, 1, 2, 1, 10, 60, 30, 2, 20, 70, 50, 1, 1, 1, 9], {0, 4, 5, 14, 15}, {16: ALONE, 17: ALONE}),
 'heights, area': ([5, 0, 1, 2, 1, 2, 1, 10, 60, 30, 2, 20, 70, 50, 1, 2, 1, 9, 2, 4], {0, 4, 5, 14, 15}, {1: GAPS}),
 'panchayats': ([6, 4, 101, 103, M, 104, 6, 101, 9, 102, 9, 103, 10, 101, 10, 104, M, 105, 77], {0, 1, 6}, {15: 'the line has no panchayat'}),
}
OTHERS = [0, 1, 2, 3, 4, -1, 5, 7, 9, 10, 11, 12, 13, 20, 50, 60, 77, 100, 101, 102, 103, 104, 105, 1000, M, 10 ** 6, 10 ** 7, 10 ** 8, 10 ** 13]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, v + 32, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='village-indicators-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        for name, (base, layout, quiet) in BASES.items():
            every = [(-1, base), *changed(base)]; a.write_text(''.join(' '.join(map(str, l)) + '\n' for _, l in every)); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]; numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in layout else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
    print(f'effects: {numbers} numbers of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
