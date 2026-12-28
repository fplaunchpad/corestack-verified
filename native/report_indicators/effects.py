"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the numbers that say how the line is laid out
(places in LAYOUT) no other value makes a question, or only by chance, so these have only to change the line that is given out. QUIET says which other numbers
do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
M = -10 ** 12
W = 'W decides only which watersheds may be asked for'; OTHER = 'the line is for a watershed that is not asked for'; NONE = 'the argument is not looked at when nothing is missing, or when nothing can be'
TWICE = 'its value is a mark, and a blank is missing too'
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'cells': ([2, 0, 0, 4, 1, 0, 2, 1, 2, 2, 50, 3, 7], {0, 1, 2, 4, 5, 7, 8}, {3: W, 12: OTHER}),
 'worse, all': ([3, 0, 30, 4, 1, 0, 1, 1, 1, 1, 10, 21, 1, 1, 1, 5, 6, 7, 31], {0, 4, 5, 7, 8, 12, 13}, {3: W}),
 'worse, less': ([3, 1, 30, 4, 1, 0, 1, 1, 1, 1, 10, 21, 1, 1, 1, 10, 10, 11, 5], {0, 4, 5, 7, 8, 12, 13}, {3: W, 18: 'all plays no part with less'}),
 'trees': ([4, 75, 0, 4, 1, 0, 1, 1, 1, 1, 5, 1, 1, 1, 100, 3], {0, 2, 4, 5, 7, 8, 11, 12}, {3: W}),
 'name': ([5, 1, 9, *map(ord, 'Hard-Rock')], {0, 2}, {}), 'landform': ([51, 2], {0}, {}),
 'share, skip': ([6, 1, 0, 4, 1, 3, 1, 1, 1, 1, 100, 10, M, 30, 1, 1, 1, 50], {0, 2, 4, 5, 7, 8, 14, 15}, {3: W}),
 'share, nothing missing': ([6, 0, 0, 4, 1, 2, 1, 1, 1, 1, 100, 10, 30, 1, 1, 1, 50], {0, 2, 4, 5, 7, 8, 13, 14}, {1: NONE, 3: W}),
 'upstream and fires': ([7, 1, 0, 4, 1, 0, 1, 1, 1, 1, 3, 2, 3, 5, 1, 1, 1, M], {0, 2, 4, 5, 7, 8, 10, 14, 15}, {3: W}),
 'nutrient': ([8, 0, 280, 4, 1, 0, 1, 1, 1, 1, *range(200, 301, 10), 1, 1, 1, 100], {0, 4, 5, 7, 8, 21, 22}, {3: W}),
 'loss, skip': ([9, 1, 0, 4, 1, 0, 1, 1, 1, 1, 30, M, 90, 1, 1, 1, 5, 6], {0, 2, 4, 5, 7, 8, 13, 14}, {3: W}),
 'streams': ([10, 0, 0, 4, 1, 0, 1, 1, 1, 1, 2, 15, 25], {0, 1, 2, 4, 5, 7, 8, 10}, {3: W}),
 'ever cropped, latest': ([11, 1, 2025, 4, 1, 2, 1, 2024, 2026, 1, 1, 1, M, 40, 60], {0, 4, 5, 9, 10}, {3: W, 12: 's is looked at only when no year is taken', 14: 'its year is after the one asked for'}),
 'ever cropped, s': ([11, 0, 2025, 4, 1, 1, 1, 2024, 1, 1, 1, 9, 40], {0, 4, 5, 8, 9}, {3: W, 12: 'the year is another than the one asked for'}),
 'weeks': ([12, 0, 0, 4, 1, 0, 1, 1, 1, 1, 5, 0, 1, 2, 3, 3], {0, 1, 2, 4, 5, 7, 8, 10}, {3: W}),
 'reading': ([21, 2, -1, -9999, 3, 1, 0, 1, -1, 1, -9999], {0, 1, 4}, {7: TWICE, 9: TWICE}), 'reading a blank': ([21, 1, -1, 1, 0, 7], {0, 1, 3}, {2: 'the column has no value', 5: 'a blank has no value'}),
 'writing': ([22, 1, -9999, 2, 0, M], {0, 1, 3}, {}), 'writing without a mark': ([22, 0, 0, 2, 0, M], {0, 1, 2, 3}, {}),
}
OTHERS = [0, 1, 2, 3, 4, -1, 5, 7, 9, 10, 20, 30, 31, 32, 45, 50, 95, 97, 100, 200, 281, 1000, -9999, M, 2000, 2024, 2025, 2026, 2027, 10 ** 6, 10 ** 9, 10 ** 10]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, v + 32, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='report-indicators-') as t:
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
