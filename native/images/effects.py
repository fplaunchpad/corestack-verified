"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the words that say how the line is laid out
(the first list beside a question) another value makes no question, or only by chance, so these have only to change the line that is given out. The last list
of a question says which other words do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M, D = e.M, e.D
UNUSED = 'the way does not use it, and it has to be 0'; ZONE = 'the zone changes no window, only a refusal'
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'one window': (e.one(3, 9), {0, 1}, {4: UNUSED, 5: UNUSED, 6: UNUSED, 7: ZONE}), 'months': (e.months(2000, 2, 3), {0, 1}, {5: UNUSED, 6: UNUSED, 7: ZONE}), 'a year': (e.year(2000), {0, 1}, {3: UNUSED, 4: UNUSED, 5: UNUSED, 6: UNUSED, 7: ZONE}), 'steps': (e.steps(3, 20, 5, 7, e.CUT), {0, 1}, {7: ZONE}),
 'images': (e.images(0, 1, 0, [(5, 7), (D - 1, M), (D, 3)]), {0, 4}, {10: 'the value of an image outside the window'}),
 'mean above a limit': (e.figure(e.MEAN, [4, M, 9, 1], 3, 2, limit2=5), {0, 3, 11}, {2: 'p is not looked at', 5: 'a limit has no reason', 6: 'there is an image', 7: 'there is a value', 8: 'a value is kept'}),
 'percentile': (e.figure(e.PERCENTILE, [4, 6, 9, 1], 2, p=50), {0, 3, 11}, {4: 'there is no limit', 5: 'there is no limit', 6: 'there is an image', 7: 'there is a value', 8: 'a value is kept'}),
 'above another': (e.figure(e.SUM, [4, 6], other=(9, 0)), {0, 3, 11}, {2: 'p is not looked at', 5: 'the reason beside a number', 6: 'there is an image', 7: 'there is a value', 8: 'a value is kept'}),
 'no image': (e.figure(e.SUM, []), {0, 3, 11}, {1: 'there is no image', 2: 'p is not looked at', 4: 'there is no limit', 5: 'there is no limit', 7: 'the reason is 1', 8: 'the reason is 1', 9: 'there is no figure', 10: 'there is no figure'}),
 'no value': (e.figure(e.SUM, [M]), {0, 3, 11}, {1: 'there is no value', 2: 'p is not looked at', 4: 'there is no limit', 5: 'there is no limit', 6: 'the reason is 2', 8: 'the reason is 2', 9: 'there is no figure', 10: 'there is no figure'}),
 'none kept': (e.figure(e.SUM, [1], limit2=2), {0, 3, 11}, {1: 'nothing is kept', 2: 'p is not looked at', 5: 'a limit has no reason', 6: 'the reason is 3', 7: 'the reason is 3', 9: 'there is no figure', 10: 'there is no figure'}),
 'another is missing': (e.figure(e.SUM, [1], other=(M, 2)), {0, 3, 11}, {1: 'no figure is worked out', 2: 'no figure is worked out', 6: 'they do not matter', 7: 'they do not matter', 8: 'they do not matter', 9: 'there is no figure', 10: 'there is no figure', 12: 'no figure is worked out'}),
 'class, late': (e.classes(e.LATE, [(5, 7), (4, 3), (9, 3), (8, 7), (D, 7)], 0, 1), {0, 5}, {15: 'the class of an image outside the window'}),
 'month by days': (e.month(e.span(2, 18), e.DAYS, e.MEAN_DAY, [(0, 9, 8), (8, M, 4), (12, 7, 8)], 5, 100), {0, 1, 9}, {10: 'an earlier day is no day, and a later one overlaps with the next image', 13: 'the first day of an image without a value', 15: 'the span of an image without a value'}),
 'month by start': (e.month(e.of_month(1970, 1), e.START, e.TOTAL, [(0, 9, 8), (30, 7, 8)]), {0, 1, 9}, {6: 'least is not used by start', 10: 'it begins in the window on each day up to the next image'}),
 'difference': ([6, 0, 5, 3], {0}, {1: 'the sum is not 0'}), 'difference of nothing': ([6, 0, 0, 0], {0}, {}), 'speed': ([7, 3, 5], {0}, {}), 'valid': ([8, 2, 9, 5], {0}, {}),
 'gaps, mean': (e.by_mean(4, 5, [(0, 1), (6, M), (9, 8)], 7, 2), {0, 1, 4, 8}, {5: 'without marks it has to be 0', 11: 'without marks it has to be 0', 14: 'without marks it has to be 0', 17: 'without marks it has to be 0'}),
 'gaps, line': (e.by_line(6, [(0, 1, 5), (3, M, 6), (5, 8, 7), (11, M, 4), (20, 3, 3)], e.COPY, 7, 2, 3), {0, 1, 4, 8}, {14: 'the mark of a date without a value', 20: 'the mark of a date without a value'}),
}
def changed(base):
    for i, v in enumerate(base):
        n = int(v) if v != 'M' else 0
        for w in dict.fromkeys(map(str, [n + 1, n - 1, *range(-3, 12), 14, 16, 17, 18, 20, 30, 60, 100, 200, 366, 1000, 1970, 1980, 2001, 84_000, D - 1, D, 2 * D, 10 ** 8, 'M'])):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='images-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        def answers(lines): a.write_text(''.join(' '.join(l) + '\n' for l in lines)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_text().split('\n')[:-1]
        for name, (base, layout, quiet) in BASES.items():
            base = e.text(base).split(); every = list(changed(base)); first, *rest = answers([base, *(l for _, l in every)]); numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every): sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every, rest) if r != first}; other = {i for (i, _), r in zip(every, rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in layout else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}\n  {" ".join(base)}')
    print(f'effects: {numbers} words of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
