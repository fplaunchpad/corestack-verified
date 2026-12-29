"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the words that say how the line is laid out
(the first list beside a question) another value makes no question, or only by chance, so these have only to change the line that is given out. The last list
of a question says which other words do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M = e.M; ONE = 'the scale is not looked at when there is no value'; PASS = 'the test is not passed, whatever the band is'
BELOW = 'a band is below 0, whatever is made of it'; WIDE = (-100, 100, 1)
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'clear': (e.clear(e.test(6, 4, 4, 0), e.test(9, 3, 1)), {0, 1, 4, 9}, {6: 'the part is the other allowed number'}),
 'value': (e.value(e.band(7, e.forth(3, 4, 5), e.back(6, 7, 8), lim=WIDE), 9, 2), {0, 4, 13}, {}),
 'on a lower limit': (e.value(e.band(6, lim=(12, 30, 2)), 9, 2), {0, 4, 5}, {7: 'an upper limit from the lower one on'}),
 'missing': (e.value(e.band(M, e.forth(3, 4, 5), lim=WIDE), 9, 2), {0, 4, 9}, {1: ONE, 2: ONE, **{k: 'the band is missing' for k in (5, 6, 7, 8, 10, 11, 12)}}),
 **{f'kind {k}': (e.index(k, e.band(47, e.forth(3, 4, 5), lim=WIDE), e.band(9, e.back(6, 7, 8), lim=WIDE), e.test(5, 6, 4), use=1, a=1000, b=3), {0, 6, 9, 12, 17, 22, 27}, {2: 'no band is below 0', 3: 'the number under it is not 0'}) for k in range(1, 5)},
 'nothing under it': (e.index(1, 2, -2, use=1), {0, 6, 8, 9, 11, 12}, {4: ONE, 5: ONE}),
 'nothing under it, zero': (e.index(4, 2, -2, use=1, zero=1), {0, 6, 8, 9, 11, 12}, {4: '0 at any scale', 5: '0 at any scale'}),
 'no root': (e.index(3, 0, e.band(-1, e.HALVES), use=1), {0, 6, 8, 9, 11, 16}, {3: 'zero has no effect on this kind', 4: ONE, 5: ONE, 12: 'the band is below 0 both ways', 13: 'the band is as far or further below 0'}),
 'below 0': (e.index(1, -2, 5), {0, 6, 8, 9, 11, 12}, {1: BELOW, 3: BELOW, 4: ONE, 5: ONE}),
 'not allowed': (e.index(1, 3, 1, e.test(5, 4)), {0, 6, 9, 12, 13, 15, 16}, {1: PASS, 2: PASS, 3: PASS, 4: PASS, 5: PASS, 11: PASS, 14: PASS}),
 'sum': (e.total([(2, e.band(7, e.forth(3, 4, 5), lim=WIDE)), (-3, e.band(4, e.back(6, 7, 8), lim=WIDE))], e.test(5, 6, 4), use=1, plus=8, over=3, a=9, b=2), {0, 6, 9, 11, 14, 19, 25, 30}, {1: 'no band is below 0'}),
 'sum below 0': (e.total([(0, -7)], a=9, b=2), {0, 6, 7, 10, 11}, {2: ONE, 3: ONE, 4: BELOW, 5: BELOW, 8: BELOW}),
}
def changed(base):
    for i, v in enumerate(base):
        n = int(v) if v != 'M' else 0
        for w in dict.fromkeys(map(str, [n + 1, n - 1, *range(-3, 12), 14, 16, 17, 18, 20, 30, 60, 100, 200, 1000, 65_535, 10 ** 6, 10 ** 8, -100, -1000, -10 ** 6, 'M'])):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='values-') as t:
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
