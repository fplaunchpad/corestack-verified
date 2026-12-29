"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the words that say how the line is laid out
(the first list beside a question) another value makes no question, or only by chance, so these have only to change the line that is given out. The last list of a question says which other words
do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model as m
k = lambda *l: [c if isinstance(c, tuple) else (c, 0) for c in l]
BLANK = (None, 4); q = lambda *l: [((x, 1), 0) if isinstance(x, int) else x if x[0] is None else (x, 0) for x in l]
REASON = 'a known value has the reason 0 and no other, and a mark has one'
MARK = 'one half of a mark: no number can stand beside its reason'
OTHER = 'it says only that the year has figures, which the first watershed says too'
SKIP = 'gaps = skip, and the cell is missing: its reason does not show'
def reasons(first, last): return {i: REASON for i in range(first, last, 2)}
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'group': (m.line(3, 3, 5, 1, 3, 0, 0, k(4, 5, 6)), {0, 7, 8}, {6: 'no member is missing'} | reasons(10, 15)),
 'group with a gap': (m.line(3, 3, 5, 1, 2, 0, 1, k(4, 6, BLANK)), {0, 7, 8}, {10: REASON, 12: REASON, 13: MARK, 14: SKIP}),
 'compactness': (m.line(4, *k(4000000, 10**10)), {0}, reasons(2, 5)), 'side': (m.line(5, 1, *k(1, 5, 2, 5)), {0}, reasons(3, 10)),
 'largest': (m.line(6, 100, 2, k(300, 100, 99, 300, 200)), {0, 3, 4}, reasons(6, 15)),
 'mix, distance': (m.line(7, 0, 100, k(57, 43, 0, 0, 0), k(40, 58, 1, 1, 0)), {0, 3, 4}, reasons(6, 25)), 'mix, divergence': (m.line(7, 1, 14, k(58, 42, 0, 0, 0), k(43, 57, 0, 0, 0)), {0, 3, 4}, reasons(6, 25)),
 'parts': (m.line(8, 5, 20, (60, 0), k(10, 20, 5)), {0, 3}, {5: REASON} | reasons(7, 12)),
 'drought': (m.line(9, 5, 0, 0, 49, 0, 0, [k(3, 2, 100, 50), k(4, 0, 200, 130), k(0, 0, 100, 60)]), {0, 7}, {3: 'nothing is missing'} | reasons(9, 32)),
 'drought, ratios and falls': (m.line(9, 5, 0, 1, 49, 1, 1, [k(3, 2, 100, 50), k(4, 0, 200, 130), k(0, 0, 100, 60), k(1, 1, BLANK, 3)]), {0, 7}, {36: MARK, 37: SKIP} | reasons(9, 36) | {39: REASON}),
 'groundwater': (m.line(10, 1, 1, *k(0, 0, 1, 2)), {0}, reasons(4, 11)), 'groundwater, hard rock': (m.line(10, 1, 1, *k(0, 0, 0, 2)), {0}, reasons(4, 9) | {9: 'hard rock has no text, whatever stage is', 10: 'hard rock has no text, whatever stage is'}),
 'latest': (m.line(11, 1, 0, 0, 2, [[k(30, 5), k(40, 5)], [k(30, 1), k(0, 0)]], [[1]]), {0, 4, 5, 6, 7, 24}, {8: 'an earlier year', 10: 'an earlier year', 14: OTHER, 18: OTHER} | reasons(9, 24)),
 'patterns': (m.line(12, 0, [0, 1, 0], [(1, [(1, 3, (5, 2)), (2, 6, (4, 3))]), (1, [(3, 1, (7, 1))])], [[((3, 1), 0), [((5, 4), 0)], ((7, 1), 0)]]), {0, 2, 3, 4, 5, 6, 7, 9, 19, 27, 28}, {1: 'nothing is missing'} | {i: REASON for i in (26, 31, 34)}),
 'patterns with a gap': (m.line(12, 0, [0], [(1, [(1, 3, (5, 2))])], [[BLANK]]), {0, 2, 3, 4, 5, 7}, {8: 'there is one figure only'} | {i: 'the figure is missing' for i in (9, 10, 11)} | {12: MARK, 13: MARK}),
 'published patterns': (m.line(120, 0, m.KINDS, m.PUBLISHED, [q(1, -1, 2, 2, (29, 100), -1, 31*m.HA, 31*m.HA, 51*m.HA, 1)+[q(18), q(34)]+q((199, 2))]), {0, 2, 33, 34, 38, 39}, {1: 'nothing is missing', 4: 'a comparison with 0'} | {i: REASON for i in (*range(5, 33, 3), 37, 42, 45)}),
}
def changed(base):
    for i, v in enumerate(base):
        n = int(v) if v != 'M' else 0
        for w in dict.fromkeys(map(str, [n+1, n-1, *range(-3, 10), 14, 15, 16, 17, 18, 20, 30, 33, 34, 50, 59, 99, 100, 101, 199, 200, 250, 1000, 10**6, 10**10, 5*10**9+1, 10**14, -10**14, 'M'])):
            if w != v: yield i, base[:i]+[w]+base[i+1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='watershed-texts-') as t:
        a, b = pathlib.Path(t)/'in', pathlib.Path(t)/'out'; bad = numbers = 0
        def answers(lines): a.write_text(''.join(' '.join(l)+'\n' for l in lines)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_text().split('\n')[:-1]
        for name, (base, layout, quiet) in BASES.items():
            base = base.split(); every = list(changed(base)); first, *rest = answers([base, *(l for _, l in every)]); numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every): sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every, rest) if r != first}; other = {i for (i, _), r in zip(every, rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in layout else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got-set(quiet))}; listed, and with an effect: {sorted(set(quiet)-got)}\n  {" ".join(base)}')
    print(f'effects: {numbers} words of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
