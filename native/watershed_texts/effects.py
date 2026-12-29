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
C5 = 384145882; AT = {0, 1, 2, 3}  # in section 17 the entry, W and Y say how the line is laid out
def years(*l): return [], [k(x) for x in l]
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
 # Sections 15 to 17.
 'a mean of pairs': (m.line(15, 2, 2, 0, 100, 0, 3, [[k(3, 1), k(5, 2), k(4, 4)]]), {0, 1, 6, 7}, {3: 'nothing is missing', 5: 'crit is for the trends'} | reasons(9, 20)),
 'a trend with a gap': (m.line(15, 1, 6, 1, 1, C5, 6, [[[c] for c in k(1, 2, 3, 4, 5, BLANK)]]), {0, 1, 6, 7}, {5: 'S is as large as it can be'} | reasons(9, 18) | {18: MARK, 19: SKIP}),
 'names': (m.line(16, 1, ['Safe', 2]), {0, 2, 3, 4, 9}, {}),
 '307': (m.line(17, 307, 6, (1, 1, C5, 1, 1), [years(9, -5, BLANK, -5, 6, -5)]), AT, reasons(10, 21) | {13: MARK, 14: SKIP}),
 '305': (m.line(17, 305, 6, (5, 1, C5), [(k(6), years(50, 40, 30, 20, 10, 9)[1]), (k(5), years(1, 2, 3, BLANK, 6, 5)[1]), (k(9), years(3, BLANK, 3, 3, BLANK, 3)[1])]), AT, reasons(8, 49) | {29: MARK, 30: SKIP} | {i: 'no other change in this year alone makes a trend' for i in (23, 25, 27)} | {i: 'a body with four known years has no trend' for i in range(37, 49)}),
 '311': (m.line(17, 311, 5, (1, 1, C5, 0, 1), [(k(10), years(5, 4, 3, 2, 1)[1]), (k(30), years(5, 4, 3, 1, 2)[1])], ['Hard-Rock', 'Not-Assessed', 'Alluvial', 'Critical']), AT | {9, 10, 20, 21, 34, 35, 44, 45},
         {54: 'the state of the first watershed is missing'} | reasons(55, 78) | {i: 'no other change in this year alone makes a falling trend' for i in (68, 70, 72)}),
 '316': (m.line(17, 316, 6, (1, C5, 0, 30, 100), [(k(10), [k(10, 60), k(8, 50), k(BLANK, 40), k(5, 30), k(0, 20), k(1, 10)]), (k(30), [k(0, 8), k(1, 10), k(1, 4), k(1, 6), k(0, 2), k(1, BLANK)]), (k(20), [k(1, 9), k(1, 7), k(BLANK, BLANK), k(BLANK, BLANK), k(1, 5), k(1, 4)])]), AT,
         reasons(10, 87) | {57: 'its whole is missing', 61: 'the state of the third watershed is missing'} | {i: MARK for i in (19, 59, 71, 73, 75, 77)} | {i+1: SKIP for i in (19, 59, 71, 73, 75, 77)}),
 '308': (m.line(17, 308, 3, (5, 0, 1, 0), [([], [k(3, 2, 1000, 500, -10, -5, -5), k(1, 1, 1200, 900, 30, -10, BLANK), k(0, 0, 1300, 800, 20, -5, -5)])]), AT, reasons(9, 50) | {30: 'the third season is missing', 32: 'the third season is missing', 34: MARK, 35: SKIP}),
 '306': (m.line(17, 306, 6, (1, 0, 1, 5, 0, 2, C5), [(k(1000), [k(50, 20, 5, 60, 3, 2), k(52, 10, BLANK, 57, 4, 1), k(49, 19, 2, 70, 0, 2), k(56, 20, 4, 60, 4, 0), k(58, 15, 1, 80, 2, 2), k(55, 12, 7, 0, 1, 3)]), (k(3000), [k(100, 50, 10, 120, 0, 3), k(80, 30, 10, 100, 7, 1), k(4, 3, 2, 9, 1, 0), k(30, 7, 3, 20, 4, 2), k(60, 40, 3, 90, 0, 0), k(70, 8, 1, 0, 3, 1)])]), AT,
         reasons(12, 159) | {29: MARK, 30: SKIP, 85: 'only the area of w plays a part'} | {i: 'only the weeks of w play a part' for y in range(6) for i in (95+12*y, 97+12*y)} | {i: 'the whole of this year is 0' for i in (147, 149, 151)}),
 '304': (m.line(17, 304, 2, (1, 300000, 600000, 1, 2), [(k(100), [k(50, 30, 10), k(40, 30, BLANK)]), (k(300), [k(100, 180, 0), k(60, 180, 30)]), (k(100), [k(50, 30, 10), k(BLANK, 30, 9)])]), AT, reasons(10, 51) | {21: MARK, 22: SKIP, 45: MARK, 46: SKIP, 17: 'another crop of this year is missing', 49: 'another crop of this year is missing'}),
 '300': (m.line(17, 300, 0, (150000, 100000, 150000, 1), [(k(150000, 100001, 50001, 30000, 30000, 40000, 1), [])]), AT, reasons(9, 22)),
 '297': (m.line(17, 297, 3, (1, 5, 10, 12, 20), [years(9, 14, BLANK), years(11, 13, 12), years(6, 4, 5)]), AT, reasons(10, 27) | {13: MARK, 14: SKIP}), '312': (m.line(17, 312, 1, (5, 0), [([], [k(3, 2, 3)])]), AT, reasons(7, 12)),
 '313': (m.line(17, 313, 0, (1, 1), [(k(1, 10, 800000, 1, 2, 3, 4), []), (k(3, 20, 100000, 5, 6, 7, 8), []), (k(3, 7, 100, BLANK, 9, 7, 8), [])]), AT, reasons(7, 48) | {40: MARK, 41: SKIP}),
 '298': (m.line(17, 298, 0, (1, 0, 100, 1), [(k(1, 600000, 400000, 7, 5, 3), []), (k(3, 200000, 800000, 1, BLANK, 9), [])]), AT, reasons(9, 32) | {28: MARK, 29: SKIP}),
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
