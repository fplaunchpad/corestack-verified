"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The section, the entry, F, the numbers of lines and
the lengths of texts and lists say how the line is laid out, so these have only to change the line that is given out. The last list of a question says which other
words do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e, model as m
class Layout(int): """A word that says how the line goes on."""
m.bag = lambda l: [m.M if l is None else Layout(len(l)), *(l or [])]; m.table = lambda rows, one: [Layout(0)] if rows is None else [Layout(1), Layout(len(rows)), *(w for r in rows for w in one(r))]
def line(l, *at): return [Layout(v) if i < 2 or i in at else v for i, v in enumerate(l)]
BLANK, LINE = e.BLANK, e.LINE; cs = e.cs
FULL = 'nothing is missing, so skip and strict are the same'; NO_LINE = 'no cell is without a line'; SKIP = 'gaps = skip, and the cell is missing: its reason does not show'; NAMED = 'the name says the class, so the index plays no part'
NO_NAME = 'no name and an empty one are the same'; NO_INDEX = 'no class goes by an index'; LATER = 'the first missing one gives the reason'; OTHER = 'an argument for the other kind of data only'; GONE = 'strict, and another cell of the group is missing'; ONE = 'with villages F has to be 1'
V5 = [('low', (500, 0), (7, 0), cs([3, 4])), (None, (600, 0), (8, 0), cs([90, 10])), (None, (400, 0), (9, 0), cs([1, 2]))]
# Distances that all differ, so that the one of each group that counts is the only one that shows.
D = [31, 20, 10, 61, 62, 63, 5, 6, 73, 72, 71, 11, 12, 13, 14, 43, 42, 41, 44, 52, 51, 81, 91]
S7 = [('b', 'x', (5, 0)), ('a', None, (6, 0)), ('b', 'y', (7, 0)), ('b', 'x', (8, 0))]
L8 = [(1, [5, 6]), (2, [6, 7])]; W8 = [(1, [30, 40]), (2, [50, 60])]
BASES = {  # question, and the quiet places
 'section 5': (line(m.works(0, 0, (400, 600, 0), (7, 100, 0), V5), 10), {2: FULL, 3: NO_LINE, 13: NAMED, 14: NAMED, 33: NO_NAME, 42: NO_NAME}),
 'section 5 with gaps': (line(m.works(1, 1, (400, 600, 0), (3, 120, 0), [('low', BLANK, (7, 0), cs([3, LINE, BLANK])), (None, LINE, (8, 0), cs([90, 30, LINE]))]), 10), {4: NO_INDEX, 5: NO_INDEX, 6: NO_INDEX, 13: NAMED, 14: NAMED, 37: NO_NAME}),
 'section 6': (line(m.services(0, 0, 30, 60, [cs(D)])), {2: FULL, 3: FULL}), 'section 6 with gaps': (line(m.services(1, 0, 30, 60, [cs([31, 20, BLANK, 61, 62, 63, 5, BLANK] + D[8:])])), {3: FULL, 14: SKIP, 24: SKIP}),
 'section 6, strict': (line(m.services(0, 0, 30, 60, [cs([31, BLANK, LINE, 61, 62, 63, 5, 6, BLANK, LINE] + D[10:])])), {4: GONE, 5: GONE, 9: GONE, 14: LATER, 28: LATER, 29: GONE}),
 'section 7': (line(m.settlements(0, S7), 3, 4, 5), {2: FULL, 14: NO_NAME}), 'section 7 with gaps': (line(m.settlements(1, S7 + [('b', 'x', BLANK), ('c', None, LINE), ('c', None, BLANK)]), 3, 4, 5), {14: NO_NAME, 29: NO_NAME, 32: NO_NAME, 44: SKIP, 48: LATER}),
 'section 8, villages': (line(m.villages(0, 3, 20, 0, 0, 0, 2, 1, [5, 6, 7], [L8[0], (2, [6, 7, 8])], [(5, [30]), (6, [10]), (8, [None])]), 9), {7: OTHER, 36: LATER}), 'section 8, works': (line(m.villages(1, 3, 80, 0, 0, 0, 3, 2, [5, 6, 7], L8, W8), 9), {2: ONE, 6: OTHER}),
 'section 8, works of one number': (line(m.villages(1, 3, 45, 0, 0, 0, 3, 1, [5, 6, 7], L8, [(1, [30]), (2, [50])]), 9), {6: OTHER}),
 'section 8, works with gaps': (line(m.villages(1, 3, 55, 1, 0, 1, 3, 2, [5, 6, 7], L8, [(1, [30, None]), (2, [50, 40])]), 9), {2: ONE, 6: OTHER, 31: SKIP}),
}
def values(v): return [w for w in {0, 1, 2, 3, 4, 5, 6, 8, 40, 60, 99, 97, 100, 10 ** 6, 10 ** 7, v - 1, v + 1, v // 2} if w != v]
def main():
    asked = []; bad = 0; bases = BASES
    for name, (l, quiet) in bases.items():
        asked.append((name, None, l))
        for i, v in enumerate(l):
            for w in values(v): asked.append((name, i, e.put(l, (i, w))))
            # A cell as a whole: a value in place of the mark. The words of a missing list and of a missing text are taken as an empty one above.
            if v == m.M and i + 1 < len(l) and 1 <= l[i + 1] <= 5 and not isinstance(l[i + 1], Layout): asked += [(name, i, e.put(l, (i, w), (i + 1, 0))) for w in (0, 7, 100, 700)]
            # And the mark with a reason in place of a value: this shows that the reason is looked at.
            if v == 0 and i > 1 and not isinstance(v, Layout): asked += [(name, i, e.put(l, (i - 1, m.M), (i, w))) for w in range(1, 6)]
    got = e.run(sys.argv[1], [m.text(l) for _, _, l in asked]); seen = {}; first = {}
    if len(got) != len(asked): print('WRONG, ' + got[0] + ', 1 questions not as listed'); return 1
    for (name, i, l), a in zip(asked, got):
        if i is None: first[name] = a
        elif a != first[name] and (a[:2] == '0 ' or isinstance(bases[name][0][i], Layout)): seen.setdefault(name, set()).add(i)
    for name, (l, quiet) in bases.items():
        still = set(range(len(l))) - seen.get(name, set())
        if first[name][:2] != '0 ' or still != set(quiet): bad += 1; print(f'{name}: no effect of {sorted(still - set(quiet))}, and an effect of {sorted(set(quiet) - still)}'); print('  ', list(enumerate(map(int,l))), first[name])
    print(f'{len(asked)} questions, {sum(len(l) for l, _ in bases.values())} words, {bad} questions not as listed'); return int(bad > 0)
if __name__ == '__main__': sys.exit(main())
