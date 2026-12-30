"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The words that say how the line is laid out, which are the
section, the entry, W, the counts and the lengths, have only to change the line that is given out. Which other words do not show stands in QUIET, with the reason why the
rule wants that. The list has to be this one exactly."""
import os, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e, model as m
BLANK, LINE = e.BLANK, e.LINE; MEAN, TREND, PART, TOTAL, YEARS, THERE, NAME, VILLAGE = range(1, 9)
def parts(q):
    """What each word is: laid out, a cell's value or reason, a sign of a name, and so on."""
    W, C, N, V, F, P = q[2], *q[6:11]; o = ['section', 'entry', 'W', 'unknown', 'unrated', 'crit', *['count'] * 5]; on = lambda *w: o.extend(w); at = lambda: q[len(o)]
    for _ in range(C): n = at(); on('count', *['value', 'reason'] * (n * W))
    for _ in range(N * W): on('count', *(['reason'] if at() == 0 else ['count'] + ['sign'] * q[len(o) + 1]))
    if at() == 0: on('count')
    else:
        on('count'); n = at(); on('count')
        for _ in range(n): on('key'); k = at(); on('count', *['entry'] * (k or 0))
    for _ in range(V):
        if at() == 0: on('count')
        else: on('count'); n = at(); on('count', *['key', 'amount'] * n)
    for _ in range(F): k = q[len(o) + 3]; on('kind', 'gaps', 'extra', 'count', *['column'] * k)
    for _ in range(P): k = q[len(o) + 1]; on('counted', 'count', *['figure', 'sign of a test', 'above', 'below'] * k)
    assert len(o) == len(q); return o
# The figures are asked for their exact values, so a change of a cell shows.
def exact(*v): return [(1, [(i, 1, up, down)]) for i, (up, down) in enumerate(v, 1)]
ROWS = m.line([[[3, 5, 1, 7, 9], [2, 4, 6, 8, 1]], [[10, 20, 4, 14, 36], [8, 8, 12, 32, 2]], [[4], [LINE]]], [], None, [], [(MEAN, 1, 0, [1]), (PART, 1, 0, [1, 2]), (TOTAL, 0, 0, [1, 2]), (YEARS, 1, 20, [1, 2]), (THERE, 1, 0, [3]), (MEAN, 1, 0, [3])],
    exact((5, 1), (31, 100), (109, 1), (3, 1), (1, 1), (4, 1)) + [(1, [(1, 3, 4, 1), (3, 4, 110, 1)])])
GAPS = m.line([[[BLANK, 5, 1, 7]], [[10, 20, BLANK, 14]]], [], None, [], [(MEAN, 1, 0, [1]), (TOTAL, 0, 0, [1]), (YEARS, 0, 20, [1, 2]), (PART, 1, 0, [1, 2]), (MEAN, 1, 0, [2])], exact((13, 3), (1, 1), (1, 1), (3, 8), (44, 3)))
TURNS = m.line([[[1, 2, 3, 4, 5, 6]], [[6, 5, 4, 3, 2, 1]]], [], None, [], [(TREND, 1, 0, [1]), (TREND, 0, 0, [2])], exact((1, 1), (-1, 1)))
TEXTS = m.line([], [['safe', 2], ['Not Accessed', '']], None, [], [(NAME, 1, 1, [1]), (NAME, 1, 1, [2])], exact((0, 1), (4, 1)), W=2)
SEATS = m.line([], [], [(1, [11, 12]), (2, [13]), (1, [11, 12]), (3, None)], [[(11, 18), (12, 5), (13, 7), (11, 18)], [(12, 40), (11, 1), (13, None)]], [(VILLAGE, 1, 0, [1]), (VILLAGE, 1, 0, [2])],
    [(1, [(1, 3, 17, 1), (2, 3, 33, 1)]), (0, [(1, 1, 5, 1)]), (1, [(1, 4, 6, 1), (2, 1, 1, 1)]), (1, [(1, 1, 7, 1)]), (1, [(2, 4, 2, 1)])], W=3)
REST = 'only 0 is no refusal, as this kind has no limit and no table'; FULL = 'nothing is missing in these cells, or skip gives what strict gives'; NAMED = 'gaps has no effect on names and villages'
CHANCE = 'no trend is asked for'; RATED = 'no class is not assessed'; KNOWN = 'nothing is unknown'; WHATEVER = 'the figure is unknown, whatever the condition asks'; LEFT = 'the cell is left out with skip, so its reason does not show'; ORDER = 'an earlier missing cell gives the reason, or the other columns add up to no other state'
ZERO = 'the limit is 0, so what it is divided by has no effect'; NEAR = 'each other value that is taken gives the same states'; ALONE = 'each other kind is refused here, or gives the same states'
BASES = {'rows': ROWS, 'gaps': GAPS, 'trends': TURNS, 'names': TEXTS, 'villages': SEATS}
# question: {what the word is: (which of these, counted from 0, and why)}
SHOWN = {
 'rows': {'below': ([6], NEAR), 'column': ([5, 6, 7], NEAR), 'crit': ([0], CHANCE), 'extra': ([0, 1, 2, 4, 5], REST), 'gaps': ([0, 1, 2, 3, 4, 5], FULL), 'kind': ([3], ALONE), 'unrated': ([0], RATED)},
 'gaps': {'above': ([1, 2], WHATEVER), 'below': ([1, 2], WHATEVER), 'sign of a test': ([1, 2], WHATEVER), 'column': ([1, 2, 3], ORDER), 'crit': ([0], CHANCE), 'extra': ([0, 1, 2, 3, 4], REST), 'kind': ([1, 2], ALONE), 'reason': ([6], LEFT), 'unrated': ([0], RATED)},
 'trends': {'extra': ([0, 1], REST), 'gaps': ([0, 1], FULL), 'reason': ([0, 1, 2, 3, 4, 5], LEFT), 'unknown': ([0], KNOWN), 'unrated': ([0], RATED)},
 'names': {'below': ([0], ZERO), 'crit': ([0], CHANCE), 'gaps': ([0, 1], NAMED), 'kind': ([0, 1], ALONE)},
 'villages': {'below': ([1], NEAR), 'crit': ([0], CHANCE), 'extra': ([0, 1], REST), 'gaps': ([0, 1], NAMED), 'kind': ([0, 1], ALONE), 'unrated': ([0], RATED)},
}
QUIET = {q: {(what, i): why for what, (l, why) in d.items() for i in l} for q, d in SHOWN.items()}
def values(what, v):
    if what == 'reason': return [w for w in range(7) if w != v] + [None]
    l = {0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 97, 115, 10 ** 9, 485_999_999, 486 * 10 ** 6, m.A14, (v or 0) - 1, (v or 0) + 1}; return [w for w in l if w != v] + ([] if v is None else [None])
def ask(program):
    asked, bad = [], 0
    for name, q in BASES.items():
        o = parts(q); asked.append((name, None, q))
        for i, w in enumerate(q):
            for v in values(o[i], w): asked.append((name, i, e.put(q, (i, v))))
            if o[i] == 'value': asked += [(name, i + 1, e.put(q, (i, None), (i + 1, r))) for r in range(1, 6) if r != q[i + 1]] + ([(name, i, e.put(q, (i, v), (i + 1, 0))) for v in (0, 1, 7)] if w is None else [])
    got = e.run(program, [m.text(q) for *_, q in asked]); seen, base = {}, {}
    if len(got) != len(asked): print('WRONG, ' + got[0]); sys.exit(1)
    for (name, i, q), a in zip(asked, got):
        if i is None: base[name] = a
        elif a != base[name] and (a[:2] == '0 ' or parts(BASES[name])[i] in ('section', 'entry', 'W', 'count')): seen.setdefault(name, set()).add(i)
    for name, q in BASES.items():
        o = parts(q); quiet = {(o[i], o[:i].count(o[i])) for i in range(len(q)) if i not in seen.get(name, set())}; listed = set(QUIET.get(name, {}))
        if base[name][:2] != '0 ' or quiet != listed: bad += 1; print(f'{name}: no effect of {sorted(quiet - listed)}, and an effect of {sorted(listed - quiet)}')
    print(f'{len(asked)} questions, {sum(map(len, BASES.values()))} words, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(ask(sys.argv[1]) > 0)
