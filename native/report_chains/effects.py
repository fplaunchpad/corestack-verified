"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The section, the entry, W and Y say how the line is
laid out, so these have only to change the line that is given out. The last list of a question says which other words do not show, and why the rule wants that. The
list has to be this one exactly."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e, model as m
BLANK, A14 = e.BLANK, 10 ** 14
REASON = 'a known value has the reason 0 and no other'; MARK = 'no number can stand beside its reason'
S2 = [[700, 310, 420, 60, 900, 81, 100, 200, 300, 401, 50, 71, 82, 93, 104, 115, 126], [301, 230, 150, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]]
S3 = [[5, [3, 2, 2], [4, 1, 2], [0, 0, 2]], [2, [3, 3, 1], [3, 3, 1], [0, 0, 3]], [3, [0, 0, 4], [0, 0, 2], [3, 3, 0]], [4, [0, 0, 0], [0, 0, 0], [0, 0, 0]]]
S4 = [[2, *[[4 + j, 5 + j, 10 + j] for j in range(5)]], [3, *[[31, 30, 100 - j] for j in range(5)]]]
CROP = 'one crop outside kharif on the plains is no farmland with single = kharif'
WHOLE = 'with whole the weight is the area, and the two shares have no effect'
FULL = 'nothing is missing, so skip and strict are the same'
SKIP = 'gaps = skip, and the cell is missing: its reason does not show'; LOST = 'the other weeks of the year are missing, so the year is left out'; OTHER = 'no cell is without a line'
FIRST = 'the first missing one gives the reason'; NONE = 'the watershed has no score, so its area is not used'; WET = 'there is no dry year'
DRY = 'the year has no water, and with dry = out it is left out'; KNOWN = 'every figure of a watershed is known, so nothing is open'
def gap(l, i): return e.put(l, (i, None), (i + 1, 4))
# question, and the quiet places
BASES = {
 'section 2': (m.line(2, 0, 0, 0, 0, sheds=S2), {4: FULL, 5: FULL}), 'section 2, kharif': (m.line(2, 0, 0, 1, 0, sheds=S2), {4: FULL, 5: FULL, 36: CROP, 37: CROP, 70: CROP, 71: CROP}),
 'section 2, whole': (m.line(2, 0, 0, 0, 1, sheds=S2), {4: FULL, 5: FULL, **{i: WHOLE for i in (10, 11, 12, 13, 44, 45, 46, 47)}}),
 'section 2 with a gap': (gap(gap(m.line(2, 1, 1, 0, 0, sheds=S2), 14), 50), {5: OTHER}), 'section 2 without a line': (e.put(m.line(2, 1, 1, 0, 0, sheds=S2), (18, None), (19, 2)), {4: FULL}),
 'section 3': (m.line(3, 0, 0, 5, 0, 0, 2, 2, 1, sheds=S3), {4: FULL, 5: FULL}), 'section 3, all': (m.line(3, 0, 0, 5, 1, 0, 1, 2, 0, sheds=S3), {4: FULL, 5: FULL}),
 'section 3 with a gap': (gap(gap(m.line(3, 1, 0, 5, 0, 0, 1, 2, 1, sheds=S3), 16), 40), {5: KNOWN, 14: LOST, 15: LOST, 17: SKIP, 41: SKIP, 42: LOST, 43: LOST}),
 'section 3, no spells': (m.line(3, 1, 0, 5, 0, 0, 1, 2, 1, sheds=[[5, [3, 2, BLANK], [3, 1, BLANK]], [2, [1, 0, 2], [3, 3, 2]], [4, [1, 0, BLANK], [2, 2, BLANK]]]), {25: FIRST, 53: FIRST}),
 'section 4': (m.line(4, 0, 0, 0, 40, 100, 0, sheds=S4), {4: FULL, 5: FULL, 9: WET}), 'section 4 with a gap': (gap(e.put(m.line(4, 1, 0, 0, 40, 100, 0, sheds=S4), (34, 0)), 12), {5: KNOWN, 13: SKIP, 30: DRY, 31: DRY, 32: DRY, 33: DRY}),
 'section 4, no zaid': (m.line(4, 1, 0, 0, 40, 100, 0, sheds=[S4[0], [3, *[[31, BLANK, 100 - j] for j in range(5)]]]), {9: WET, 42: NONE, 43: NONE, **{i: FIRST for i in (53, 59, 65, 71)}}),
}
def values(l, i):
    v = l[i]; cell = i >= 4 + len(e.HIGH[l[0]]) and (i - len(e.HIGH[l[0]])) % 2 == 1
    if cell: return [0, 1, 2, 3, 4, 5]
    return [w for w in {0, 1, 2, 3, 6, 40, 60, 99, 100, 10 ** 6, 486 * 10 ** 6, 10 ** 9, A14, (v or 0) - 1, (v or 0) + 1, (v or 0) // 2} if w != v] + ([] if v is None else [None])
if __name__ == '__main__':
    asked = []; bad = 0
    for name, (l, quiet) in BASES.items():
        asked.append((name, None, l)); n = 4 + len(e.HIGH[l[0]])
        for i in range(len(l)):
            for v in values(l, i): asked.append((name, i, e.put(l, (i, v))))
            # A cell as a whole: another reason, or a value in place of the mark.
            if i >= n and (i - n) % 2 == 0: asked += [(name, i + 1, e.put(l, (i, None), (i + 1, r))) for r in range(1, 6) if r != l[i + 1]] + ([(name, i, e.put(l, (i, v), (i + 1, 0))) for v in (0, 1, 7)] if l[i] is None else [])
    got = e.run(sys.argv[1], [m.text(l) for _, _, l in asked]); seen = {}; base = {}
    if len(got) != len(asked): print('WRONG, ' + got[0] + ', 1 questions not as listed'); sys.exit(1)
    for (name, i, l), a in zip(asked, got):
        if i is None: base[name] = a
        elif a != base[name] and (a[:2] == '0 ' or i < 4): seen.setdefault(name, set()).add(i)
    for name, (l, quiet) in BASES.items():
        still = set(range(len(l))) - seen.get(name, set())
        if base[name][:2] != '0 ' or still != set(quiet): bad += 1; print(f'{name}: no effect of {sorted(still - set(quiet))}, and an effect of {sorted(set(quiet) - still)}')
    print(f'{len(asked)} questions, {sum(len(l) for l, _ in BASES.values())} words, {bad} questions not as listed'); sys.exit(bad > 0)
