"""Faults planted in pattern_engine.py, one at a time, and whether the made-up questions find them.

    planted.py [SEED]

A fault is a piece of the text of the program, the first of its kind, and what stands there in its place, or two of the
three names of a refusal that change places. It is found when at least 20 of the 2,000 questions of one kind, or one of
`large`, get another answer. The others are printed. It ends with an error when one of them is not in NOT_FOUND.
"""
import signal
import sys

import made_up

REFUSALS = [
    ("return v is None or not low <= v <= high", "return v is not None and not low <= v <= high"), ("    refuse_if(outside(q['W'], 0, 100_000), 'Argument')      # also when the rest cannot be read\n    figures, patterns = q['figures'], q['patterns']\n", "    figures, patterns = q['figures'], q['patterns']\n    refuse_if(outside(q['W'], 0, 100_000), 'Argument')\n"),
    ("outside(q['W'], 0, 100_000)", "outside(q['W'], -1, 100_000)"), ("outside(q['W'], 0, 100_000)", "outside(q['W'], 1, 100_000)"), ("outside(q['W'], 0, 100_000)", "outside(q['W'], 0, 100_001)"), ("outside(q['W'], 0, 100_000)", "outside(q['W'], 0, 99_999)"), ("q['unknown'] not in ('open', 'fails') or ", ""), ("q['unrated'] not in ('stressed', 'blank') or ", ""),
    ("outside(q['crit'], 0, 10**9)", "outside(q['crit'], -1, 10**9)"), ("outside(q['crit'], 0, 10**9)", "outside(q['crit'], 1, 10**9)"), ("outside(q['crit'], 0, 10**9)", "outside(q['crit'], 0, 10**9 + 1)"), ("outside(q['crit'], 0, 10**9)", "outside(q['crit'], 0, 10**9 - 1)"), (" or figure['gaps'] not in ('strict', 'skip')", ""),
    ("figure['gaps'] not in ('strict', 'skip')", "kind not in ('there', 'name', 'village') and figure['gaps'] not in ('strict', 'skip')"), ("'mean': (1, 1)", "'mean': (1, 2)"), ("'part': (2, 2)", "'part': (2, 3)"), ("'part': (2, 2)", "'part': (1, 2)"), ("'total': (1, 20)", "'total': (0, 20)"), ("'total': (1, 20)", "'total': (1, 21)"), ("'total': (1, 20)", "'total': (1, 19)"),
    ("'years': (1, 20)", "'years': (1, 21)"), ("'years': (1, 20)", "'years': (1, 19)"), ("outside(c, 1, len(there))", "outside(c, 0, len(there))"), ("outside(c, 1, len(there))", "outside(c, 1, len(there) + 1)"), ("    if kind != 'part' and len(set(columns)) < len(columns):\n        return True\n", ""), ("kind != 'part' and len(set(columns))", "kind == 'total' and len(set(columns))"), ("kind != 'part' and len(set(columns))", "len(set(columns))"),
    ("kind in ('part', 'years') and len({there", "kind == 'part' and len({there"), ("kind in ('part', 'years') and len({there", "kind == 'years' and len({there"), ("kind in ('part', 'years') and len({there", "kind in ('part', 'years', 'total') and len({there"), ("['years'] > 1:", "['years'] > 2:"), ("['years'] > 1:", "['years'] != 1:"), ("outside(figure['limit'], -WEEKS, WEEKS)", "outside(figure['limit'], -AMOUNT, AMOUNT)"),
    ("outside(figure['limit'], -WEEKS, WEEKS)", "outside(figure['limit'], -WEEKS - 1, WEEKS)"), ("outside(figure['limit'], -WEEKS, WEEKS)", "outside(figure['limit'], -WEEKS, WEEKS + 1)"), ("outside(figure['limit'], -WEEKS, WEEKS)", "outside(figure['limit'], 1 - WEEKS, WEEKS - 1)"), ("counted not in (0, 1) or ", ""), ("outside(figure, 1, figures)", "outside(figure, 0, figures)"), ("outside(figure, 1, figures)", "outside(figure, 1, figures + 1)"),
    ("sign not in SIGNS or ", ""), ("outside(top, -LARGEST, LARGEST)", "outside(top, -LARGEST - 1, LARGEST)"), ("outside(top, -LARGEST, LARGEST)", "outside(top, -LARGEST, LARGEST + 1)"), ("outside(top, -LARGEST, LARGEST)", "outside(top, 1 - LARGEST, LARGEST - 1)"), ("outside(under, 1, LARGEST)", "outside(under, 0, LARGEST)"), ("outside(under, 1, LARGEST)", "outside(under, 1, LARGEST + 1)"), ("outside(under, 1, LARGEST)", "outside(under, 1, LARGEST - 1)"),
    ("len(figures) > 1_000", "len(figures) > 1_001"), ("len(figures) > 1_000", "len(figures) >= 1_000"), ("len(patterns) > 100", "len(patterns) > 101"), ("len(patterns) > 100", "len(patterns) >= 100"), ("outside(len(conditions), 1, 20)", "outside(len(conditions), 0, 20)"), ("outside(len(conditions), 1, 20)", "outside(len(conditions), 1, 21)"), ("outside(len(conditions), 1, 20)", "outside(len(conditions), 1, 19)"),
    ("outside(column['years'], 1, 1_000)", "outside(column['years'], 0, 1_000)"), ("outside(column['years'], 1, 1_000)", "outside(column['years'], 1, 1_001)"), ("outside(column['years'], 1, 1_000)", "outside(column['years'], 1, 999)"), ("len(villages) > 10_000 for _, villages", "len(villages) > 10_001 for _, villages"), ("len(villages) > 10_000 for _, villages", "len(villages) >= 10_000 for _, villages"),
    ("len(villages) > 10_000 for _, villages", "len(set(villages)) > 10_000 for _, villages"), ("len(villages) > 10_000 for _, villages", "_ <= q['W'] and len(villages) > 10_000 for _, villages"), ("len(text) > 1_000", "len(text) > 1_001"), ("len(text) > 1_000", "len(text.strip() if isinstance(text, str) else text) > 1_000"), ("outside(reason, 0, 5) or (v is None)", "outside(reason, 0, 6) or (v is None)"), ("outside(reason, 0, 5) or (v is None)", "outside(reason, -1, 5) or (v is None)"),
    (" or (v is None) != (reason != 0)", ""), ("(v is None) != (reason != 0) or v is not None", "v is None and reason == 0 or v is not None"), (" or v is not None and outside(v, low, AMOUNT)", ""), ("outside(v, low, AMOUNT)", "outside(v, low - 1, AMOUNT)"), ("outside(v, low, AMOUNT)", "outside(v, low, AMOUNT + 1)"), ("outside(v, low, AMOUNT)", "outside(v, low + 1, AMOUNT - 1)"), ("outside(reason, 0, 5) or (text is None)", "outside(reason, 0, 6) or (text is None)"), ("(text is None) != (reason != 0) or ", ""),
    ("outside(sign, 0, 1_114_111)", "outside(sign, -1, 1_114_111)"), ("outside(sign, 0, 1_114_111)", "outside(sign, 0, 1_114_112)"), ("key is None or key < 1", "key is not None and key < 1"), ("key is None or key < 1", "key is None or key < 0"), ("[q['lists'], *q['values']]", "[q['lists']]"), ("[q['lists'], *q['values']]", "q['values']"), ("v is not None and outside(v, -AMOUNT, AMOUNT) for layer", "v is not None and outside(v, -AMOUNT - 1, AMOUNT) for layer"),
    ("v is not None and outside(v, -AMOUNT, AMOUNT) for layer", "v is not None and outside(v, -AMOUNT, AMOUNT + 1) for layer"), ("v is not None and v < 0 for c in seconds", "v is not None and v < 1 for c in seconds"), ("v is not None and v < 0 for c in seconds", "v is not None and v < -1 for c in seconds"), ("figure['columns'][1] for figure in figures if", "figure['columns'][0] for figure in figures if"),
    ("{figure['columns'][1] for figure in figures if", "{figure['columns'][1] for i, figure in enumerate(figures, 1) if any(i == f for _, conditions in patterns for f, _, _ in conditions) and"), ("if figure['kind'] == 'part'}", "if figure['kind'] in ('part', 'years') and len(figure['columns']) > 1}")]
STEPS = [
    ("elif cells[key][1] != DIFFER and cells[key][0] != v:", "elif cells[key][0] != v:"), ("(None, DIFFER)", "(None, BLANK)"), ("(None, NO_LAYER) if cells is None", "(None, NO_LINE) if cells is None"), ("(v, BLANK if v is None else 0)", "(v, NO_LINE if v is None else 0)"), ("cells.get(key, (None, NO_LINE))", "cells.get(key, (None, BLANK))"), ("elif cells[key][1] != DIFFER and cells[key][0] != v:", "elif cells[key][1] == 0 and cells[key][0] != v:"),
    ("gaps == 'strict' or not used", "gaps == 'strict'"), ("gaps == 'strict' or not used", "not used"), ("(None, NO_ANSWER)\n\n\ndef total", "(None, BLANK)\n\n\ndef total"), ("next((reason for entry in entries for", "next((reason for entry in entries[::-1] for"), ("for entry in entries for _, reason in entry if reason", "for entry in entries for _, reason in entry[::-1] if reason"),
    ("Fraction(sum(x for x, in used), len(used))", "Fraction(sum(x for x, in used), len(cells))"), ("Fraction(sum(x for x, in used), len(used))", "sum(x for x, in used) // len(used)"), ("Fraction(sum(x for x, in used), len(used))", "sum(x for x, in used) / len(used)"), ("if y > 0]", "if y > 1]"), ("(sum(parts) / len(parts), 0)", "(sum(parts) / len(used), 0)"), ("(sum(parts) / len(parts), 0)", "(sum(map(float, parts)) / len(parts), 0)"), ("if parts else (None, NO_ANSWER)", "if parts else (0, 0)"),
    ("if k < 5:", "if k < 4:"), ("if k < 5:", "if k < 6:"), ("if k < 5:", "if len(cells) < 5:"), ("(later > one) - (later < one)", "(later >= one) - (later < one)"), ("(later > one) - (later < one)", "(later < one) - (later > one)"), ("- sum(t * (t - 1) * (2 * t + 5) for t in often.values())", ""), ("(2 * t + 5)", "(2 * t + 4)"), ("s == 0 or 18", "18"), ("(abs(s) - 1)**2", "abs(s)**2"), ("10**8 <= crit", "10**8 < crit"),
    ("(45, 95, 9, 10, 13)", "(95, 9, 10, 13)"), ("(45, 95, 9, 10, 13)", "(45, 9, 10, 13)"), ("(45, 95, 9, 10, 13)", "(45, 95, 10, 13)"), ("(45, 95, 9, 10, 13)", "(45, 95, 9, 13)"), ("(45, 95, 9, 10, 13)", "(45, 95, 9, 10)"), ("65 <= sign <= 90", "66 <= sign <= 90"), ("65 <= sign <= 90", "65 <= sign <= 83"), ("if word)", "if True)"), ("('', 'no data')", "('',)"), ("('', 'no data')", "('no data',)"), ("unrated == 'blank' and table", "table"),
    ("unrated == 'blank' and table == 'groundwater' and", "False and"), ("        return None, BLANK\n    return (CODES", "        return None, NO_ANSWER\n    return (CODES"), ("CODES[table].get(plain) == 4", "plain == 'not assessed'"), ("'semi critical': 1", "'semi critical': 2"), ("'not accessed': 4", "'not accessed': 5"), ("'over exploited': 3", "'over exploited': 4"), ("'alluvial': 1", "'alluvial': 0"), ("else (None, NO_ANSWER)\n\n\n# ------------------------------------------------ figures", "else (None, BLANK)\n\n\n# ------------------------------------------------ figures"),
    ("cell_in(lists, w + 1)", "cell_in(lists, w)"), ("            return reason\n        different", "            return []\n        different"), ("village is not None and village >= 1", "village is not None"), ("village is not None and village >= 1", "village is None or village >= 1"), ("village is not None and village >= 1", "village is not None and village > 1"), ("dict.fromkeys(village", "sorted(village"), ("return ratios(*rows, gaps)", "return ratios(*rows[::-1], gaps)"),
    ("[cell for row in rows for cell in row]", "rows[0]"), ("total(year, 'strict')", "total(year, gaps)"), ("v >= figure['limit']", "v > figure['limit']"), ("return total(tests, gaps)", "return total(tests, 'skip')"), ("return total(tests, gaps)", "return mean(tests, gaps)"), ("in (0, DIFFER, BLANK)", "in (0, BLANK)"), ("in (0, DIFFER, BLANK)", "in (0, DIFFER)"), ("if reason == NO_LINE else (None, reason)", "if reason in (NO_LINE, NO_LAYER) else (None, reason)"), ("(0, 0) if reason == NO_LINE else (None, reason)", "(None, reason)"),
    ("'=': v == limit", "'=': v >= limit"), ("'≠': v != limit", "'≠': v == limit"), ("'>': v > limit", "'>': v >= limit"), ("'<': v < limit", "'<': v <= limit"), ("'≥': v >= limit", "'≥': v > limit"), ("'≤': v <= limit", "'≤': v < limit"), ("        state = None, figure\n", "        return None, figure\n"), ("        state = None, figure\n", "        state = 0, 0\n"), ("elif any(not reason and", "elif all(not reason and"), ("for _, reason in figure if reason), 0)", "for _, reason in figure[::-1] if reason), 0)"),
    ("(None, reason) if reason else (0, 0)\n    return", "(0, 0)\n    return"), ("unknown == 'fails' else state", "unknown == 'open' else state"), ("if state[0] is None and unknown == 'fails' else state", "if False else state"), ("    if any(state == 0 for state, _ in states):\n        return 0, 0\n", ""), ("for state, reason in states if state is None)", "for state, reason in states[::-1] if state is None)"), ("sum(state == 1 for state, _ in states)", "(sum(state == 1 for state, _ in states) if state != 0 else 0)"),
    ("Fraction(*limit)", "limit[0] / limit[1]"), ("Fraction(*limit)", "limit[0] // limit[1]"), ("holds[p] += state == 1", "holds[p] += counted and state == 1"), ("open_ones[p] += state is None", "open_ones[p] += counted and state is None"), ("counted and state == 1\n            unknown", "state == 1\n            unknown"), ("unknown += counted and state is None", "unknown += state is None"), ("int(held > 0)", "int(held + unknown > 0)"), ("int(held > 0)", "int(held == q['W'])"), ("int(held > 0)", "held")]

# What none can find, and why.
NOT_FOUND = {
    "elif cells[key][0] != v:": "after two lines that differ the value is `M`, so a third line gives the same reason",
    "(None, BLANK)\n\n\ndef total": "a row without a cell is refused before",
}


def exchanged(text):
    """The refusals of two names, in the other order."""
    start, end = text.index("    refuse_if(q['unknown']"), text.index("\n\n# ------------------------------------------------ cells")
    parts = text[start:end].rstrip('\n').split('\n\n')
    for i, name in ((0, 'Size before Argument'), (1, 'Range before Size')):
        other = parts[:]
        other[i:i + 2] = other[i:i + 2][::-1]
        yield name, text[:start] + '\n\n'.join(other) + text[end:]


def late(*_):
    raise TimeoutError


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    text = open(made_up.__file__.replace('made_up.py', 'pattern_engine.py')).read()
    signal.signal(signal.SIGALRM, late)
    faults = []
    for those in (REFUSALS, STEPS):
        for old, new in those:
            assert old in text, old
            faults.append((f'{old[:80]!r} as {new[:80]!r}', new, text.replace(old, new, 1)))
    faults += [(name, name, changed) for name, changed in exchanged(text)]
    made, bad = {}, 0
    for name, new, changed in faults:
        space = {'__name__': 'planted'}
        exec(compile(changed, name, 'exec'), space)
        best = 0, None
        for kind in made_up.KINDS:
            if kind not in made:
                made[kind] = [(question, answer) for question, _, answer in made_up.made(seed, 2000, kind)]
            enough, found = 1 if kind == 'large' else 20, 0
            for question, answer in made[kind]:
                signal.setitimer(signal.ITIMER_REAL, 90 if kind == 'large' else 2)
                try:
                    got = space['answer'](question)
                except Exception as why:
                    got = repr(why)
                signal.setitimer(signal.ITIMER_REAL, 0)
                found += got != answer
                if found == enough:
                    break
            best = max(best, (found, kind), key=lambda each: each[0])
            if found == enough:
                break
        else:
            why = next((why for part, why in NOT_FOUND.items() if part in new), None)
            bad += why is None
            print(f'found by {best[0]} of {best[1]}: {name}. ' + (f'Expected: {why}' if why else 'NOT EXPECTED'), flush=True)
    print(f'{len(faults)} faults, {bad} not found and not expected')
    return bad > 0


if __name__ == '__main__':
    sys.exit(main())
