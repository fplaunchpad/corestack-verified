"""The patterns of a tehsil from its layers: rule_3.md of experiments/coverage/chains, section 5.

answer(question) takes a question in the form of README.md. All numbers are exact.
"""
from fractions import Fraction

NO_LAYER, NO_LINE, DIFFER, BLANK, NO_ANSWER = 1, 2, 3, 4, 5
AMOUNT = 10**14
WEEKS = 10**16                               # the largest `limit` of `years`
LARGEST = 10**300
SIGNS = ('=', '≠', '>', '<', '≥', '≤')
CODES = {
    'aquifer': {'hard rock': 0, 'alluvium': 1, 'alluvial': 1},
    'groundwater': {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4},
}
COLUMNS = {'mean': (1, 1), 'trend': (1, 1), 'part': (2, 2), 'total': (1, 20), 'years': (1, 20), 'there': (1, 1), 'name': (1, 1), 'village': (1, 1)}


class Refused(Exception):
    pass


def refuse_if(wrong, name):
    if wrong:
        raise Refused(name)


def outside(v, low, high):
    return v is None or not low <= v <= high


# ------------------------------------------------ what is refused

def is_wrong_figure(figure, q):
    """Whether an argument of this figure is not one that the rule names."""
    kind, columns = figure['kind'], figure['columns']
    if kind not in COLUMNS or figure['gaps'] not in ('strict', 'skip'):
        return True
    fewest, most = COLUMNS[kind]
    there = q['names'] if kind == 'name' else q['values'] if kind == 'village' else q['columns']
    if outside(len(columns), fewest, most) or any(outside(c, 1, len(there)) for c in columns):
        return True
    if kind != 'part' and len(set(columns)) < len(columns):
        return True
    if kind in ('part', 'years') and len({there[c - 1]['years'] for c in columns}) > 1:
        return True
    if kind == 'there' and there[columns[0] - 1]['years'] > 1:
        return True
    if kind == 'years' and outside(figure['limit'], -WEEKS, WEEKS):
        return True
    return kind == 'name' and figure['table'] not in CODES


def is_wrong_pattern(counted, conditions, figures):
    return counted not in (0, 1) or any(outside(figure, 1, figures) or sign not in SIGNS or outside(top, -LARGEST, LARGEST) or outside(under, 1, LARGEST) for figure, sign, (top, under) in conditions)


def is_wrong_cell(v, reason, low=-AMOUNT):
    return outside(reason, 0, 5) or (v is None) != (reason != 0) or v is not None and outside(v, low, AMOUNT)


def refuse(q):
    refuse_if(outside(q['W'], 0, 100_000), 'Argument')      # also when the rest cannot be read
    figures, patterns = q['figures'], q['patterns']
    refuse_if(q['unknown'] not in ('open', 'fails') or q['unrated'] not in ('stressed', 'blank') or outside(q['crit'], 0, 10**9), 'Argument')
    refuse_if(any(is_wrong_figure(figure, q) for figure in figures), 'Argument')
    refuse_if(any(is_wrong_pattern(counted, conditions, len(figures)) for counted, conditions in patterns), 'Argument')

    refuse_if(len(figures) > 1_000 or len(patterns) > 100 or any(outside(len(conditions), 1, 20) for _, conditions in patterns), 'Size')
    refuse_if(any(outside(column['years'], 1, 1_000) for column in q['columns']), 'Size')
    refuse_if(any(villages is not None and len(villages) > 10_000 for _, villages in q['lists'] or []), 'Size')
    refuse_if(any(text is not None and len(text) > 1_000 for names in q['names'] for text, _ in names), 'Size')

    refuse_if(any(is_wrong_cell(*cell) for column in q['columns'] for row in column['rows'] for cell in row), 'Range')
    refuse_if(any(outside(reason, 0, 5) or (text is None) != (reason != 0) or any(outside(sign, 0, 1_114_111) for sign in signs_of(text)) for names in q['names'] for text, reason in names), 'Range')
    refuse_if(any(key is None or key < 1 for layer in [q['lists'], *q['values']] for key, _ in layer or []), 'Range')
    refuse_if(any(v is not None and outside(v, -AMOUNT, AMOUNT) for layer in q['values'] for _, v in layer or []), 'Range')
    seconds = {figure['columns'][1] for figure in figures if figure['kind'] == 'part'}
    refuse_if(any(v is not None and v < 0 for c in seconds for row in q['columns'][c - 1]['rows'] for v, _ in row), 'Range')


# ------------------------------------------------ cells

def by_key(layer):
    """For each key of a layer its cell. A layer that is absent is None."""
    if layer is None:
        return None
    cells = {}
    for key, v in layer:
        if key not in cells:
            cells[key] = (v, BLANK if v is None else 0)
        elif cells[key][1] != DIFFER and cells[key][0] != v:
            cells[key] = (None, DIFFER)
    return cells


def cell_in(cells, key):
    return (None, NO_LAYER) if cells is None else cells.get(key, (None, NO_LINE))


def signs_of(text):
    """The numbers of the signs. A text is a string, or a list of these numbers."""
    return [] if text is None else [ord(sign) for sign in text] if isinstance(text, str) else text


# ------------------------------------------------ rows, as in T1 section 15

def used_of(entries, gaps):
    """The entries that count, each a tuple of numbers, or None and the reason. An entry is a tuple of cells."""
    first = next((reason for entry in entries for _, reason in entry if reason), 0)
    used = [tuple(v for v, _ in entry) for entry in entries if not any(reason for _, reason in entry)]
    if first and (gaps == 'strict' or not used):
        return None, first
    return (used, 0) if used else (None, NO_ANSWER)


def total(cells, gaps):
    used, reason = used_of([(cell,) for cell in cells], gaps)
    return (None, reason) if reason else (sum(x for x, in used), 0)


def mean(cells, gaps):
    used, reason = used_of([(cell,) for cell in cells], gaps)
    return (None, reason) if reason else (Fraction(sum(x for x, in used), len(used)), 0)


def ratios(first, second, gaps):
    used, reason = used_of(list(zip(first, second)), gaps)
    if reason:
        return None, reason
    parts = [Fraction(x, y) for x, y in used if y > 0]
    return (sum(parts) / len(parts), 0) if parts else (None, NO_ANSWER)


def trend(cells, gaps, crit):
    used, reason = used_of([(cell,) for cell in cells], gaps)
    if reason:
        return None, reason
    values = [x for x, in used]
    k = len(values)
    if k < 5:
        return None, NO_ANSWER
    s = sum((later > one) - (later < one) for i, one in enumerate(values) for later in values[i + 1:])
    often = {}
    for v in values:
        often[v] = often.get(v, 0) + 1
    spread = k * (k - 1) * (2 * k + 5) - sum(t * (t - 1) * (2 * t + 5) for t in often.values())
    if s == 0 or 18 * (abs(s) - 1)**2 * 10**8 <= crit * spread:
        return 0, 0
    return (1 if s > 0 else -1), 0


def code_of(text, table, unrated):
    """T1 section 16. With `blank` an area that is not assessed is a blank cell."""
    plain = ''.join(' ' if sign in (45, 95, 9, 10, 13) else chr(sign + 32) if 65 <= sign <= 90 else chr(sign) for sign in signs_of(text))
    plain = ' '.join(word for word in plain.split(' ') if word)
    if plain in ('', 'no data'):
        return None, BLANK
    if unrated == 'blank' and table == 'groundwater' and CODES[table].get(plain) == 4:
        return None, BLANK
    return (CODES[table][plain], 0) if plain in CODES[table] else (None, NO_ANSWER)


# ------------------------------------------------ figures

def figure_of(figure, w, q, lists, values):
    """The figure of watershed w, counted from 0: a cell, or for `village` a list of cells or a reason."""
    kind, gaps = figure['kind'], figure['gaps']
    if kind == 'name':
        text, reason = q['names'][figure['columns'][0] - 1][w]
        return (None, reason) if reason else code_of(text, figure['table'], q['unrated'])
    if kind == 'village':
        villages, reason = cell_in(lists, w + 1)
        if reason:
            return reason
        different = dict.fromkeys(village for village in villages if village is not None and village >= 1)
        return [cell_in(values[figure['columns'][0] - 1], village) for village in different]
    rows = [q['columns'][c - 1]['rows'][w] for c in figure['columns']]
    if kind == 'mean':
        return mean(rows[0], gaps)
    if kind == 'trend':
        return trend(rows[0], gaps, q['crit'])
    if kind == 'part':
        return ratios(*rows, gaps)
    if kind == 'total':
        return total([cell for row in rows for cell in row], gaps)
    if kind == 'years':
        tests = []
        for year in zip(*rows):
            v, reason = total(year, 'strict')
            tests.append((None, reason) if reason else (int(v >= figure['limit']), 0))
        return total(tests, gaps)
    reason = rows[0][0][1]                                  # `there`
    return (1, 0) if reason in (0, DIFFER, BLANK) else (0, 0) if reason == NO_LINE else (None, reason)


# ------------------------------------------------ the table, as in T1 section 12

def is_true(v, sign, limit):
    return {'=': v == limit, '≠': v != limit, '>': v > limit, '<': v < limit, '≥': v >= limit, '≤': v <= limit}[sign]


def state_of(figure, sign, limit, unknown):
    """1 holds, 0 fails, or None, with a reason."""
    if isinstance(figure, tuple):
        v, reason = figure
        state = (None, reason) if reason else (int(is_true(v, sign, limit)), 0)
    elif isinstance(figure, int):
        state = None, figure
    elif any(not reason and is_true(v, sign, limit) for v, reason in figure):
        state = 1, 0
    else:
        reason = next((reason for _, reason in figure if reason), 0)
        state = (None, reason) if reason else (0, 0)
    return (0, 0) if state[0] is None and unknown == 'fails' else state


def pattern_of(states):
    if any(state == 0 for state, _ in states):
        return 0, 0
    return next(((None, reason) for state, reason in states if state is None), (1, 0))


def patterns_of_a_tehsil(q):
    refuse(q)
    assert all(len(column['rows']) == q['W'] and all(len(row) == column['years'] for row in column['rows']) for column in q['columns']) and all(len(names) == q['W'] for names in q['names']), 'no question'
    lists, values = by_key(q['lists']), [by_key(layer) for layer in q['values']]
    table = [(counted, [(figure - 1, sign, Fraction(*limit)) for figure, sign, limit in conditions]) for counted, conditions in q['patterns']]
    watersheds, holds, open_ones = [], [0] * len(table), [0] * len(table)
    for w in range(q['W']):
        figures = [figure_of(figure, w, q, lists, values) for figure in q['figures']]
        found, holding, intensity, unknown = [], [], 0, 0
        for p, (counted, conditions) in enumerate(table):
            states = [state_of(figures[figure], sign, limit, q['unknown']) for figure, sign, limit in conditions]
            state, reason = pattern_of(states)
            found.append([state, reason])
            holding.append(sum(state == 1 for state, _ in states))
            holds[p] += state == 1
            open_ones[p] += state is None
            intensity += counted and state == 1
            unknown += counted and state is None
        watersheds.append([found, holding, intensity, unknown])
    return {'watersheds': watersheds, 'patterns': [[held, unknown, int(held > 0)] for held, unknown in zip(holds, open_ones)]}


def answer(question):
    if question['question'] != 'patterns':
        raise ValueError('no such question')
    try:
        return {'answer': patterns_of_a_tehsil(question)}
    except Refused as why:
        return {'refused': str(why)}
