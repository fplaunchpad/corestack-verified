"""Figures of reports from their tables, seven chains of steps, from the words of experiments/coverage/chains/rule_1.md.

answer(question) takes a dict and gives {'answer': ...} or {'refused': 'Argument', 'Size' or 'Range'}. README.md has the forms.
A cell is a pair (value, reason). The value is None exactly when the reason is not 0. Numbers are int or Fraction.
"""
from fractions import Fraction
from math import floor
from operator import eq, ge, gt, le, lt, ne

NO_LAYER, NO_LINE, DIFFER, BLANK, NO_ANSWER, WRONG_NAME = 1, 2, 3, 4, 5, 6
AREA = AMOUNT = 10**14
ALL = 1_000_000
FAR = 20_015_114_000
OPS = {'=': eq, '≠': ne, '>': gt, '<': lt, '≥': ge, '≤': le}


class Refused(Exception):
    pass


# ------------------------------------------------ section 1, and the steps of T1

def rounded(x):
    return floor(x + Fraction(1, 2))


def given(cell, scale=1):
    value, reason = cell
    return [None if reason else rounded(scale * value), reason]


def read_absent(cell, absent):
    return (0, 0) if absent == 'zero' and cell[1] == NO_LINE else tuple(cell)


def test(cell, holds):
    value, reason = cell
    return (None, reason) if reason else (int(holds(value)), 0)


def used_of(rows, gaps):
    """The entries with all cells known, and the reason for which the list gives no figure, or 0."""
    used = [[value for value, _ in row] for row in rows if all(reason == 0 for _, reason in row)]
    missing = [reason for row in rows for _, reason in row if reason]
    if not rows:
        return used, NO_ANSWER
    if missing and (gaps == 'strict' or not used):
        return used, missing[0]
    return used, 0


def sum_of(used):
    """The sum of x, or of x times y."""
    return sum(row[0] * row[1] if len(row) == 2 else row[0] for row in used)


def total(rows, gaps):
    """The figure and k, as with all steps below."""
    used, reason = used_of(rows, gaps)
    return ((None, reason) if reason else (sum_of(used), 0)), len(used)


def mean(rows, gaps):
    used, reason = used_of(rows, gaps)
    weight = sum(row[1] if len(row) == 2 else 1 for row in used)
    if not reason and weight == 0:
        reason = NO_ANSWER
    return ((None, reason) if reason else (Fraction(sum_of(used)) / weight, 0)), len(used)


def ratios(rows, gaps):
    used, reason = used_of(rows, gaps)
    parts = [Fraction(x, y) for x, y in used if y > 0]
    if not reason and not parts:
        reason = NO_ANSWER
    return ((None, reason) if reason else (sum(parts) / len(parts), 0)), len(used)


def trend(rows, gaps, crit):
    used, reason = used_of(rows, gaps)
    v = [x for x, in used]
    k = len(v)
    if not reason and k < 5:
        reason = NO_ANSWER
    if reason:
        return (None, reason), k
    s = sum((v[j] > v[i]) - (v[j] < v[i]) for i in range(k) for j in range(i + 1, k))
    spread = k * (k - 1) * (2 * k + 5) - sum((v.count(x) - 1) * (2 * v.count(x) + 5) for x in v)
    if s == 0 or 18 * (abs(s) - 1)**2 * 10**8 <= crit * spread:
        return (0, 0), k
    return (1 if s > 0 else -1, 0), k


# ------------------------------------------------ what is refused

def need(name, holds):
    if not holds:
        raise Refused(name)


def need_words(q, **words):
    for argument, allowed in words.items():
        need('Argument', q[argument] in allowed)


def need_number(v, low, high):
    need('Argument', low <= v <= high)


def need_cells(cells, low, high):
    for value, reason in cells:
        need('Range', reason in (0, 1, 2, 3, 4, 5) and (value is None) == (reason != 0))
        need('Range', value is None or low <= value <= high)


def need_text(text):
    need('Size', text is None or len(text) <= 1_000)


GAPS, ABSENT, UNKNOWN = ('strict', 'skip'), ('zero', 'missing'), ('open', 'fails')


# ------------------------------------------------ section 2

def weight_of(area, plains, slopes, over):
    """With `parts` the area of the plains and slopes, times 1,000,000."""
    if over == 'whole':
        return tuple(area)
    for _, reason in (area, plains, slopes):
        if reason:
            return None, reason
    return area[0] * (plains[0] + slopes[0]), 0


def land(q):
    need_words(q, gaps=GAPS, absent=ABSENT, single=('kharif', 'both'), over=('parts', 'whole'))
    watersheds = q['watersheds']
    need('Size', 1 <= len(watersheds) <= 100_000)
    for area, plains_share, slopes_share, shares in watersheds:
        need_cells([area], 0, AREA)
        need_cells([plains_share, slopes_share], 0, ALL)
        need_cells(shares, 0, ALL)
    gaps = q['gaps']
    columns, farmland = [[] for _ in range(8)], []
    for area, plains_share, slopes_share, shares in watersheds:
        weight = weight_of(area, plains_share, slopes_share, q['over'])
        slopes = [read_absent(cell, q['absent']) for cell in shares[:7]]
        plains = [read_absent(cell, q['absent']) for cell in shares[7:]]
        crops_there = plains[3:] if q['single'] == 'both' else [plains[3], plains[5], plains[6]]
        on_slopes, _ = total([[cell] for cell in slopes[3:]], 'strict')
        on_plains, _ = total([[cell] for cell in crops_there], 'strict')
        farmland.append([given(on_slopes), given(on_plains)])
        for column, x in zip(columns, [*slopes[:3], on_slopes, *plains[:3], on_plains]):
            column.append((x, weight))
    means = [mean(column, gaps) for column in columns]
    return {'means': [given(figure) for figure, _ in means], 'k': [k for _, k in means], 'farmland': farmland}


# ------------------------------------------------ section 3

def both_of(a, b, unknown):
    """1 when both are 1, and 0 when one is 0, also beside a missing one."""
    if (0, 0) in (a, b):
        return 0, 0
    for _, reason in (a, b):
        if reason:
            return (0, 0) if unknown == 'fails' else (None, reason)
    return 1, 0


def one_of(a, b, unknown):
    if (1, 0) in (a, b):
        return 1, 0
    for _, reason in (a, b):
        if reason:
            return (0, 0) if unknown == 'fails' else (None, reason)
    return 0, 0


def reaches(limit, how):
    return (lambda v: v > limit) if how == 'above' else (lambda v: v >= limit)


def drought(q):
    edges = ('at_least', 'above')
    need_words(q, gaps=GAPS, unknown=UNKNOWN, edge=edges, later=edges, among=('one', 'all'))
    need_number(q['weeks'], 0, 100)
    need_number(q['often'], 0, 100)
    need_number(q['spell'], 0, AREA)
    watersheds = q['watersheds']
    need('Size', 1 <= len(watersheds) <= 100_000)
    need('Size', 1 <= len(watersheds[0][1]) <= 100)
    for area, years in watersheds:
        need_cells([area], 0, AREA)
        for moderate, severe, spell in years:
            need_cells([moderate, severe], 0, 100)
            need_cells([spell], 0, AREA)
    gaps, unknown = q['gaps'], q['unknown']
    counts_when, later_when = reaches(q['weeks'], q['edge']), reaches(q['weeks'], q['later'])
    matched, by_year, lines = [], [[] for _ in watersheds[0][1]], []
    for area, years in watersheds:
        area = tuple(area)
        weeks = [total([[moderate], [severe]], 'strict')[0] for moderate, severe, _ in years]
        count, known = total([[test(cell, counts_when)] for cell in weeks], gaps)
        spells = [[tuple(spell)] for _, _, spell in years]
        mean_spell, known_spells = mean(spells, gaps)
        all_spells, _ = total(spells, gaps)
        frequent = test(count, lambda v: v >= q['often'])
        long = test(mean_spell, lambda v: v >= q['spell'])
        both, one = both_of(frequent, long, unknown), one_of(frequent, long, unknown)
        matched.append((both, area))
        for year, cell in zip(by_year, weeks):
            if q['among'] == 'one' and one[1]:
                year.append((one, area))
            elif q['among'] == 'all' or one[0] == 1:
                year.append((test(cell, later_when), area))
        lines.append([given(both), given(one), given(count), known, [None if mean_spell[1] else [all_spells[0], known_spells], mean_spell[1]]])
    shares = [mean(year, gaps) for year in by_year]
    return {'area': given(total(matched, gaps)[0]), 'share': given(mean(matched, gaps)[0], ALL), 'years': [given(figure, ALL) for figure, _ in shares],
            'k': [k for _, k in shares], 'watersheds': lines}


# ------------------------------------------------ section 4

def fish(q):
    need_words(q, gaps=GAPS, unknown=UNKNOWN, dry=('out', 'zero'))
    need_number(q['crit'], 0, 10**9)
    c, d = q['limit']
    need_number(d, 1, 1_000)
    need_number(c, 0, d)
    watersheds = q['watersheds']
    need('Size', 1 <= len(watersheds) <= 100_000)
    need('Size', 1 <= len(watersheds[0][1]) <= 100)
    for area, years in watersheds:
        need_cells([area], 0, AREA)
        for year in years:
            need_cells(year, 0, AREA)
    gaps, limit = q['gaps'], Fraction(c, d)

    def share_of(x, whole):
        if q['dry'] == 'zero' and x[1] == 0 and whole[1] == 0 and whole[0] == 0:
            return (0, 0), (1, 0)
        return tuple(x), tuple(whole)

    good, lines = [], []
    for area, years in watersheds:
        rabi, _ = ratios([share_of(year[0], year[2]) for year in years], gaps)
        zaid, _ = ratios([share_of(year[1], year[2]) for year in years], gaps)
        fall, _ = trend([[tuple(year[2])] for year in years], gaps, q['crit'])
        tests = [test(rabi, lambda v: v > limit), test(zaid, lambda v: v > limit), test(fall, lambda v: v != -1)]
        missing = [reason for _, reason in tests if reason]
        if missing and q['unknown'] == 'open':
            score = None, missing[0]
        else:
            score = sum(points for points, (value, _) in zip((34, 33, 33), tests) if value == 1), 0
        flag = test(score, lambda v: v == 100)
        good.append((flag, tuple(area)))
        lines.append([given(score), given(flag), given(rabi, ALL), given(zaid, ALL), given(fall)])
    (share, k), (area, _) = mean(good, gaps), total(good, gaps)
    return {'share': given(share, ALL), 'area': given(area), 'k': k, 'watersheds': lines}


# ------------------------------------------------ section 5

def cleaned(text):
    small = ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else ' ' if c in '-_\t\n\r' else c for c in text)
    return ' '.join(piece for piece in small.split(' ') if piece)


SCORES = {1: 100, 2: 66, 3: 33}


def class_by_number(cell, low, high, top):
    value, reason = cell
    if reason:
        return None, reason
    if value < low:
        return 3, 0
    return (1, 0) if value > high or top == 'in' and value == high else (2, 0)


def class_by_either(name, cell, low, high, top):
    name = '' if name is None else cleaned(name)
    if name in ('', 'no data'):
        return class_by_number(cell, low, high, top)
    if name in ('high', 'medium', 'low'):
        return ('high', 'medium', 'low').index(name) + 1, 0
    return None, WRONG_NAME


def score_of(cell):
    value, reason = cell
    return (None, reason) if reason else (SCORES[value], 0)


def works(q):
    need_words(q, gaps=GAPS, absent=ABSENT)
    for low, high, top in (q['irrigation'], q['works']):
        need_number(low, 0, 10**9)
        need_number(high, 0, 10**9)
        need('Argument', low <= high)
        need('Argument', top in ('in', 'out'))
    villages = q['villages']
    need('Size', 1 <= len(villages) <= 100_000)
    need('Size', 1 <= len(villages[0][3]) <= 1_000)
    for name, _, _, _ in villages:
        need_text(name)
    for _, index, organic, numbers in villages:
        need_cells([index, organic], 0, ALL)
        need_cells(numbers, 0, 1_000_000)
    lines = []
    for name, index, organic, numbers in villages:
        irrigation = class_by_either(name, index, *q['irrigation'])
        number, known = total([[read_absent(cell, q['absent'])] for cell in numbers], q['gaps'])
        its_works = class_by_number(number, *q['works'])
        points, why = score_of(its_works)
        score, _ = mean([[tuple(organic)], [(None if why else 10_000 * points, why)]], 'strict')
        lines.append([given(score), given(irrigation), given(score_of(irrigation)), given(its_works), given((points, why)), given(number), known])
    return {'villages': lines}


# ------------------------------------------------ section 6

GROUPS = [((1, 2, 3), 'far'), ((4, 5, 6), 'near'), ((7, 8), 'far'), ((9, 10, 11), 'near'), ((12, 13, 14, 15), 'far'),
          ((16, 17, 18, 19), 'near'), ((20, 21), 'near'), ((22,), 'near'), ((23,), 'near'), ((18,), 'near')]


def services(q):
    need_words(q, far=GAPS, near=GAPS)
    need_number(q['le'], 0, FAR)
    need_number(q['lh'], 0, FAR)
    villages = q['villages']
    need('Size', 1 <= len(villages) <= 100_000)
    for cells in villages:
        need('Size', len(cells) == 23)
    for cells in villages:
        need_cells(cells, 0, FAR)
    lines = []
    for cells in villages:
        distances, ks = [], []
        for classes, take in GROUPS:
            used, reason = used_of([[cells[i - 1]] for i in classes], q[take])
            distances.append((None, reason) if reason else ((max if take == 'far' else min)(v for v, in used), 0))
            ks.append(len(used))
        (e, why_e), (h, why_h) = distances[:2]
        if why_e or why_h:
            its_class = None, why_e or why_h
        elif e > q['le'] and h > q['lh']:
            its_class = 3, 0
        elif e < q['le'] and h < q['lh']:
            its_class = 1, 0
        else:
            its_class = 2, 0
        lines.append([[given(cell) for cell in distances], given(its_class), given(score_of(its_class)), ks])
    return {'villages': lines}


# ------------------------------------------------ section 7

def sort_key(text):
    """A pair by which a text is sorted. Without a name comes last."""
    text = '' if text is None else cleaned(text)
    return (1, '') if text in ('', 'na', 'n/a', 'no data') else (0, text)


def settlements(q):
    need_words(q, gaps=GAPS)
    records = q['records']
    need('Size', len(records) <= 1_000_000)
    for settlement, kind, _ in records:
        need_text(settlement)
        need_text(kind)
    need_cells([households for _, _, households in records], 0, 10_000_000)
    groups = {}
    for number, (settlement, kind, households) in enumerate(records, 1):
        groups.setdefault((sort_key(settlement), sort_key(kind)), []).append((number, tuple(households)))
    lines = []
    for key in sorted(groups):
        its = groups[key]
        households, known = total([[cell] for _, cell in its], q['gaps'])
        lines.append([its[0][0], len(its), given(households), known])
    return {'groups': lines}


# ------------------------------------------------ section 8

def by_key(layer):
    if layer is None:
        return None
    lines = {}
    for key, field in layer:
        lines.setdefault(key, []).append(field)
    return lines


def cell_of(lines, key, part=lambda field: field):
    if lines is None:
        return None, NO_LAYER
    if key not in lines:
        return None, NO_LINE
    fields = [part(field) for field in lines[key]]
    if any(other != fields[0] for other in fields):
        return None, DIFFER
    return (None, BLANK) if fields[0] is None else (fields[0], 0)


def villages(q):
    need_words(q, by=('villages', 'works'), op=tuple(OPS), gaps=GAPS, unknown=UNKNOWN, absent=ABSENT)
    need_number(q['limit'], -AMOUNT, AMOUNT)
    need_number(q['W'], 1, 100_000)
    of_works, asked = q['by'] == 'works', q['asked']
    if of_works:
        need('Size', 1 <= q['F'] <= 1_000)
    need('Size', len(set(asked)) == len(asked))
    for village in asked:
        need('Range', 1 <= village <= 10**9)
    for key, _ in (q['lists'] or []) + (q['data'] or []):
        need('Range', key >= 1)
    low, high = (0, 1_000_000) if of_works else (-AMOUNT, AMOUNT)
    for _, field in q['data'] or []:
        for value in field if of_works else [field]:
            need('Range', value is None or low <= value <= high)
    lists, data = by_key(q['lists']), by_key(q['data'])

    def holds(value):
        return OPS[q['op']](value, q['limit'])

    marks, places, without = [], {}, 0
    for watershed in range(1, q['W'] + 1):
        its, why = cell_of(lists, watershed)
        its = [] if why else list(dict.fromkeys(v for v in its if v is not None and v >= 1))
        without += why != 0
        if of_works:
            numbers = [read_absent(cell_of(data, watershed, lambda field: field[f]), q['absent']) for f in range(q['F'])]
            mark = test(total([[cell] for cell in numbers], q['gaps'])[0], holds)
        elif why:
            mark = None, why
        else:
            tests = [test(cell_of(data, village), holds) for village in its]
            missing = [reason for _, reason in tests if reason]
            if (1, 0) in tests:
                mark = 1, 0
            elif missing and q['unknown'] == 'open':
                mark = None, missing[0]
            else:
                mark = 0, 0
        marks.append(mark)
        for village in its:
            places.setdefault(village, []).append(mark)
    figures = []
    for village in asked:
        its = places.get(village, [])
        used, reason = used_of([[mark] for mark in its], q['gaps'])
        figures.append([[None if reason else max(m for m, in used), reason], len(used), len(its)])
    values = [figure[0] for figure, _, _ in figures]
    return {'villages': figures, 'numbers': [values.count(1), values.count(0), values.count(None)], 'marks': [list(mark) for mark in marks], 'without': without}


SECTIONS = {'land': land, 'drought': drought, 'fish': fish, 'works': works, 'services': services, 'settlements': settlements, 'villages': villages}


def answer(q):
    try:
        return {'answer': SECTIONS[q['question']](q)}
    except Refused as refused:
        return {'refused': str(refused)}
