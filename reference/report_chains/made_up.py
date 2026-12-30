"""Made-up questions for the seven chains, each with an answer from a second way that takes nothing from report_chains.py.

made_up.py [SEED [COUNT [KIND]]] [--write]. Without KIND, COUNT questions of each of the seven kinds. It ends with an error when
the two ways differ or a case of the lists comes too seldom. With --write it prints one line of JSON for each question and its answer.
"""
import json
import random
import re
import sys
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cmp_to_key
from itertools import combinations, product

A14 = 10**14
FAR = 20_015_114_000
REASONS = (1, 2, 3, 4, 5)
REASON = {1: 'no layer', 2: 'no line', 3: 'differ', 4: 'blank', 5: 'no answer', 6: 'a wrong name'}


# ================================================ the second way

def half_up(a, b):
    """a / b as a whole number, a half goes up."""
    return (2 * a + b) // (2 * b)


def walk(entries, strict):
    """The entries without a gap, and why there is no figure. From the last to the first, so the first gap has the last word."""
    kept, why = [], 0 if entries else 5
    for entry in reversed(entries):
        for v, reason in reversed(entry):
            why = reason or why
        if all(v is not None for v, _ in entry):
            kept.append(tuple(v for v, _ in entry))
    kept.reverse()
    return kept, 0 if kept and not strict else why


def weighted(entries, strict, scale):
    """Share out of `scale`, sum, how many."""
    kept, why = walk(entries, strict)
    over = under = 0
    for x, y in kept:
        over, under = over + x * y, under + y
    share = [None, why] if why else [half_up(scale * over, under), 0] if under else [None, 5]
    return share, [None, why] if why else [over, 0], len(kept), (scale * over, under)


def expected_land(q):
    strict, zero = q['gaps'] == 'strict', q['absent'] == 'zero'
    farmland, sizes, tables = [], [], [[] for _ in range(8)]
    for area, plains, slopes, shares in q['watersheds']:
        size = [area[0] * plains[0] + area[0] * slopes[0], 0] if None not in (area[0], plains[0], slopes[0]) else [None, area[1] or plains[1] or slopes[1]]
        size = size if q['over'] == 'parts' else area
        sizes.append(size)
        its = [[0, 0] if zero and reason == 2 else [v, reason] for v, reason in shares]
        two = []
        for side, wanted in ((0, '1111'), (7, '1111' if q['single'] == 'both' else '1011')):
            crops = [cell for cell, bit in zip(its[side + 3:side + 7], wanted) if bit == '1']
            gaps = [reason for _, reason in crops if reason]
            two.append([None, gaps[0]] if gaps else [sum(v for v, _ in crops), 0])
            for i in range(3):
                tables[side // 7 * 4 + i].append((its[side + i], size))
            tables[side // 7 * 4 + 3].append((two[-1], size))
        farmland.append(two)
    found = [weighted(table, strict, 1) for table in tables]
    return {'means': [f[0] for f in found], 'k': [f[2] for f in found], 'farmland': farmland}, {'found': found, 'sizes': sizes}


def settled(a, b, join, fails):
    """What the two tests say together: known when every way to fill the gaps gives the same."""
    ways = {join(x, y) for x in ([0, 1] if a[1] else [a[0]]) for y in ([0, 1] if b[1] else [b[0]])}
    if len(ways) == 1:
        return [ways.pop(), 0]
    return [0, 0] if fails else [None, a[1] or b[1]]


def expected_drought(q):
    strict, fails, limit = q['gaps'] == 'strict', q['unknown'] == 'fails', q['weeks']
    from_count, from_later = limit + (q['edge'] == 'above'), limit + (q['later'] == 'above')
    lines, states, matched = [], [], []
    for area, years in q['watersheds']:
        weeks = [[None, m[1] or s[1]] if m[1] or s[1] else [m[0] + s[0], 0] for m, s, _ in years]
        kept, why = walk([[w] for w in weeks], strict)
        count = [None, why] if why else [sum(w >= from_count for w, in kept), 0]
        spells, none = walk([[y[2]] for y in years], strict)
        added = sum(v for v, in spells)
        frequent = [None, why] if why else [int(count[0] >= q['often']), 0]
        long = [None, none] if none else [int(added >= q['spell'] * len(spells)), 0]
        both, one = settled(frequent, long, min, fails), settled(frequent, long, max, fails)
        lines.append([both, one, count, len(kept), [None, none] if none else [[added, len(spells)], 0]])
        matched.append((both, area))
        states.append({'weeks': weeks, 'frequent': frequent, 'long': long, 'both': both, 'one': one, 'count': count, 'added': added, 'spells': len(spells)})
    years, sizes = [], []
    for j in range(len(q['watersheds'][0][1])):
        rows = []
        for (area, _), state in zip(q['watersheds'], states):
            week, one = state['weeks'][j], state['one']
            is_dry = [None, week[1]] if week[1] else [int(week[0] >= from_later), 0]
            if q['among'] == 'all':
                rows.append((is_dry, area))
            elif one != [0, 0]:
                rows.append((is_dry if one[0] else one, area))
        years.append(weighted(rows, strict, 10**6))
        sizes.append(len(rows))
    share, area, _, parts = weighted(matched, strict, 10**6)
    return {'area': area, 'share': share, 'years': [y[0] for y in years], 'k': [y[2] for y in years], 'watersheds': lines}, {'states': states, 'years': years, 'sizes': sizes, 'parts': parts}


def mean_ratio(pairs):
    """The mean of x / y as two whole numbers, over one common multiple."""
    over, under = 0, 1
    for x, y in pairs:
        over, under = over * y + x * under, under * y
    return over, under * len(pairs)


def direction(v, crit):
    """The test for a trend with a sorted list: how many of the earlier ones are smaller and larger. Also what is compared."""
    s, before = 0, []
    for x in v:
        s += bisect_left(before, x) - (len(before) - bisect_right(before, x))
        before.insert(bisect_right(before, x), x)
    k = len(v)
    room = k * (k - 1) * (2 * k + 5) - sum(t * (t - 1) * (2 * t + 5) for t in Counter(v).values())
    left, right = 1_800_000_000 * (abs(s) - 1)**2, crit * room
    return 0 if s == 0 or left <= right else s // abs(s), left - right if s else None


def expected_fish(q):
    strict, (c, d) = q['gaps'] == 'strict', q['limit']
    rows, lines, states = [], [], []
    for area, years in q['watersheds']:
        three, inside = [], []
        for season in (0, 1):
            kept, why = walk([(y[season], y[2]) for y in years], strict)
            wet = [(x, y) for x, y in kept if y]
            dry = [(0, 1)] * (len(kept) - len(wet)) if q['dry'] == 'zero' else []
            over, under = mean_ratio(wet + dry) if wet + dry else (None, None)
            why = why or (5 if over is None else 0)
            three.append([None, why] if why else [half_up(10**6 * over, under), 0])
            inside.append((None, why) if why else (over * d > c * under, 0))
            states.append(None if why else (over, under))
        kept, why = walk([(y[2],) for y in years], strict)
        slope, room = direction([v for v, in kept], q['crit']) if kept else (None, None)
        why = why or (5 if len(kept) < 5 else 0)
        three.append([None, why] if why else [slope, 0])
        inside.append((None, why) if why else (slope >= 0, 0))
        first = next((reason for _, reason in inside if reason), 0)
        if first and q['unknown'] == 'open':
            score = flag = [None, first]
        else:
            passed = tuple(bool(v) for v, _ in inside)
            score = [{0: 0, 1: 33 + passed[0], 2: 66 + passed[0], 3: 100}[sum(passed)], 0]
            flag = [int(all(passed)), 0]
        rows.append((flag, area))
        lines.append([score, flag, *three])
        states[-2:] = [{'inside': inside, 'shares': states[-2:], 'room': None if why else room, 'known': len(kept)}]
    share, area, k, parts = weighted(rows, strict, 10**6)
    return {'share': share, 'area': area, 'k': k, 'watersheds': lines}, {'states': states, 'parts': parts}


def tidy(text):
    """The text with small letters, and one space for each run of spaces, hyphens and the like."""
    if text is None:
        return ''
    text = re.sub('[A-Z]', lambda m: 'abcdefghijklmnopqrstuvwxyz'[ord(m.group()) - 65], text)
    return re.sub('^ | $', '', re.sub('[ \\-_\t\n\r]+', ' ', text))


def step_of(cell, low, high, top):
    if cell[1]:
        return [None, cell[1]], [None, cell[1]]
    v = cell[0]
    passed = (v >= low) + (v > high - (top == 'in') and v >= low)
    return [3 - passed, 0], [(33, 66, 100)[passed], 0]


def expected_works(q):
    lines, states = [], []
    for name, index, organic, numbers in q['villages']:
        word = tidy(name)
        if word in ('', 'no data'):
            irrigation = step_of(index, *q['irrigation'])
        else:
            irrigation = {'high': ([1, 0], [100, 0]), 'medium': ([2, 0], [66, 0]), 'low': ([3, 0], [33, 0])}.get(word, ([None, 6], [None, 6]))
        kept, why = walk([([0, 0] if reason == 2 and q['absent'] == 'zero' else [v, reason],) for v, reason in numbers], q['gaps'] == 'strict')
        number = [None, why] if why else [sum(v for v, in kept), 0]
        its = step_of(number, *q['works'])
        first = organic[1] or why
        doubled = None if first else organic[0] + 10_000 * its[1][0]
        lines.append([[None, first] if first else [doubled - doubled // 2, 0], *irrigation, *its, number, len(kept)])
        states.append({'word': word, 'half': not first and doubled % 2 == 1})
    return {'villages': lines}, {'states': states}


FIRSTS, KINDS_OF = (1, 4, 7, 9, 12, 16, 20, 22, 23, 18), 'fnfnfnnnnn'
LASTS = (3, 6, 8, 11, 15, 19, 21, 22, 23, 18)


def expected_services(q):
    lines = []
    for cells in q['villages']:
        ten, ks = [], []
        for first, last, take in zip(FIRSTS, LASTS, KINDS_OF):
            its = cells[first - 1:last]
            known = sorted(v for v, reason in its if not reason)
            gap = next((reason for _, reason in its if reason), 0)
            if gap and (not known or q['far' if take == 'f' else 'near'] == 'strict'):
                ten.append([None, gap])
            else:
                ten.append([known[-1 if take == 'f' else 0], 0])
            ks.append(len(known))
        (e, a), (h, b) = ten[:2]
        if a or b:
            pair = [[None, a or b]] * 2
        else:
            beyond = {(e > q['le']) - (e < q['le']), (h > q['lh']) - (h < q['lh'])}
            pair = [[3, 0], [33, 0]] if beyond == {1} else [[1, 0], [100, 0]] if beyond == {-1} else [[2, 0], [66, 0]]
        lines.append([ten, *pair, ks])
    return {'villages': lines}, {}


def before(a, b):
    """-1, 0 or 1 for two pairs of texts, sign by sign. None is behind all."""
    for x, y in zip(a, b):
        if x == y:
            continue
        if x is None or y is None:
            return 1 if x is None else -1
        i = next((i for i in range(min(len(x), len(y))) if x[i] != y[i]), None)
        return (-1 if len(x) < len(y) else 1) if i is None else -1 if ord(x[i]) < ord(y[i]) else 1
    return 0


def named(text):
    word = tidy(text)
    return None if re.fullmatch('|na|n/a|no data', word) else word


def expected_settlements(q):
    pairs = [(named(a), named(b)) for a, b, _ in q['records']]
    rank = {pair: n for n, pair in enumerate(sorted(set(pairs), key=cmp_to_key(before)))}
    lines, order = [], sorted(range(len(pairs)), key=lambda i: (rank[pairs[i]], i))
    start = 0
    while start < len(order):
        end = start
        while end < len(order) and pairs[order[end]] == pairs[order[start]]:
            end += 1
        its = [q['records'][i][2] for i in order[start:end]]
        kept, why = walk([(cell,) for cell in its], q['gaps'] == 'strict')
        lines.append([order[start] + 1, end - start, [None, why] if why else [sum(v for v, in kept), 0], len(kept)])
        start = end
    return {'groups': lines}, {'pairs': pairs}


def look_up(layer, key, place=None):
    """The cell of a layer. `place` is that in a list of numbers."""
    if layer is None:
        return [None, 1]
    fields = [field if place is None else field[place] for its, field in layer if its == key]
    if not fields:
        return [None, 2]
    if fields.count(fields[0]) < len(fields):
        return [None, 3]
    return [fields[0], 4 if fields[0] is None else 0]


SIGNS = {'=': (0,), '≠': (-1, 1), '>': (1,), '<': (-1,), '≥': (0, 1), '≤': (-1, 0)}


def expected_villages(q):
    strict, zero = q['gaps'] == 'strict', q['absent'] == 'zero'

    def passes(cell):
        return [None, cell[1]] if cell[1] else [int((cell[0] > q['limit']) - (cell[0] < q['limit']) in SIGNS[q['op']]), 0]

    lists = [look_up(q['lists'], w) for w in range(1, q['W'] + 1)]
    marks, inside = [], []
    for w, (its, why) in enumerate(lists, 1):
        if q['by'] == 'works':
            numbers = [look_up(q['data'], w, f) for f in range(q['F'])]
            kept, gap = walk([([0, 0] if zero and cell[1] == 2 else cell,) for cell in numbers], strict)
            marks.append(passes([None, gap] if gap else [sum(v for v, in kept), 0]))
            inside.append(numbers)
            continue
        inside.append([])
        if why:
            marks.append([None, why])
            continue
        tests = [passes(look_up(q['data'], v)) for v in its if v is not None and v > 0]
        inside[-1] = tests
        gap = next((reason for _, reason in tests if reason), 0)
        marks.append([1, 0] if any(v for v, _ in tests) else [None, gap] if gap and q['unknown'] == 'open' else [0, 0])
    figures, places = [], []
    for village in q['asked']:
        its = [marks[w] for w, (villages, _) in enumerate(lists) if village in (villages or [])]
        kept, why = walk([(mark,) for mark in its], strict)
        figures.append([[None, why] if why else [int((1,) in kept), 0], len(kept), len(its)])
        places.append(its)
    counts = Counter(figure[0][0] for figure in figures)
    return {'villages': figures, 'numbers': [counts[1], counts[0], counts[None]], 'marks': marks, 'without': sum(why > 0 for _, why in lists)}, {'inside': inside, 'places': places, 'lists': lists}


# ================================================ the questions

def gone(r, but=()):
    return [None, r.choice([reason for reason in REASONS if reason not in but])]


def two_gone(r, but=()):
    return [[None, reason] for reason in r.sample([reason for reason in REASONS if reason not in but], 2)]


def known(v):
    return [v, 0]


def some_area(r):
    return r.choice([1, 2, 3, r.randint(1, 1_000), r.randint(10**8, 10**13), r.randint(10**8, 10**13), A14, 0])


# ------------------------------------------------ land

LAND_COLUMNS = [f'{name} on the {side}' for side in ('slopes', 'plains') for name in ('shrubs', 'barren land', 'trees', 'one crop in kharif', 'one crop outside kharif', 'two crops', 'three crops')] + ['the area', 'the share of plains', 'the share of slopes']
LAND_FIGURES = [f'{name} on the {side}' for side in ('slopes', 'plains') for name in ('shrubs', 'barren land', 'trees', 'farmland')]
LAND_GAPS = [(i,) for i in range(15)] + [(i, 14) for i in range(14)] + [*combinations(range(3, 7), 2), *combinations(range(10, 14), 2)] + \
    [(14, 15), (14, 16), (15, 16), (14, 15, 16)] * 4 + [(15,), (16,)] * 2 + [(0, 15), (10, 16)]


def make_land(r, turn):
    q = {'gaps': ('strict', 'skip')[turn % 2], 'absent': ('zero', 'missing')[turn // 2 % 2], 'single': ('kharif', 'both')[turn // 4 % 2], 'over': ('parts', 'whole')[turn // 8 % 2]}
    how = r.choice(['plain', *['gaps'] * 8, 'slopes', 'many', 'halves', 'column', 'no area', 'no parts', 'no parts', 'parts lost', 'crops'])
    count = 1 if r.random() < .1 else r.choice([2, 2, 3, 3, 4, 5, 12])

    def share():
        return r.choice([0, 1, 10**6, r.randint(0, 10**6), r.randint(0, 10**6), 50_000 * r.randint(0, 20)])

    watersheds = [[known(some_area(r)), known(share()), known(share()), [known(share()) for _ in range(14)]] for _ in range(count)]
    if how == 'gaps':
        for i, (*_, shares) in enumerate(watersheds):
            its = LAND_GAPS[(turn // 16 * 7 + turn + 5 * i) % len(LAND_GAPS)]
            cells = [[None, reason] for reason in r.sample([1, 3, 4, 5] if q['absent'] == 'zero' and its[0] < 14 and r.random() < .8 else REASONS, 3)]
            for place, cell in zip(its, cells):
                if place >= 14:
                    watersheds[i][place - 14] = cell
                else:
                    shares[place] = cell
    elif how == 'slopes':
        for w in watersheds:
            if r.random() < .5:
                w[3][:7] = [[None, 2] for _ in range(7)]
            if r.random() < .3:
                w[r.randrange(3)] = gone(r)
    elif how == 'many':
        for w in watersheds:
            w[3] = [gone(r) if r.random() < .25 else cell for cell in w[3]]
    elif how == 'halves':
        area = r.choice([1, 3, 10**9])
        parts = [known(r.choice([1, 40, 333_333])), known(r.choice([0, 7, 10**6]))]
        watersheds = [[known(area), *parts, [known(2 * r.randint(0, 200_000) + (i == 0)) for _ in range(14)]] for i in range(2)]
    elif how == 'column':
        place = r.choice([*range(17), *range(3, 7), *range(10, 17)])
        for w in watersheds:
            if place >= 14:
                w[place - 14] = gone(r)
            else:
                w[3][place] = gone(r)
    elif how == 'no area':
        for w in watersheds:
            w[0] = known(0) if r.random() < .8 else gone(r)
    elif how == 'no parts':
        some = r.random() < .4
        for i, w in enumerate(watersheds):
            if not some or i == 0:
                w[1:3] = known(0), known(0)
    elif how == 'parts lost':
        r.choice(watersheds)[1:3] = two_gone(r)
    elif how == 'crops':
        for w in watersheds:
            for i in (3, 4, 5, 6, 10, 11, 12, 13):
                w[3][i] = known(100 * r.randint(0, 2_000) + 49)
    return {**q, 'watersheds': watersheds}


def look_land(tags, q, found, seen):
    tags.add(f"{q['gaps']}, {q['absent']}, {q['single']}, {q['over']}")
    zero, single = q['absent'] == 'zero', q['single']
    for (figure, _, k, (over, under)), name in zip(seen['found'], LAND_FIGURES):
        if figure[1]:
            tags.add(f'the mean of {"farmland" if "farm" in name else "shrubs, barren land or trees"} is missing: {REASON[figure[1]]}')
        elif 2 * over % (2 * under) == under:
            tags.add('a mean is an exact half')
        tags.add('k is 0' if k == 0 else 'k is W' if k == len(q['watersheds']) else 'k is less than W, and more than 0')
        if figure[1] and k:
            tags.add('a mean is missing, and its k is not 0')
    areas = [w[0] for w in q['watersheds']]
    for name, holds in (('one watershed', len(areas) == 1), ('12 watersheds', len(areas) == 12), ('an area of 0 beside others', 0 in [v for v, _ in areas] and any(v for v, _ in areas)),
                        ('all areas that are known are 0', all(not v for v, _ in areas) and any(v == 0 for v, _ in areas)), ('an area is 10^14', [A14, 0] in areas),
                        ('an area without a line, with `zero`', zero and [None, 2] in areas)):
        if holds:
            tags.add(name)
    known_sizes = [v for v, _ in seen['sizes'] if v is not None]
    if q['over'] == 'parts':
        tags |= {name for name, holds in (('`parts`: no plains and no slopes in a watershed beside others', 0 in known_sizes and any(known_sizes) and any(w[1] == w[2] == [0, 0] for w in q['watersheds'])), ('`parts`: no plains and no slopes in all watersheds', all(w[1] == w[2] == [0, 0] for w in q['watersheds']))) if holds}
    for (area, plains, slopes, shares), two in zip(q['watersheds'], found['farmland']):
        three = [area, plains, slopes]
        if plains[0] is not None and slopes[0] is not None and plains[0] + slopes[0] > 10**6:
            tags.add(f"the shares of plains and slopes add up to more than 1,000,000, `{q['over']}`")
        if zero and [None, 2] in (plains, slopes):
            tags.add(f"plains or slopes without a line, with `zero`, `{q['over']}`")
        if any(cell[1] for cell in three):
            tags.add(f"missing in a watershed, `{q['over']}`: " + ' and '.join(name for name, cell in zip(('area', 'plains', 'slopes'), three) if cell[1]))
        places = tuple(i for i, cell in enumerate([*shares, *three]) if cell[1])
        cells = [[*shares, *three][i][1] for i in places]
        if places in LAND_GAPS and not (zero and any(i < 14 and reason == 2 for i, reason in zip(places, cells))) and len(set(cells)) == len(cells):
            tags.add(gaps_of_land(places))
        for figure in two:
            if figure[1]:
                tags.add(f'the farmland of a watershed is missing: {REASON[figure[1]]}')
            elif figure[0] > 10**6:
                tags.add('the farmland of a watershed is above 1,000,000')
        values = [v for v, _ in shares]
        tags |= {name for name, holds in (('a share is 0', 0 in values), ('a share is 1,000,000', 10**6 in values), ('a share has no line, `zero`', zero and [None, 2] in shares), ('no line for the slopes', shares[:7] == [[None, 2]] * 7),
                                          ('one crop outside kharif on the plains is missing, `kharif`, and the farmland is known', single == 'kharif' and shares[11][1] and not two[1][1]),
                                          ('crops that change the farmland when each is rounded to two decimals', all(v and v % 100 == 49 for v in values[3:7]))) if holds}


def gaps_of_land(places):
    return 'missing in one watershed: ' + ' and '.join(LAND_COLUMNS[i] for i in places)


LAND_CASES = [f'{a}, {b}, {c}, {d}' for a in ('strict', 'skip') for b in ('zero', 'missing') for c in ('kharif', 'both') for d in ('parts', 'whole')] + \
    [f'missing in a watershed, `{over}`: ' + ' and '.join(names) for over in ('parts', 'whole') for n in (1, 2, 3) for names in combinations(('area', 'plains', 'slopes'), n)] + \
    [f'{name}, `{over}`' for name in ('the shares of plains and slopes add up to more than 1,000,000', 'plains or slopes without a line, with `zero`') for over in ('parts', 'whole')] + ['`parts`: no plains and no slopes in a watershed beside others', '`parts`: no plains and no slopes in all watersheds'] + [*dict.fromkeys(gaps_of_land(places) for places in LAND_GAPS)] + \
    [f'the mean of {name} is missing: {REASON[i]}' for name in ('farmland', 'shrubs, barren land or trees') for i in REASONS] + [f'the farmland of a watershed is missing: {REASON[i]}' for i in REASONS] + \
    ['a mean is an exact half', 'k is 0', 'k is W', 'k is less than W, and more than 0', 'a mean is missing, and its k is not 0', 'one watershed', '12 watersheds', 'an area of 0 beside others', 'all areas that are known are 0', 'an area is 10^14',
     'an area without a line, with `zero`', 'the farmland of a watershed is above 1,000,000', 'a share is 0', 'a share is 1,000,000', 'a share has no line, `zero`', 'no line for the slopes',
     'one crop outside kharif on the plains is missing, `kharif`, and the farmland is known', 'crops that change the farmland when each is rounded to two decimals']


# ------------------------------------------------ drought

DROUGHT_GAPS = [('moderate',), ('severe',), ('spell',), ('area',), ('moderate', 'severe'), ('moderate', 'spell'), ('severe', 'spell'), ('moderate', 'area'), ('severe', 'area'), ('spell', 'area'), ('moderate', 'later severe'), ('spell', 'later spell')]
STATES = [*product((0, 1, None), repeat=2)]


def make_drought(r, turn):
    pick = [(turn >> i) & 1 for i in range(5)]
    q = {'gaps': ('strict', 'skip')[pick[0]], 'unknown': ('open', 'fails')[pick[1]], 'edge': ('at_least', 'above')[pick[2]], 'later': ('at_least', 'above')[pick[3]], 'among': ('one', 'all')[pick[4]]}
    how = r.choice(['plain', 'gaps', 'gaps', 'gaps', 'states', 'states', 'states', 'halves', 'many', 'no area', 'large'])
    years = r.choice([1, 2, 3, 3, 4, 6]) if turn % 29 else 100
    count = r.choice([1, 2, 3, 4, 5]) if years < 100 else 2
    limit = r.choice([5, 5, 5, 0, 1, 100, r.randint(2, 12)])
    if how == 'states':
        limit = r.choice([5, 5, 1, 7, 99])
        years = max(years, 2)

    def split(weeks):
        weeks = min(200, max(0, weeks))
        moderate = r.randint(max(0, weeks - 100), min(100, weeks))
        return [known(moderate), known(weeks - moderate)]

    def year():
        spell = r.choice([0, 1, 2, 2, 3, 4]) if how != 'large' else r.choice([A14, A14, r.randint(0, A14), A14 - 1])
        return [*split(r.choice([limit - 1, limit, limit, limit + 1, limit + 1, 0, r.randint(0, 20)] if how != 'large' else [200, 199, limit, 0])), known(spell)]

    watersheds = [[known(some_area(r)), [year() for _ in range(years)]] for _ in range(count)]
    often = r.choice([2, 2, 1, 0, 3, years, min(100, years + 1)]) if r.random() < .93 else 100
    spell = r.choice([2, 2, 1, 3, 0, A14])

    def lose(w, column, j, cell):
        if column == 'area':
            w[0] = cell
        else:
            w[1][j][{'moderate': 0, 'severe': 1, 'spell': 2}[column.replace('later ', '')]] = cell

    if how in ('plain', 'gaps', 'large'):
        kept = r.choice(watersheds)[1]
        added = sum(y[2][0] for y in kept)
        spell = r.choice([added // years, half_up(added, years), -(-added // years), spell])
    if how == 'gaps':
        for i, w in enumerate(watersheds):
            its = DROUGHT_GAPS[(turn + turn // 32 * 5 + i) % len(DROUGHT_GAPS)]
            j = r.randrange(years)
            late = r.randrange(j, years)
            if len(its) > 1 and its[1].startswith('later') and years > 1:
                j = r.randrange(years - 1)
                late = r.randrange(j + 1, years)
            for column, cell in zip(its, two_gone(r)):
                lose(w, column, late if column.startswith('later') else j, cell)
    elif how == 'states':
        often, spell = r.choice([1, 2]), r.choice([1, 2])
        for i, w in enumerate(watersheds):
            frequent, long = STATES[(turn + turn // 32 + 2 * i) % 9]
            if q['among'] == 'one' and q['unknown'] == 'open' and r.random() < .3:
                frequent, long = None, 0
            cells = two_gone(r)
            alone = r.randrange(years)
            for j, y in enumerate(w[1]):
                y[:2] = split(limit + 1 + r.randint(0, 3)) if frequent == 1 else split(limit - 1) if j else split(r.choice([0, limit - 1]))
                y[2] = known(spell + r.randint(0, 2) if long == 1 else r.randint(0, spell - 1))
                if frequent is None and (q['gaps'] == 'skip' or j >= alone):
                    y[r.randrange(2)] = cells[0] if j == alone else gone(r)
                if long is None and (q['gaps'] == 'skip' or j >= alone):
                    y[2] = cells[1] if j == alone or r.random() < .5 else gone(r)
            if r.random() < .3:
                w[0] = gone(r)
    elif how == 'halves':
        often, spell, size = r.choice([1, 2]), 2, 2 * r.randint(0, 30) + 1
        unit = r.choice([1, 10**6])
        years = max(2, min(years, 6))
        wet, much = split(0), split(limit + 1)
        first = [[*(known(v) for v, _ in much), known(2)] for _ in range(years)]
        second = [[*(known(v) for v, _ in (much if j < often else wet)), known(0 if limit else 1)] for j in range(years)]
        watersheds = [[known(size * unit), first], [known((128 - size) * unit), second]]
        if r.random() < .5:
            watersheds.reverse()
    elif how == 'many':
        for w in watersheds:
            w[1] = [[gone(r) if r.random() < .3 else cell for cell in y] for y in w[1]]
            if r.random() < .3:
                w[0] = gone(r)
    elif how == 'no area':
        for w in watersheds:
            w[0] = known(0) if r.random() < .7 else gone(r)
    return {**q, 'weeks': limit, 'often': often, 'spell': spell, 'watersheds': watersheds}


def state_name(v):
    return 'missing' if v is None else str(v)


def look_drought(tags, q, found, seen):
    tags.add(', '.join(q[name] for name in ('gaps', 'unknown', 'edge', 'later', 'among')))
    lines = q['watersheds']
    years = len(lines[0][1])
    for (area, its), state in zip(lines, seen['states']):
        a, b = state['frequent'], state['long']
        tags.add(f"frequent {state_name(a[0])}, long {state_name(b[0])}, `{q['unknown']}`")
        if a[1] and b[1] and a[1] != b[1]:
            tags.add('frequent and long are missing for different reasons')
        for name in ('both', 'one', 'count'):
            if state[name][1]:
                tags.add(f'{name} is missing: {REASON[state[name][1]]}')
        if b[1]:
            tags.add(f'the mean spell is missing: {REASON[b[1]]}')
        gaps = sorted({('area', None)} if area[1] else set()) + [(('moderate', 'severe', 'spell')[i], j) for j, y in enumerate(its) for i in range(3) if y[i][1]]
        reasons = ([area[1]] if area[1] else []) + [y[i][1] for y in its for i in range(3) if y[i][1]]
        if len(gaps) == 1:
            tags.add(gaps_in_years((gaps[0][0],)))
        elif len(gaps) == 2 and reasons[0] != reasons[1]:
            (x, i), (y, j) = gaps
            if x == 'area':
                tags.add(gaps_in_years((y, x)))
            elif i == j:
                tags.add(gaps_in_years((x, y)))
            elif (x, y) in (('moderate', 'severe'), ('spell', 'spell')):
                tags.add(gaps_in_years((x, 'later ' + y)))
        for week, reason in state['weeks']:
            if not reason and week == q['weeks']:
                tags |= {f"the weeks are the limit, `edge` {q['edge']}", f"the weeks are the limit, `later` {q['later']}"}
            elif not reason and abs(week - q['weeks']) == 1:
                tags.add('the weeks are one beside the limit')
            if week == 200:
                tags.add('200 weeks')
        if not a[1]:
            tags |= {name for name, holds in (('the count is `often`', state['count'][0] == q['often']), ('the count is one below `often`', state['count'][0] == q['often'] - 1)) if holds}
        if not b[1]:
            added, n, limit = state['added'], state['spells'], q['spell']
            tags |= {name for name, holds in (('the mean spell is the limit', added == limit * n), ('the mean spell is below the limit, and not when it is rounded', added < limit * n and half_up(added, n) >= limit),
                                              ('the mean spell is above the limit by less than 1', limit * n < added < (limit + 1) * n), ('the mean spell is above 1,000,000', added > 10**6 * n)) if holds}
        for j, (_, reason) in enumerate(state['weeks']):
            if q['among'] == 'one':
                if state['one'][1]:
                    tags.add('`one`: one is missing, and the weeks of the year are ' + ('missing for another reason' if reason and reason != state['one'][1] else 'known' if not reason else 'missing'))
                elif reason:
                    tags.add(f"`one`: one is {state['one'][0]}, and the weeks of a year are missing")
    for (figure, _, k, (over, under)), size in zip(seen['years'], seen['sizes']):
        if figure[1]:
            tags.add(f'the share of a year is missing: {REASON[figure[1]]}')
            if k:
                tags.add('the share of a year is missing, and its k is not 0')
        elif 2 * over % (2 * under) == under:
            tags.add('the share of a year is an exact half')
        if not size:
            tags.add('a year without a watershed')
        if k < size:
            tags.add('the k of a year is less than its watersheds')
    if found['share'][1]:
        tags.add(f"the matched share is missing: {REASON[found['share'][1]]}")
        if not found['area'][1]:
            tags.add('the matched area is known, and the share is not')
    else:
        over, under = seen['parts']
        if 2 * over % (2 * under) == under:
            tags.add('the matched share is an exact half')
        if over:
            tags.add('the matched area is above 0')
    if len({tuple(figure) for figure in found['years']}) > 1:
        tags.add('two years with different shares')
    tags |= {name for name, holds in (('one year', years == 1), ('100 years', years == 100), ('one watershed', len(lines) == 1), ('five watersheds', len(lines) == 5), ('`weeks` is 0', q['weeks'] == 0), ('`weeks` is 100', q['weeks'] == 100), ('`often` is 0', q['often'] == 0),
                                      ('`often` is 100', q['often'] == 100), ('`spell` is 0', q['spell'] == 0), ('`spell` is 10^14', q['spell'] == A14), ('an area is 0', any(area == [0, 0] for area, _ in lines))) if holds}


def gaps_in_years(names):
    return 'missing in one watershed: ' + ' and '.join(name.replace('later ', '') + ' of a later year' if 'later' in name else name for name in names)


DROUGHT_CASES = [', '.join(v) for v in product(('strict', 'skip'), ('open', 'fails'), ('at_least', 'above'), ('at_least', 'above'), ('one', 'all'))] + [gaps_in_years(names) for names in DROUGHT_GAPS] + \
    [f'frequent {state_name(a)}, long {state_name(b)}, `{c}`' for (a, b), c in product(STATES, ('open', 'fails'))] + \
    [f'{name} is missing: {REASON[i]}' for name in ('both', 'one', 'count', 'the mean spell', 'the share of a year', 'the matched share') for i in REASONS if name not in ('both', 'one', 'count', 'the mean spell') or i] + \
    [f'the weeks are the limit, `{a}` {b}' for a in ('edge', 'later') for b in ('at_least', 'above')] + \
    ['frequent and long are missing for different reasons', 'the weeks are one beside the limit', '200 weeks', 'the count is `often`', 'the count is one below `often`', 'the mean spell is the limit', 'the mean spell is below the limit, and not when it is rounded',
     'the mean spell is above the limit by less than 1', 'the mean spell is above 1,000,000', '`one`: one is missing, and the weeks of the year are missing for another reason', '`one`: one is missing, and the weeks of the year are known', '`one`: one is missing, and the weeks of the year are missing',
     '`one`: one is 1, and the weeks of a year are missing', '`one`: one is 0, and the weeks of a year are missing', 'the share of a year is missing, and its k is not 0', 'the share of a year is an exact half', 'a year without a watershed',
     'the k of a year is less than its watersheds', 'the matched area is known, and the share is not', 'the matched share is an exact half', 'the matched area is above 0', 'two years with different shares', 'one year', '100 years', 'one watershed', 'five watersheds',
     '`weeks` is 0', '`weeks` is 100', '`often` is 0', '`often` is 100', '`spell` is 0', '`spell` is 10^14', 'an area is 0']


# ------------------------------------------------ fish

FISH_GAPS = [('rabi',), ('zaid',), ('whole',), ('area',), ('rabi', 'zaid'), ('rabi', 'whole'), ('zaid', 'whole'), ('rabi', 'area'), ('zaid', 'area'), ('whole', 'area'), ('whole', 'later rabi'), ('whole', 'later zaid')]
PASSED = [*product((0, 1), repeat=3)]
CRITS = (384_145_882, 384_145_882, 384_145_882, 270_554_345, 10**9)
SHAPES = {1: (1, 2, 3, 4, 5), 0: (3, 1, 4, 2, 3), -1: (5, 4, 3, 2, 1)}


def make_fish(r, turn):
    q = {'gaps': ('strict', 'skip')[turn % 2], 'unknown': ('open', 'fails')[turn // 2 % 2], 'dry': ('out', 'zero')[turn // 4 % 2]}
    how = r.choice(['tests', 'tests', 'tests', 'gaps', 'gaps', 'gaps', 'gaps', 'edge', 'edge', 'dry', 'dry', 'dry', 'crit', 'crit', 'lost', 'lost', 'lost', 'lost', 'lost', 'lost', 'few', 'few', 'no whole', 'halves', 'halves', 'crit', 'free'])
    limit = r.choice([[30, 100], [30, 100], [3, 10], [1, 3], [r.randint(1, 99), 100], [0, 1], [1, 1], [999, 1_000], [0, 7]])
    crit = r.choice(CRITS)
    count, years = r.choice([1, 2, 3, 4, 4, 4]), r.choice([5, 5, 6, 7, 8]) if turn % 37 else 100
    if years == 100:
        count, how = 1, 'free'
    if how in ('tests', 'gaps', 'halves'):
        limit = r.choice([[30, 100], [3, 10], [1, 3], [50, 100]])
        crit = 384_145_882
    if how == 'edge' and r.random() < .5:
        limit = r.choice([[1, 3], [2, 7], [2, 3]])
    c, d = limit

    def above(passed, whole):
        """A surface whose share is above the limit, or not."""
        return known(r.randint(c * whole // d + 1, max(whole, c * whole // d + 1)) if passed else r.randint(0, c * whole // d))

    def watershed(rabi, zaid, slope, n=None):
        n = n or years
        unit = r.choice([100, 1_000, 10**9])
        steps = SHAPES[slope] if n == 5 else sorted(range(1, n + 1), reverse=slope < 0) if slope else [r.choice([2, 3]) for _ in range(n)]
        wholes = [step * unit for step in steps]
        if slope == 0 and n > 5:
            wholes[-1] = wholes[0]
            wholes = wholes if direction(wholes, crit)[0] == 0 else [wholes[0]] * n
        return [known(some_area(r)), [[above(rabi, w), above(zaid, w), known(w)] for w in wholes]]

    def passes(i):
        a, b, t = PASSED[(turn // 8 + 3 * i) % 8] if r.random() < .6 else (1, 1, 1)
        return a, b, r.choice([0, 0, 1]) if t else -1

    watersheds = [watershed(*passes(i)) for i in range(count)]
    whole_one = count > 1 and r.random() < .5
    if whole_one:
        watersheds[0] = [known(r.randint(1, 1_000)), watershed(1, 1, 1)[1]]
    if how == 'gaps':
        for i, w in enumerate(watersheds):
            its = [*FISH_GAPS, ('rabi', 'whole'), ('zaid', 'whole')][(turn // 8 + turn % 8 + i) % (len(FISH_GAPS) + 2)]
            j = r.randrange(years - 1)
            late = r.randrange(j + 1, years)
            for column, cell in zip(its, two_gone(r)):
                if column == 'area':
                    w[0] = cell
                else:
                    w[1][late if 'later' in column else j][('rabi', 'zaid', 'whole').index(column.replace('later ', ''))] = cell
    elif how == 'edge':
        for w in watersheds:
            for season in (0, 1):
                side = r.choice([0, 0, 1, -1, 2, 2])
                for j, y in enumerate(w[1]):
                    if side == 2:
                        y[2] = known(10_000_000 * d)
                        y[season] = known(max(0, c * 10_000_000 + (1 if limit[0] < d else -1) * (j == 0)))
                    else:
                        m = r.randint(1, 9)
                        if season == 0:
                            y[2] = known(4 * d * m)
                        m = y[2][0] // d
                        lean = 0 if not 0 < c < d or years % 2 and j == years - 1 else m // 4 if j % 2 else -(m // 4)
                        previous = w[1][j - 1][2][0] if j else 0
                        if lean and j % 2 and previous:
                            y[2] = known(previous)
                            m = previous // d
                            lean = m // 4
                        y[season] = known(max(0, c * m + lean + side * (j == 0)))
    elif how == 'dry':
        for w in watersheds:
            part = r.choice([1, .7, .5])
            for y in w[1]:
                if r.random() < part:
                    y[2] = known(0)
                    y[0], y[1] = (known(0) if r.random() < .6 else known(r.randint(1, 100)) for _ in range(2))
            if r.random() < .4:
                y = r.choice([y for y in w[1] if y[2] == [0, 0]] or w[1])
                y[r.choice([0, 0, 1])] = gone(r)
    elif how == 'crit':
        n = r.choice([5, 5, 10])
        w = watershed(1, 1, 0, n)
        while True:
            order = r.sample(range(1, n + 1), n) if n == 10 else r.choice([r.sample(range(1, 6), 5), r.sample([1, 1, 2, 3, 4], 5), [r.choice([4, 5])] * 4 + [r.randint(1, 3)], [1, 1, 2, 3, 4], [5, 4, 3, 3, 2], [r.choice([1, 2])] * 4 + [3]])
            left = direction(order, 0)[1] or 0
            room = direction(order, 1)
            size = left - room[1] if room[1] is not None else 0
            if size and left and left % size == 0 and left // size <= 10**9:
                break
        crit = left // size + r.choice([0, 0, -1, -1, 1, 1])
        w[1] = [[above(1, v * 1_000), above(1, v * 1_000), known(v * 1_000)] for v in order]
        watersheds = [w]
    elif how == 'lost':
        for i, w in enumerate(watersheds):
            which = 1 + (turn // 8 + i) % 7
            if whole_one and i == 0:
                continue
            cells = [[None, reason] for reason in r.sample(REASONS, 3)]
            if which == 7 and r.random() < .85:
                cells[2] = [None, r.choice((1, 2, 3, 3, 4, 2))]
                for y in w[1]:
                    if q['gaps'] == 'skip' or y is w[1][-1]:
                        y[2] = cells[2]
                continue
            if which & 4:
                if q['gaps'] == 'strict' or r.random() < .5:
                    w[1] = w[1][:4]
                else:
                    for y in w[1][4:]:
                        y[2] = cells[2]
            for y in w[1]:
                for season in (0, 1):
                    if which >> season & 1 and (q['gaps'] == 'skip' or y is w[1][-1]):
                        y[season] = cells[season]
        shortest = min(len(w[1]) for w in watersheds)
        if shortest < years:
            watersheds = [[w[0], w[1][:shortest]] for w in watersheds if len(w[1]) == shortest or q['gaps'] == 'strict']
    elif how == 'no whole':
        for i, w in enumerate(watersheds):
            if i or not whole_one:
                for y in w[1]:
                    y[2] = [None, REASONS[(turn // 8 + i) % 5]]
    elif how == 'few':
        years = r.choice([1, 1, 2, 3, 4])
        watersheds = [[w[0], w[1][:years]] for w in watersheds]
    elif how == 'halves':
        size, unit = 2 * r.randint(0, 63) + 1, r.choice([1, 10**6])
        watersheds = [watershed(1, 1, 1), watershed(1, 0, 1)]
        watersheds[0][0], watersheds[1][0] = known(size * unit), known((128 - size) * unit)
        for w, season in product(watersheds, (0, 1)):
            part = 2 * r.randint(33, 63) + 1 if w is watersheds[0] or season == 0 else 2 * r.randint(0, 15) + 1
            for y in w[1]:
                y[2] = known(128 * (y[2][0] // 128 or 1))
                y[season] = known(part * (y[2][0] // 128))
    elif how == 'free':
        top = r.choice([10, 1_000, A14, A14])
        watersheds = [[known(some_area(r)), [[known(r.choice([r.randint(0, top), top])) for _ in range(3)] for _ in range(years)]] for _ in watersheds]
        if r.random() < .3:
            for w in watersheds:
                w[0] = known(0) if r.random() < .8 else gone(r)
    return {**q, 'crit': crit, 'limit': limit, 'watersheds': watersheds}


def tests_name(inside, unknown):
    return 'rabi {}, zaid {}, trend {}, `{}`'.format(*(state_name(None if reason else int(v)) for v, reason in inside), unknown)


def look_fish(tags, q, found, seen):
    tags.add(', '.join(q[name] for name in ('gaps', 'unknown', 'dry')))
    lines, (c, d) = q['watersheds'], q['limit']
    for (area, its), state, (score, flag, *three) in zip(lines, seen['states'], found['watersheds']):
        inside = state['inside']
        if all(not reason for _, reason in inside):
            tags.add(tests_name(inside, 'any'))
            if any(line[1][1] for line in found['watersheds']) and flag[0] == 1 and q['gaps'] == 'skip':
                tags.add('a flag of 1 beside a missing one, skip')
        else:
            tags.add('missing: ' + ', '.join(name for name, (_, reason) in zip(('rabi', 'zaid', 'trend'), inside) if reason) + f", `{q['unknown']}`")
        if len({reason for _, reason in inside if reason}) > 1:
            tags.add('two of the three are missing for different reasons')
        for name, figure in zip(('the score', 'the share of rabi', 'the share of zaid', 'the trend'), (score, *three)):
            if figure[1]:
                tags.add(f'{name} is missing: {REASON[figure[1]]}')
        for season, share in zip(('rabi', 'zaid'), state['shares']):
            if share:
                over, under = share
                gap = over * d - c * under
                tags |= {name for name, holds in ((f'the share of {season} is the limit', gap == 0), (f'the share of {season} is above the limit, and not when it is rounded to millionths', gap > 0 and half_up(10**6 * over, under) * d <= c * 10**6),
                                                  (f'the share of {season} is above 1', over > under), (f'the share of {season} is an exact half', 2 * 10**6 * over % (2 * under) == under)) if holds}
        if state['room'] is not None:
            tags |= {name for name, holds in (('the trend is at its limit', state['room'] == 0), ('the trend is above its limit by one step of `crit` or less', 0 < state['room'] <= 2_250), ('the trend is below its limit by one step of `crit` or less', -2_250 <= state['room'] < 0)) if holds}
            tags.add(f'the trend is {three[2][0]}')
        gaps = [('area', None, area[1])] * (area[1] > 0) + [(('rabi', 'zaid', 'whole')[i], j, y[i][1]) for j, y in enumerate(its) for i in range(3) if y[i][1]]
        if len(gaps) == 1:
            tags.add(gaps_in_years((gaps[0][0],)))
        elif len(gaps) == 2 and gaps[0][2] != gaps[1][2]:
            (x, i, _), (y, j, _) = gaps
            tags.add(gaps_in_years((y, x) if x == 'area' else (x, y) if i == j else (x, 'later ' + y)))
        zeros = [y for y in its if y[2] == [0, 0]]
        if zeros:
            tags |= {name for name, holds in ((f"a year with the whole 0, `{q['dry']}`", True), (f"all known wholes are 0, `{q['dry']}`", all(not y[2][0] for y in its)), (f"the whole is 0, and rabi or zaid is above 0, `{q['dry']}`", any(y[0][0] or y[1][0] for y in zeros)),
                                              ('the whole is 0, and rabi or zaid is missing', any(y[0][1] or y[1][1] for y in zeros))) if holds}
        wholes = [y[2][0] for y in its if not y[2][1]]
        tags |= {name for name, holds in ((f"{len(wholes)} known wholes, {q['gaps']}", len(wholes) in (4, 5)), ('two years with the same whole', len(set(wholes)) < len(wholes)), ('rabi or zaid is above the whole', any(None not in (x[0], y[2][0]) and x[0] > y[2][0] for y in its for x in y[:2])),
                                          ('no more than three known wholes', len(wholes) < 4)) if holds}
    figure, (over, under) = found['share'], seen['parts']
    if figure[1]:
        tags.add(f'the good share is missing: {REASON[figure[1]]}')
        if found['k']:
            tags.add('the good share is missing, and k is not 0')
        if not found['area'][1]:
            tags.add('the good area is known, and the share is not')
    else:
        tags |= {name for name, holds in (('the good share is an exact half', 2 * over % (2 * under) == under), ('the good share is above 0 and below 1', 0 < over < 10**6 * under), ('k is less than W, and more than 0', 0 < found['k'] < len(lines))) if holds}
    tags |= {name for name, holds in (('one year', len(lines[0][1]) == 1), ('100 years', len(lines[0][1]) == 100), ('one watershed', len(lines) == 1), ('four watersheds', len(lines) == 4), ('the limit is 0', c == 0), ('the limit is 1', c == d), ('d is 1', d == 1), ('d is 1,000', d == 1_000), ('`crit` is 10^9', q['crit'] == 10**9),
                                      ('an area is 0', any(area == [0, 0] for area, _ in lines)), ('a surface is 10^14', any(cell == [A14, 0] for _, its in lines for y in its for cell in y))) if holds}


FISH_CASES = [', '.join(v) for v in product(('strict', 'skip'), ('open', 'fails'), ('out', 'zero'))] + [gaps_in_years(names) for names in FISH_GAPS] + [tests_name([(v, 0) for v in passed], 'any') for passed in PASSED] + \
    [f"missing: {', '.join(names)}, `{b}`" for n in (1, 2, 3) for names in combinations(('rabi', 'zaid', 'trend'), n) for b in ('open', 'fails')] + \
    [f'{name} is missing: {REASON[i]}' for name in ('the score', 'the share of rabi', 'the share of zaid', 'the trend', 'the good share') for i in REASONS] + [f'the trend is {v}' for v in (-1, 0, 1)] + \
    [f'the share of {season} is {what}' for season in ('rabi', 'zaid') for what in ('the limit', 'above the limit, and not when it is rounded to millionths', 'above 1', 'an exact half')] + \
    [f'{name}, `{dry}`' for name in ('a year with the whole 0', 'all known wholes are 0', 'the whole is 0, and rabi or zaid is above 0') for dry in ('out', 'zero')] + [f'{n} known wholes, {gaps}' for n in (4, 5) for gaps in ('strict', 'skip')] + \
    ['two of the three are missing for different reasons', 'the trend is at its limit', 'the trend is above its limit by one step of `crit` or less', 'the trend is below its limit by one step of `crit` or less', 'the whole is 0, and rabi or zaid is missing',
     'two years with the same whole', 'a flag of 1 beside a missing one, skip', 'rabi or zaid is above the whole', 'no more than three known wholes', 'the good share is missing, and k is not 0', 'the good area is known, and the share is not', 'the good share is an exact half',
     'the good share is above 0 and below 1', 'k is less than W, and more than 0', 'one year', '100 years', 'one watershed', 'four watersheds', 'the limit is 0', 'the limit is 1', 'd is 1', 'd is 1,000', '`crit` is 10^9', 'an area is 0', 'a surface is 10^14']


# ------------------------------------------------ works

NAMES = {'a class': ['HIGH', ' high_', 'High', 'Medium', 'medium\t', 'LOW', 'low', '-Low\n'], 'a blank name': ['', 'No-Data', 'NO  DATA', 'no_data ', ' - ', '\r\n', '_'],
         'a wrong name': ['Good', 'NA', 'Very High', 'n/a', 'hi gh', 'H\u00cdGH', '\u00a0high', 'low\u2014', 'nodata', 'no data x', '\u0909\u091a\u094d\u091a', 'highs', 'LO']}
WORKS_GAPS = [('index',), ('organic',), ('a number',), ('organic', 'a number'), ('index', 'organic'), ('a number', 'a later number')]


def make_works(r, turn):
    q = {'gaps': ('strict', 'skip')[turn % 2], 'absent': ('zero', 'missing')[turn // 2 % 2]}
    tops = ('in', 'out')[turn // 4 % 2], ('in', 'out')[turn // 8 % 2]

    def limits(low, high, top, largest):
        low, high = r.choice([(low, high), (low, high), sorted(r.randint(0, largest) for _ in range(2)), (high, high), (0, high), (low, 10**9), (0, 0)])
        return [low, high, top]

    index_limits, works_limits = limits(330_000, 660_000, tops[0], 10**6), limits(100, 300, tops[1], 1_000)

    def beside(low, high, largest):
        return min(largest, max(0, r.choice([low, high]) + r.choice([-1, 0, 0, 1]))) if r.random() < .8 else r.choice([0, largest, r.randint(0, largest)])

    size = r.choice([1, 1, 2, 2, 3, 7]) if turn % 31 else 1_000
    how = r.choice(['plain', 'gaps', 'gaps', 'gaps', 'many', 'all lost'])
    villages = []
    for i in range(r.choice([1, 2, 3, 4]) if size < 1_000 else 1):
        wanted = beside(*works_limits[:2], size * 10**6)
        cuts = [0] * size
        if size == 1_000:
            for j in range(size):
                cuts[j] = wanted // size + (j < wanted % size)
        else:
            for j in range(size):
                cuts[j] = min(10**6, wanted if j == size - 1 else r.randint(0, wanted))
                wanted -= cuts[j]
        name = None if r.random() < .3 else r.choice(NAMES[r.choice([*NAMES])])
        organic = r.choice([0, 10**6, r.randint(0, 10**6), 2 * r.randint(0, 499_999) + 1])
        village = [name, known(beside(*index_limits[:2], 10**6)), known(organic), [known(v) for v in cuts]]
        if how == 'gaps':
            places = WORKS_GAPS[(turn // 16 + turn + i) % len(WORKS_GAPS)]
            later = sorted(r.sample(range(size), 2)) if size > 1 else [0, 0]
            for place, cell in zip(places, two_gone(r, (2,) if q['absent'] == 'zero' and r.random() < .7 else ())):
                if place in ('index', 'organic'):
                    village[1 if place == 'index' else 2] = cell
                    if place == 'index' and r.random() < .4:
                        village[:2] = [r.choice([None, '', 'No-Data']), [None, 2]]
                elif size > 1 or 'later' not in place:
                    village[3][later['later' in place]] = cell
        elif how == 'many':
            village[1:3] = [gone(r) if r.random() < .3 else cell for cell in village[1:3]]
            village[3] = [gone(r) if r.random() < .4 else cell for cell in village[3]]
        elif how == 'all lost':
            village[3] = [gone(r) if r.random() < .5 or size > 9 else [None, r.choice([2, 4])] for _ in village[3]]
            if r.random() < .3:
                village[3] = [[None, 2] for _ in village[3]]
        villages.append(village)
    return {**q, 'irrigation': index_limits, 'works': works_limits, 'villages': villages}


def kind_of_name(name):
    return next(('no name' if name is None else kind for kind, names in NAMES.items() if name in names or name is None), 'other')


def look_works(tags, q, found, seen):
    (low, high, top), (few, many, end) = q['irrigation'], q['works']
    tags.add(f"{q['gaps']}, {q['absent']}, irrigation `{top}`, works `{end}`")
    for (name, index, organic, numbers), line, state in zip(q['villages'], found['villages'], seen['states']):
        score, irrigation, _, its, _, number, k = line
        kind = kind_of_name(name)
        tags.add(f"{kind}, and the index is {'missing' if index[1] else 'known'}")
        if kind == 'a class':
            tags.add(f'the name is {state["word"]}')
        if irrigation[1]:
            tags.add(f'the class of irrigation is missing: {REASON[irrigation[1]]}')
        elif kind in ('no name', 'a blank name'):
            tags.add(f'the index gives the class {irrigation[0]}')
            v = index[0]
            tags |= {text for text, holds in (('the index is `low`', v == low), ('the index is one below `low`', v == low - 1), (f'the index is `high`, `{top}`', v == high), ('the index is one above `high`', v == high + 1), (f'the index, `low` and `high` are equal, `{top}`', v == low == high)) if holds}
        if number[1]:
            tags.add(f'the works are missing: {REASON[number[1]]}')
        else:
            v = number[0]
            tags.add(f'the works give the class {its[0]}')
            tags |= {text for text, holds in (('the works are `low`', v == few), ('the works are one below `low`', v == few - 1), (f'the works are `high`, `{end}`', v == many), ('the works are one above `high`', v == many + 1), (f'the works, `low` and `high` are equal, `{end}`', v == few == many),
                                              ('the works are known with a gap in the numbers', k < len(numbers)), ('the works are 0', v == 0), ('the works are above 1,000,000', v > 10**6)) if holds}
            if not organic[1]:
                tags.add('the score is an exact half' if state['half'] else 'the score is whole')
        if score[1]:
            tags.add(f'the score is missing: {REASON[score[1]]}')
        if organic[1]:
            tags.add('organic farming is missing, and the works are ' + ('known' if not number[1] else 'missing for another reason' if number[1] != organic[1] else 'missing'))
        elif number[1]:
            tags.add('organic farming is known, and the works are missing')
        gaps = [('index', index[1])] * (index[1] > 0) + [('organic', organic[1])] * (organic[1] > 0) + [('a number', reason) for _, reason in numbers if reason]
        if len(gaps) == 1:
            tags.add('missing in one village: ' + gaps[0][0])
        elif len(gaps) == 2 and gaps[0][1] != gaps[1][1] and not (q['absent'] == 'zero' and ('a number', 2) in gaps):
            tags.add('missing in one village: ' + ' and '.join((gaps[0][0], 'a later number' if gaps[0][0] == 'a number' else gaps[1][0])))
        tags |= {text for text, holds in (('no line in all numbers, `' + q['absent'] + '`', all(cell == [None, 2] for cell in numbers)), ('no line in a number, `' + q['absent'] + '`', [None, 2] in numbers), ('the index or organic farming has no line, `zero`', q['absent'] == 'zero' and [None, 2] in (index, organic)),
                                          ('the index has no line and no name stands before it, `zero`', q['absent'] == 'zero' and index == [None, 2] and irrigation[1]), ('organic farming is 0', organic[0] == 0), ('organic farming is 1,000,000', organic[0] == 10**6), ('one number', len(numbers) == 1), ('1,000 numbers', len(numbers) == 1_000)) if holds}
    tags |= {text for text, holds in (('one village', len(q['villages']) == 1), ('four villages', len(q['villages']) == 4), ('a limit is 10^9', 10**9 in (high, many)), ('`low` is 0', 0 in (low, few))) if holds}


WORKS_CASES = [f'{a}, {b}, irrigation `{c}`, works `{d}`' for a, b, c, d in product(('strict', 'skip'), ('zero', 'missing'), ('in', 'out'), ('in', 'out'))] + ['missing in one village: ' + ' and '.join(names) for names in WORKS_GAPS] + \
    [f'{kind}, and the index is {what}' for kind in ('no name', *NAMES) for what in ('known', 'missing')] + [f'the name is {word}' for word in ('high', 'medium', 'low')] + [f'the class of irrigation is missing: {REASON[i]}' for i in (*REASONS, 6)] + \
    [f'the {name} is missing: {REASON[i]}' for name in ('score',) for i in REASONS] + [f'the works are missing: {REASON[i]}' for i in REASONS] + [f'the index gives the class {i}' for i in (1, 2, 3)] + [f'the works give the class {i}' for i in (1, 2, 3)] + \
    [f'the {a} {b} {c}' for a, b in (('index', 'is'), ('works', 'are')) for c in ('`low`', 'one below `low`', '`high`, `in`', '`high`, `out`', 'one above `high`')] + [f'the {a}, `low` and `high` are equal, `{c}`' for a in ('index', 'works') for c in ('in', 'out')] + \
    ['the works are known with a gap in the numbers', 'the works are 0', 'the works are above 1,000,000', 'the score is an exact half', 'the score is whole', 'organic farming is missing, and the works are known', 'organic farming is missing, and the works are missing for another reason',
     'organic farming is known, and the works are missing', 'no line in all numbers, `zero`', 'no line in all numbers, `missing`', 'no line in a number, `zero`', 'no line in a number, `missing`', 'the index or organic farming has no line, `zero`', 'the index has no line and no name stands before it, `zero`', 'organic farming is 0',
     'organic farming is 1,000,000', 'one number', '1,000 numbers', 'one village', 'four villages', 'a limit is 10^9', '`low` is 0']


# ------------------------------------------------ services

GROUP_NAMES = ('schools', 'higher education', 'health', 'hospitals', 'banks', 'after the harvest', 'markets', 'societies', 'support', 'processing')
SPANS = [range(first, last + 1) for first, last in zip(FIRSTS, LASTS)]
SERVICE_GAPS = [(i,) for i in range(1, 24)] + [pair for span in SPANS for pair in combinations(span, 2)]


def make_services(r, turn):
    q = {'far': ('strict', 'skip')[turn % 2], 'near': ('strict', 'skip')[turn // 2 % 2]}
    le, lh = r.choice([(2_000_000, 8_000_000)] * 5 + [(0, 8_000_000), (2_000_000, 0), (FAR, FAR), (r.randint(1, 10**7), r.randint(1, 10**7))])
    how = r.choice(['plain', 'gaps', 'gaps', 'gaps', 'group', 'many', 'round'])
    villages = []
    for i in range(r.choice([1, 2, 3, 4])):
        cells = [known(r.choice([r.randint(0, 40_000_000), r.randint(0, 40_000) * 1_000, r.choice([0, FAR, 1_000_000])] if r.random() < .5 else [r.randint(0, 20_000_000)])) for _ in range(23)]
        for span, limit, far in ((range(1, 4), le, True), (range(4, 7), lh, False)):
            side = (turn // 4 + i) % 9
            side = side // 3 - 1 if far else side % 3 - 1
            if how == 'round':
                v = limit + side * r.randint(1, 4_999)
            else:
                v = limit + side * r.choice([1, 1, r.randint(1, 10**6)])
            v = min(FAR, max(0, v))
            for j in span:
                cells[j - 1] = known(r.randint(0, v) if far else r.randint(v, FAR))
            cells[r.choice(span) - 1] = known(v)
        if how == 'gaps':
            for place, cell in zip(SERVICE_GAPS[(turn // 4 * 3 + turn % 4 + 11 * i) % len(SERVICE_GAPS)], two_gone(r)):
                cells[place - 1] = cell
        elif how == 'group':
            for span in r.sample(SPANS, r.choice([1, 2, 3])) + ([SPANS[0]] if r.random() < .3 else []) + ([SPANS[1]] if r.random() < .4 else []):
                for j in span:
                    cells[j - 1] = gone(r)
        elif how == 'many':
            cells = [gone(r) if r.random() < .3 else cell for cell in cells]
        villages.append(cells)
    return {**q, 'le': le, 'lh': lh, 'villages': villages}


def look_services(tags, q, found, seen):
    tags.add(f"far {q['far']}, near {q['near']}")
    sides = {-1: 'below', 0: 'at', 1: 'above'}
    for cells, (ten, its_class, _, ks) in zip(q['villages'], found['villages']):
        for name, figure, span, take, k in zip(GROUP_NAMES, ten, SPANS, KINDS_OF, ks):
            its = [cells[i - 1] for i in span]
            if figure[1]:
                tags |= {f'{name}: missing', f'a distance is missing: {REASON[figure[1]]}'}
                if k:
                    tags.add(f'{name}: missing, with a known class')
            else:
                if k < len(span):
                    tags.add(f'{name}: known, with a missing class')
                where = [i for i, cell in zip(span, its) if cell == figure]
                tags.add(f'{name}: class {where[0]} alone gives the distance' if len(where) == 1 else 'two classes of one group have the distance')
        (e, a), (h, b) = ten[:2]
        if a or b:
            tags.add('schools and higher education are missing for different reasons' if a and b and a != b else 'schools and higher education are missing for one reason' if a and b else 'only schools are missing' if a else 'only higher education is missing')
            tags.add(f'the class is missing: {REASON[its_class[1]]}')
        else:
            tags.add(f"e is {sides[(e > q['le']) - (e < q['le'])]} its limit, h is {sides[(h > q['lh']) - (h < q['lh'])]} its limit")
            for name, v, limit in (('e', e, q['le']), ('h', h, q['lh'])):
                if v != limit and half_up(v, 10_000) * 10_000 == limit:
                    tags.add(f'{name} is not at its limit, and it is when it is rounded to 10 m')
                if abs(v - limit) == 1:
                    tags.add(f'{name} is one mm beside its limit')
        places = tuple(i for i, cell in enumerate(cells, 1) if cell[1])
        if places in SERVICE_GAPS and len({cells[i - 1][1] for i in places}) == len(places):
            tags.add('missing in one village: ' + ' and '.join(map(str, places)))
        tags |= {name for name, holds in (('a distance is 0', [0, 0] in cells), ('a distance is 20,015,114,000', [FAR, 0] in cells)) if holds}
    tags |= {name for name, holds in (('one village', len(q['villages']) == 1), ('four villages', len(q['villages']) == 4), ('`le` is 0', q['le'] == 0), ('`lh` is 0', q['lh'] == 0), ('`le` is 20,015,114,000', q['le'] == FAR), ('`lh` is 20,015,114,000', q['lh'] == FAR)) if holds}


SERVICES_CASES = [f'far {a}, near {b}' for a, b in product(('strict', 'skip'), repeat=2)] + ['missing in one village: ' + ' and '.join(map(str, places)) for places in SERVICE_GAPS] + [f'{name}: missing' for name in GROUP_NAMES] + \
    [f'{name}: {what}' for name, span in zip(GROUP_NAMES, SPANS) if len(span) > 1 for what in ('missing, with a known class', 'known, with a missing class', *(f'class {i} alone gives the distance' for i in span))] + ['societies: class 22 alone gives the distance', 'support: class 23 alone gives the distance', 'processing: class 18 alone gives the distance', 'schools and higher education are missing for one reason'] + [f'{what} is missing: {REASON[i]}' for what in ('a distance', 'the class') for i in REASONS] + \
    [f'e is {a} its limit, h is {b} its limit' for a, b in product(('below', 'at', 'above'), repeat=2)] + [f'{v} is {what}' for v in 'eh' for what in ('not at its limit, and it is when it is rounded to 10 m', 'one mm beside its limit')] + \
    ['two classes of one group have the distance', 'schools and higher education are missing for different reasons', 'only schools are missing', 'only higher education is missing', 'a distance is 0', 'a distance is 20,015,114,000', 'one village', 'four villages', '`le` is 0', '`lh` is 0',
     '`le` is 20,015,114,000', '`lh` is 20,015,114,000']


# ------------------------------------------------ settlements

NO_NAMES = (None, '', 'NA', 'n/a', 'N/A', 'No-Data', 'no  data', '--', ' \t', 'na ', '_NA_')
SPELLINGS = {'asha': ['Asha', 'asha ', 'ASHA', '\tAsha\n', '-asha-'], 'asha nagar': ['Asha Nagar', 'asha-nagar', 'ASHA__NAGAR', 'asha\r\nnagar'], 'asha1': ['Asha1'], 'ashanagar': ['AshaNagar'], 'aba': ['Aba', 'aba'], 'n a': ['N-A'], 'n': ['N'], 'nadia': ['Nadia'], 'z': ['Z', 'z'],
             'os': ['\u00c9cole'], 'os2': ['\u00e9cole'], 'nbsp': ['Asha\u00a0Nagar'], 'dash': ['Asha\u2014Nagar'], 'hindi': ['\u0906\u0936\u093e'], 'low plane': ['\uff21sha'], 'high plane': ['\U00010400sha'], 'digit': ['12'], 'sign': ['(a)', '(A)'], 'long': ['a' * 1_000], 'long hindi': ['\u0906' * 1_000]}
TYPES = {'pond': ['Pond', 'POND', ' pond'], 'check dam': ['check-dam', 'Check Dam', 'check_dam'], 'check': ['check'], 'well': ['Well']}


def make_settlements(r, turn):
    q = {'gaps': ('strict', 'skip')[turn % 2]}
    wells, how = r.random() < .4, r.choice(['plain', 'gaps', 'gaps', 'many'])
    names = r.sample([*SPELLINGS], r.choice([1, 2, 3])) + (['asha', 'asha nagar', 'asha1'] if r.random() < .3 else []) + (['low plane', 'high plane'] if r.random() < .1 else []) + (['os', 'os2'] if r.random() < .1 else [])
    if r.random() < .8:
        names.append(None)
    kinds = r.sample([*TYPES], r.choice([1, 2, 3])) + [None]
    records = []
    for _ in range(r.choice([1, 2, 4, 6, 8, 12]) if turn % 23 else 0):
        name, kind = r.choice(names), r.choice(kinds)
        text = '' if name is None else r.choice(SPELLINGS[name])
        records.append([r.choice(NO_NAMES) if name is None else text, None if wells else r.choice(NO_NAMES) if kind is None else r.choice(TYPES[kind]), known(r.choice([0, 1, r.randint(0, 50), r.randint(0, 50), 10**7]))])
    if how == 'gaps' and records:
        for i in r.sample(range(len(records)), min(len(records), r.choice([1, 1, 2]))):
            records[i][2] = gone(r)
    elif how == 'many':
        for record in records:
            if r.random() < .5:
                record[2] = gone(r)
    return {**q, 'records': records}


def look_settlements(tags, q, found, seen):
    tags.add(q['gaps'])
    records, pairs = q['records'], seen['pairs']
    if not records:
        tags.add('no records')
    firsts = [pairs[line[0] - 1] for line in found['groups']]
    for pair, (first, count, figure, k) in zip(firsts, found['groups']):
        its = [record for record, other in zip(records, pairs) if other == pair]
        reasons = [cell[1] for _, _, cell in its if cell[1]]
        tags |= {name for name, holds in ((f'the households are missing: {REASON.get(figure[1])}', figure[1]), ('one record in a group', count == 1), ('three records in a group or more', count >= 3), ('a gap alone in a group of two or more', len(reasons) == 1 < count),
                                          ('two gaps in a group for different reasons', len(set(reasons)) > 1), (f"a gap and a number in a group, {q['gaps']}", 0 < len(reasons) < count), ('the households are 0', figure[0] == 0), ('the households are above 10,000,000', (figure[0] or 0) > 10**7),
                                          ('one settlement in two spellings', pair[0] and len({record[0] for record in its}) > 1), ('one type in two spellings', pair[1] and len({record[1] for record in its}) > 1),
                                          ('a settlement without a name, with a type', pair[0] is None and pair[1]), ('a settlement with a name, without a type', pair[0] and not pair[1]), ('neither settlement nor type has a name', pair == (None, None)),
                                          ('two forms of no name in one group', pair[0] is None and len({record[0] for record in its}) > 1)) if holds}
        if pair[0] is None:
            tags |= {f'without a name: {record[0]!r}' for record in its}
        if pair[1] is None:
            tags |= {f'without a type: {record[1]!r}' for record in its}
    for (a, x), (b, y) in zip(firsts, firsts[1:]):
        if a == b:
            tags.add('two types of one settlement' if y else 'a type and none of one settlement')
        elif b is None:
            tags.add('a settlement without a name is the last')
        elif b.startswith(a):
            tags.add('a settlement is the beginning of the next one')
        if a and b and b.startswith('\U00010400') and a.startswith('\uff21'):
            tags.add('the order of the signs is not that of their halves')
        if x and y and a == b and y.startswith(x):
            tags.add('a type is the beginning of the next one')
    order = [line[0] for line in found['groups']]
    tags |= {name for name, holds in (('the groups are not in the order of their first records', order != sorted(order)), ('one group', len(order) == 1), ('five groups or more', len(order) >= 5), ('all without a type', records and all(kind is None for _, kind, _ in records)),
                                      ('one type in two settlements', any(a != b and x == y and x for (a, x), (b, y) in combinations(firsts, 2))), ('two texts that differ in a letter with an accent', {'\u00c9cole', '\u00e9cole'} <= {name for name, _, _ in records}),
                                      ('a text of 1,000 characters', any(name and len(name) == 1_000 for name, _, _ in records)), ('a no-break space or a long dash', any(name and set(name) & {'\u00a0', '\u2014'} for name, _, _ in records)),
                                      ('households of 10,000,000', any(cell[0] == 10**7 for _, _, cell in records)), ('`N-A` is a name', any(name == 'N-A' for name, _, _ in records))) if holds}


SETTLEMENTS_CASES = ['strict', 'skip', 'no records', 'one record in a group', 'three records in a group or more', 'a gap alone in a group of two or more', 'two gaps in a group for different reasons', 'a gap and a number in a group, strict', 'a gap and a number in a group, skip', 'the households are 0',
                     'the households are above 10,000,000', 'one settlement in two spellings', 'one type in two spellings', 'a settlement without a name, with a type', 'a settlement with a name, without a type', 'neither settlement nor type has a name', 'two forms of no name in one group',
                     'two types of one settlement', 'a type and none of one settlement', 'a settlement without a name is the last', 'a settlement is the beginning of the next one', 'the order of the signs is not that of their halves', 'a type is the beginning of the next one',
                     'the groups are not in the order of their first records', 'one group', 'five groups or more', 'all without a type', 'one type in two settlements', 'two texts that differ in a letter with an accent', 'a text of 1,000 characters', 'a no-break space or a long dash',
                     'households of 10,000,000', '`N-A` is a name'] + [f'the households are missing: {REASON[i]}' for i in REASONS] + [f'without a {what}: {name!r}' for what in ('name', 'type') for name in NO_NAMES]


# ------------------------------------------------ villages

def make_villages(r, turn):
    q = {'by': ('villages', 'works')[turn % 2], 'gaps': ('strict', 'skip')[turn // 2 % 2], 'unknown': ('open', 'fails')[turn // 4 % 2], 'absent': ('zero', 'missing')[turn // 8 % 2], 'op': r.choice([*SIGNS])}
    of_works, count = q['by'] == 'works', r.choice([1, 2, 3, 4, 5, 6, 6])
    calm = r.random() < .33
    pool = r.sample([11, 12, 13, 14, 15, 99, 1, 2, 3, 10**9], r.choice([3, 5, 6]))
    limit = r.choice([100, 100, 1, 0, 1_000] if of_works else [170_000, 0, 5, -3, A14, -A14])
    size = r.choice([1, 2, 2, 3]) if turn % 29 else 1_000
    q |= {'limit': limit, 'W': count}
    if of_works:
        q['F'] = size

    def one_list():
        its = r.sample(pool, r.choice([1, 2, 3, 3]))
        if r.random() < .15:
            its = []
        if r.random() < .25:
            its.insert(r.randrange(len(its) + 1), r.choice([0, -5, None, -10**12]))
        if its and r.random() < .15:
            its.append(its[0])
        return its

    lists = []
    for key in [*range(1, count + 1)] + ([count + 1, 100_001] if r.random() < .2 else []):
        way, its = r.random(), one_list()
        lines = [its]
        if way < (.02 if calm else .12):
            lines = []
        elif way < (.04 if calm else .22):
            lines = [None] * r.choice([1, 1, 2])
        elif way < (.06 if calm else .32):
            lines = [its, r.choice([its[::-1] if its != its[::-1] else [*its, 0], [*its, 0], [*its, 77], None])]
        elif way < (.1 if calm else .4):
            lines = [its, [*its]]
        lists += [[key, line] for line in lines]

    def amount():
        if of_works:
            wanted = max(0, limit + r.choice([-1, 0, 0, 1, 1, -50, 50]))
            if size == 1_000:
                return [wanted // size + (j < wanted % size) for j in range(size)]
            first = [r.randint(0, wanted) for _ in range(size - 1)]
            its = []
            for v in first:
                its.append(min(v, wanted))
                wanted -= its[-1]
            return [*its, wanted]
        return min(A14, max(-A14, limit + r.choice([-1, 0, 0, 1, 1, r.randint(-10**6, 10**6)])))

    data = []
    for key in ([*range(1, count + 1)] if of_works else pool) + ([500] if r.random() < .3 else []):
        lines, way = [amount()], r.random()
        lost = .15 if calm else .8
        if way < lost / 4:
            lines = []
        elif way < lost / 2:
            if of_works:
                lines = [[None if r.random() < .6 else v for v in lines[0]]] * r.choice([1, 1, 2])
            else:
                lines = [None] * r.choice([1, 1, 2])
        elif way < lost * 3 / 4:
            other = amount()
            if of_works:
                if size > 1 and r.random() < .5:
                    lines[0][r.randrange(size)] = None
                other = [v if v is None or r.random() < .5 else r.choice([None, w, w + 1]) for v, w in zip(lines[0], other)]
            lines.append(r.choice([other, None]) if not of_works else other)
        elif way < lost:
            lines.append(lines[0])
        data += [[key, line if not of_works else [*line]] for line in lines]
    if r.random() < .5:
        r.shuffle(lists)
        r.shuffle(data)
    asked = r.sample(pool, r.randint(1, len(pool))) + ([4_242] if r.random() < .3 else [])
    if r.random() < .5:
        asked.sort()
    q |= {'lists': None if r.random() < .06 else lists, 'data': None if r.random() < .11 else data, 'asked': [] if r.random() < .05 else asked}
    if r.random() < .04:
        q['lists'] = []
    if r.random() < .06:
        q['data'] = []
    return q


def look_villages(tags, q, found, seen):
    by, zero = q['by'], q['absent'] == 'zero'
    tags |= {', '.join(q[name] for name in ('by', 'gaps', 'unknown', 'absent')), f"{by}, {q['op']}"}
    asked = set(q['asked'])
    for w, (mark, inside, (its, why)) in enumerate(zip(found['marks'], seen['inside'], seen['lists']), 1):
        if why:
            tags.add(f'{by}: a list is missing: {REASON[why]}')
            if by == 'villages' and q['unknown'] == 'fails':
                tags.add('villages, `fails`: a list is missing')
        else:
            tags |= {name for name, holds in (('an empty list', not its), ('a list with an entry below 1', any(v is not None and v < 1 for v in its)), ('a list with the entry M', None in its), ('a list with an entry twice', len(set(its)) < len(its))) if holds}
        if mark[1]:
            tags.add(f'{by}: a mark is missing: {REASON[mark[1]]}')
        reasons = [reason for _, reason in inside if reason]
        if by == 'villages':
            values = [v for v, _ in inside]
            tags |= {name for name, holds in ((f"villages: a test is missing beside a 1, `{q['unknown']}`", reasons and 1 in values), (f"villages: a test is missing beside a 0 and no 1, `{q['unknown']}`", reasons and 0 in values and 1 not in values), ('villages: two tests are missing for different reasons, and none is 1', len(set(reasons)) > 1 and 1 not in values),
                                              ('villages: only a village that is not asked for gives the 1', not why and mark[0] == 1 and not any(v == 1 and x in asked for (v, _), x in zip(inside, [x for x in its if x is not None and x > 0]))),
                                              ('villages: all tests are 0', values and set(values) == {0})) if holds}
            tags |= {f'villages: a value is missing: {REASON[i]}' for i in reasons}
        else:
            numbers = [v for v, _ in inside]
            tags |= {f'works: a number is missing: {REASON[i]}' for i in reasons}
            tags |= {name for name, holds in ((f"works: a number is missing beside a known one, {q['gaps']}", reasons and len(reasons) < len(inside)), ('works: two numbers are missing for different reasons', len(set(reasons)) > 1), (f"works: no line, `{q['absent']}`", set(reasons) == {2}),
                                              ('works: a mark without a known list', why and not mark[1])) if holds}
            if numbers and None not in numbers and sum(numbers) == q['limit']:
                tags.add(f"works: the sum is the limit, {q['op']}")
    if by == 'villages':
        for key, v in q['data'] or []:
            if v == q['limit']:
                tags.add(f"villages: an amount is the limit, {q['op']}")
    for (figure, k, n), its in zip(found['villages'], seen['places']):
        reasons, values = [reason for _, reason in its if reason], [v for v, _ in its]
        tags.add(f'{by}: a figure is {figure[0]}' if not figure[1] else f'a figure is missing: {REASON[figure[1]]}')
        tags |= {name for name, holds in ((f"a missing mark beside a 1, {q['gaps']}", reasons and 1 in values), (f"a missing mark beside a 0 and no 1, {q['gaps']}", reasons and 0 in values and 1 not in values), ('two marks are missing for different reasons', len(set(reasons)) > 1),
                                          ('a 1 beside a 0', 0 in values and 1 in values), ('a village in no list', n == 0), ('a village in three lists or more', n >= 3)) if holds}
    lines = q['lists'] or []
    keys = Counter(key for key, _ in lines)
    for key in keys:
        its = [v for k, v in lines if k == key]
        if len(its) > 1 and key <= q['W']:
            tags |= {name for name, holds in (('two equal lines of a list', its[0] is not None and its[0] == its[1]), ('two lists with the same entries in another order', None not in its and its[0] != its[1] and sorted(map(str, its[0])) == sorted(map(str, its[1]))),
                                              ('two lists that differ only in an entry below 1', None not in its and its[0] != its[1] and [v for v in its[0] if v and v > 0] == [v for v in its[1] if v and v > 0]), ('a list beside a blank', None in its and its != [None, None])) if holds}
    tags |= {name for name, holds in ((f'{by}: no layer of lists', q['lists'] is None), (f'{by}: no layer of data', q['data'] is None), ('a layer of lists without a line', q['lists'] == []), (f'{by}: a layer of data without a line', q['data'] == []), ('no village is asked for', not asked), ('a list of a watershed above W', any(key > q['W'] for key in keys)),
                                      ('data of a key that plays no part', any(key == 500 for key, _ in q['data'] or [])), ('one watershed', q['W'] == 1), ('six watersheds', q['W'] == 6), ('F is 1', q.get('F') == 1), ('F is 1,000', q.get('F') == 1_000), ('the village 10^9 is asked for', 10**9 in asked), ('the limit is 10^14', q['limit'] == A14), ('the limit is -10^14', q['limit'] == -A14),
                                      ('the limit is below 0', q['limit'] < 0), ('a village has the number of a watershed', any(1 <= v <= q['W'] for v in asked)), ('the villages are not asked for in order', q['asked'] != sorted(q['asked']))) if holds}


VILLAGES_CASES = [', '.join(v) for v in product(('villages', 'works'), ('strict', 'skip'), ('open', 'fails'), ('zero', 'missing'))] + [f'{by}, {op}' for by in ('villages', 'works') for op in SIGNS] + [f'{by}: a list is missing: {REASON[i]}' for by in ('villages', 'works') for i in (1, 2, 3, 4)] + \
    [f'{by}: a mark is missing: {REASON[i]}' for by in ('villages', 'works') for i in (1, 2, 3, 4)] + [f'villages: a value is missing: {REASON[i]}' for i in (1, 2, 3, 4)] + [f'works: a number is missing: {REASON[i]}' for i in (1, 2, 3, 4)] + [f'villages: {name}, `{u}`' for name in ('a test is missing beside a 1', 'a test is missing beside a 0 and no 1') for u in ('open', 'fails')] + \
    [f'a figure is missing: {REASON[i]}' for i in REASONS] + [f'{by}: a figure is {v}' for by in ('villages', 'works') for v in (0, 1)] + [f'{name}, {g}' for name in ('a missing mark beside a 1', 'a missing mark beside a 0 and no 1', 'works: a number is missing beside a known one') for g in ('strict', 'skip')] + \
    [f'works: the sum is the limit, {op}' for op in SIGNS] + [f'villages: an amount is the limit, {op}' for op in SIGNS] + [f'{by}: {name}' for by in ('villages', 'works') for name in ('no layer of lists', 'no layer of data', 'a layer of data without a line')] + \
    ['villages, `fails`: a list is missing', 'an empty list', 'a list with an entry below 1', 'a list with the entry M', 'a list with an entry twice', 'villages: two tests are missing for different reasons, and none is 1', 'villages: only a village that is not asked for gives the 1', 'villages: all tests are 0',
     'works: two numbers are missing for different reasons', 'works: no line, `zero`', 'works: no line, `missing`', 'works: a mark without a known list', 'two marks are missing for different reasons', 'a 1 beside a 0', 'a village in no list', 'a village in three lists or more', 'two equal lines of a list',
     'two lists with the same entries in another order', 'two lists that differ only in an entry below 1', 'a list beside a blank', 'a layer of lists without a line', 'no village is asked for', 'a list of a watershed above W', 'data of a key that plays no part', 'one watershed', 'six watersheds', 'F is 1', 'F is 1,000',
     'the village 10^9 is asked for', 'the limit is 10^14', 'the limit is -10^14', 'the limit is below 0', 'a village has the number of a watershed', 'the villages are not asked for in order']


# ================================================ few known of many, and more of everything
# Each function changes a question of its kind, and gives the names of what it has made.

ONE_KNOWN = {4: 'one known of four', 12: 'one known of twelve'}
MANY, YEARS, LARGE = 'more than ten watersheds or villages', '20 years', 'areas that add up to more than 10^14'


def copied(its):
    return json.loads(json.dumps(its))


def lengthened(r, kind, name, rows, count):
    """The rows and more of their kind, `count` in all. A row of years gets as many years as the others have."""
    rows = copied(rows)
    while len(rows) < count:
        for row in MAKE[kind](r, 32 * r.randrange(1, 90) + 1)[name]:
            if kind in ('drought', 'fish'):
                row = [row[0], [r.choice(row[1]) for _ in rows[0][1]]] if rows else row
            elif kind == 'works':
                row = [*row[:3], [r.choice(row[3]) for _ in rows[0][3]]]
            rows.append(copied(row))
    return rows[:count]


def only_one(r, cells, but=()):
    """All cells but one are missing. The one is known."""
    kept = r.choice([i for i, cell in enumerate(cells) if not cell[1]] or [0])
    return [(cell if not cell[1] else known(1)) if i == kept else gone(r, but) for i, cell in enumerate(cells)]


def many_watersheds(r, kind, q):
    tags = set()
    rows = q['watersheds']
    if kind != 'land' and r.random() < .7:
        rows = [[w[0], [copied(r.choice(w[1])) for _ in range(20)]] for w in rows]
        tags.add(YEARS)
    if r.random() < .7 or not tags:
        rows = lengthened(r, kind, 'watersheds', rows, r.randint(11, 14))
        tags.add(MANY)
    if r.random() < .7:
        for w in rows:
            if not w[0][1]:
                w[0] = known(r.choice([A14, A14, A14 - 1, r.randint(A14 // 2, A14)]))
        if sum(w[0][0] or 0 for w in rows) > A14:
            tags.add(LARGE)
    if kind == 'drought' and r.random() < .7:
        q['often'] = q['spell'] = 0
    q['watersheds'] = rows
    return tags


def crowd_land(r, q):
    if r.random() < .5:
        return many_watersheds(r, 'land', q)
    n = r.choice([*ONE_KNOWN])
    rows, but = lengthened(r, 'land', 'watersheds', q['watersheds'], n), (2,) if q['absent'] == 'zero' else ()
    place = r.randrange(3) if q['over'] == 'parts' else 0
    q['gaps'] = 'skip'
    for w in rows:
        w[:3] = (cell if cell[0] else known(r.randint(1, 10**6)) for cell in w[:3])
    if r.random() < .5:
        for w, cell in zip(rows, only_one(r, [w[place] for w in rows])):
            w[place] = cell
    else:
        for i in (r.randrange(3), r.randrange(3, 7), r.randrange(7, 10), r.choice([10, 12, 13])):
            for w, cell in zip(rows, only_one(r, [w[3][i] for w in rows], but)):
                w[3][i] = cell
    q['watersheds'] = rows
    return {ONE_KNOWN[n]}


def crowd_years(kind, columns):
    def crowd(r, q):
        if r.random() < .5:
            return many_watersheds(r, kind, q)
        n = r.choice([*ONE_KNOWN])
        q['gaps'] = 'skip'
        if r.random() < .4:
            rows = lengthened(r, kind, 'watersheds', q['watersheds'], n)
            for w, cell in zip(rows, only_one(r, [w[0] for w in rows])):
                w[0] = cell if cell[1] or cell[0] else known(5)
        else:
            rows = [[w[0], [copied(r.choice(w[1])) for _ in range(n)]] for w in q['watersheds']]
            for w in rows:
                for column in columns:
                    if kind == 'fish':
                        w[1] = [[y[0], y[1], y[2] if y[2][0] else known(1_000)] for y in w[1]]
                    for y, cell in zip(w[1], only_one(r, [y[column] for y in w[1]])):
                        y[column] = cell
        q['watersheds'] = rows
        return {ONE_KNOWN[n]}
    return crowd


def crowd_works(r, q):
    if r.random() < .5:
        q['villages'] = lengthened(r, 'works', 'villages', q['villages'], r.randint(11, 14))
        return {MANY}
    n = r.choice([*ONE_KNOWN])
    q['gaps'] = 'skip'
    for v in q['villages']:
        v[3] = only_one(r, [copied(r.choice(v[3])) for _ in range(n)], (2,) if q['absent'] == 'zero' else ())
    return {ONE_KNOWN[n]}


def crowd_services(r, q):
    if r.random() < .5:
        q['villages'] = lengthened(r, 'services', 'villages', q['villages'], r.randint(11, 14))
        return {MANY}
    q['far'] = q['near'] = 'skip'
    for v in q['villages']:
        v[11:15], v[15:19] = only_one(r, v[11:15]), only_one(r, v[15:19])
    return {ONE_KNOWN[4]}


def crowd_settlements(r, q):
    if r.random() < .5:
        names = r.sample([*SPELLINGS], 13)
        q['records'] = [[r.choice(SPELLINGS[name]), r.choice(['Pond', 'Well', None]), known(r.choice([0, 7, 10**7]))] for name in names for _ in range(r.choice([1, 2, 3]))]
        q['records'] += [['Asha', 'Pond', known(r.randint(1, 10**7))] for _ in range(12)]
        r.shuffle(q['records'])
        return {'more than ten groups', 'more than ten records in a group'}
    n = r.choice([*ONE_KNOWN])
    q['gaps'] = 'skip'
    its = [['Asha', 'Pond', cell] for cell in only_one(r, [known(r.randint(0, 10**7)) for _ in range(n)])]
    q['records'] += its
    if any(named(a) == 'asha' and named(b) == 'pond' for a, b, _ in q['records'][:-n]):
        q['records'] = its
    return {ONE_KNOWN[n]}


def crowd_villages(r, q):
    of_works, tags = q['by'] == 'works', set()
    if r.random() < .5:
        n = r.choice([*ONE_KNOWN])
        q |= {'gaps': 'skip', 'unknown': 'open'}
        if of_works and r.random() < .5:
            q |= {'F': n, 'absent': 'missing', 'lists': [[w, [11, 20 + w]] for w in range(1, q['W'] + 1)], 'asked': [11, 21], 'data': []}
            for w in range(1, q['W'] + 1):
                kept = r.randrange(n)
                q['data'].append([w, [max(0, min(10**6, q['limit'] + r.choice([-1, 0, 1]))) if i == kept else None for i in range(n)]])
            return {ONE_KNOWN[n]}
        limit = q['limit'] = r.choice([100, 5, 7_000])
        w, passes = r.randint(1, n), limit + {'>': 1, '≠': 1, '<': -1}.get(q['op'], 0)
        q |= {'W': n, 'lists': [[v, [11, 100 + v]] for v in range(1, n + 1)], 'asked': [11, 100 + w, 100 + w % n + 1]}
        if of_works:
            q |= {'absent': 'missing', 'data': [[w, [r.choice([passes, 0])] + [0] * (q['F'] - 1)]]}
        else:
            q['data'] = [[100 + w, passes]]
        return {ONE_KNOWN[n]}
    if r.random() < .6:
        q['W'], before = r.randint(11, 14), q['W']
        pool = q['asked'] + [11, 12]
        q['lists'] = [line for line in q['lists'] or [] if line[0] <= before] + [[w, r.sample(pool, min(len(pool), 2))] for w in range(before + 1, q['W'] + 1)]
        if of_works:
            q['data'] = [line for line in q['data'] or [] if line[0] <= before] + [[w, [r.randint(0, 200)] + [0] * (q['F'] - 1)] for w in range(before + 1, q['W'] + 1)]
        tags.add(MANY)
    if of_works:
        q['limit'] = r.choice([-1, -5, -A14])
        q['data'] = q['data'] and [[key, [0] * q['F']] if r.random() < .6 else [key, its] for key, its in q['data']]
        tags.add('works, and the limit is below 0')
    else:
        big, limit = r.choice([10**9 + 1, 2 * 10**9, 10**12]), q['limit'] if abs(q['limit']) < A14 else 5
        q['limit'] = limit
        w = r.randint(1, q['W'])
        q['lists'] = [line for line in q['lists'] or [] if line[0] != w] + [[w, [11, big] if r.random() < .5 else [big, 11]]]
        q['data'] = (q['data'] or []) + [[big, limit + {'>': 1, '≠': 1, '<': -1}.get(q['op'], 0)]]
        q['asked'] = sorted({*q['asked'], 11})
        tags.add('an entry of a list above 10^9 has an amount')
    return tags


CROWD = {'land': crowd_land, 'drought': crowd_years('drought', (0, 2)), 'fish': crowd_years('fish', (0, 1)), 'works': crowd_works, 'services': crowd_services, 'settlements': crowd_settlements, 'villages': crowd_villages}
CROWD_CASES = {'land': [*ONE_KNOWN.values(), MANY, LARGE], 'drought': [*ONE_KNOWN.values(), MANY, YEARS, LARGE], 'fish': [*ONE_KNOWN.values(), MANY, YEARS, LARGE], 'works': [*ONE_KNOWN.values(), MANY], 'services': [ONE_KNOWN[4], MANY],
               'settlements': [*ONE_KNOWN.values(), 'more than ten groups', 'more than ten records in a group'], 'villages': [*ONE_KNOWN.values(), MANY, 'works, and the limit is below 0', 'an entry of a list above 10^9 has an amount']}


# ================================================ what is refused
# A fault is (kind, name, change). The kind is what is paired with the kinds of the next name of refusal.

def put(name, *values):
    def change(r, q):
        q[name] = r.choice(values)
    return change


def word(name):
    return 'word', f'`{name}` is another word', put(name, 'every', 'Skip', '', None, 'none')


def number(name, low, high):
    return [('number', f'`{name}` is below its range', put(name, low - 1)), ('number', f'`{name}` is above its range', put(name, high + 1))]


def limits_of(name):
    def at(change):
        def its(r, q):
            q[name] = [*q[name]]
            change(q[name])
        return its

    def crossed(v):
        v[:2] = [v[1] + 1, v[1]] if v[1] < 10**9 else [10**9, 5]

    return [('number', f'`low` of {name} is -1', at(lambda v: v.__setitem__(0, -1))), ('number', f'`high` of {name} is 10^9 + 1', at(lambda v: v.__setitem__(1, 10**9 + 1))),
            ('low above high', f'`low` of {name} is above `high`', at(crossed)), ('word', f'`top` of {name} is another word', at(lambda v: v.__setitem__(2, 'both')))]


def empty(name):
    return 'none', f'no {name}', put(name, [])


def cell_faults(name, place, low, high):
    """Five faults of a cell. place(r, q) gives a list and an index in it."""
    def to(value):
        def change(r, q):
            its, i = place(r, q)
            its[i] = value(r)
        return change
    return [('below', f'{name} is {low - 1}', to(lambda r: [low - 1, 0])), ('above', f'{name} is {high + 1:,}', to(lambda r: [high + 1, 0])), ('M and 0', f'{name}: M with the reason 0', to(lambda r: [None, 0])),
            ('number and reason', f'{name}: a number with a reason', to(lambda r: [r.choice([low, high]), r.choice(REASONS)])), ('reason', f'{name}: a reason that is none', to(lambda r: [None, r.choice([-1, 6, 6, 7])]))]


def place_in_years(column):
    def place(r, q):
        return r.choice(r.choice(q['watersheds'])[1]), column
    return place


def place_of(name, i):
    return lambda r, q: (r.choice(q[name]), i)


def years_out(count):
    def change(r, q):
        for w in q['watersheds']:
            w[1] = [[[*cell] for cell in r.choice(w[1])] for _ in range(count)]
    return change


def numbers_out(count):
    def change(r, q):
        for v in q['villages']:
            v[3] = [[0, 0] for _ in range(count)]
    return change


def long_text(name, places, short):
    def change(r, q):
        r.choice(q[name])[r.choice(places)] = r.choice(['x' * 1_001, short + ' ' * (1_001 - len(short)), '-' * 1_001, 'a\u0909' * 501])
    return change


def works_length(count):
    def change(r, q):
        if q['by'] != 'works':
            raise IndexError
        q['F'], q['data'] = count, None if q['data'] is None else [[key, [0] * count] for key, _ in q['data']]
    return change


def twice(r, q):
    q['asked'] = q['asked'] or [r.choice([0, 7])]
    q['asked'].insert(r.randrange(len(q['asked']) + 1), r.choice(q['asked']))


def not_asked(v):
    def change(r, q):
        q['asked'].insert(r.randrange(len(q['asked']) + 1), v)
    return change


def key_out(name):
    def change(r, q):
        q[name] = q[name] or []
        field = [1] * q['F'] if name == 'data' and q['by'] == 'works' else [5] if name == 'lists' else 5
        q[name].insert(r.randrange(len(q[name]) + 1), [r.choice([0, 0, -1]), field])
    return change


def value_at(v, works):
    def change(r, q):
        if (q['by'] == 'works') != works:
            raise IndexError
        q['data'] = q['data'] or []
        its = [0] * q['F'] if works else v
        if works and its:
            its[r.randrange(q['F'])] = v
        elif works:
            raise IndexError
        q['data'].append([r.choice([1, 500, 11]), its])
    return change


def number_without_line(r, q):
    q['absent'] = 'zero'
    r.choice(q['watersheds'])[3][r.randrange(14)] = [r.choice([0, 5]), 2]


FAULTS = {
    'land': ([word('gaps'), word('absent'), word('single'), word('over')], [empty('watersheds')],
             cell_faults('an area', place_of('watersheds', 0), 0, A14) + cell_faults('the share of plains', place_of('watersheds', 1), 0, 10**6)[:3] + cell_faults('the share of slopes', place_of('watersheds', 2), 0, 10**6)[:3]
             + cell_faults('a share on the slopes', lambda r, q: (r.choice(q['watersheds'])[3], r.randrange(7)), 0, 10**6) + cell_faults('a share on the plains', lambda r, q: (r.choice(q['watersheds'])[3], r.randrange(7, 14)), 0, 10**6)
             + cell_faults('one crop outside kharif on the plains', lambda r, q: (r.choice(q['watersheds'])[3], 11), 0, 10**6)[:2]
             + [('number and reason', 'a share with a number and no line, `zero`', number_without_line)]),
    'drought': ([word(name) for name in ('gaps', 'unknown', 'edge', 'later', 'among')] + number('weeks', 0, 100) + number('often', 0, 100) + number('spell', 0, A14), [empty('watersheds'), ('none', 'no year', years_out(0)), ('101', '101 years', years_out(101))],
                cell_faults('an area', place_of('watersheds', 0), 0, A14) + cell_faults('moderate', place_in_years(0), 0, 100) + cell_faults('severe', place_in_years(1), 0, 100)[:3] + cell_faults('a spell', place_in_years(2), 0, A14)),
    'fish': ([word(name) for name in ('gaps', 'unknown', 'dry')] + number('crit', 0, 10**9) + [('number', 'd is 0', put('limit', [0, 0], [1, 0])), ('number', 'd is 1,001', put('limit', [30, 1_001])), ('number', 'c is -1', put('limit', [-1, 100])), ('number', 'c is d + 1', put('limit', [101, 100], [2, 1]))],
             [empty('watersheds'), ('none', 'no year', years_out(0)), ('101', '101 years', years_out(101))], cell_faults('an area', place_of('watersheds', 0), 0, A14) + cell_faults('rabi', place_in_years(0), 0, A14)[:3] + cell_faults('zaid', place_in_years(1), 0, A14)[:3] + cell_faults('the whole', place_in_years(2), 0, A14)),
    'works': ([word('gaps'), word('absent')] + limits_of('irrigation') + limits_of('works'), [empty('villages'), ('none', 'no number of works', numbers_out(0)), ('1,001', '1,001 numbers of works', numbers_out(1_001)), ('long', 'a name of 1,001 characters', long_text('villages', [0], 'high'))],
              cell_faults('the index', place_of('villages', 1), 0, 10**6) + cell_faults('organic farming', place_of('villages', 2), 0, 10**6)[:3] + cell_faults('a number of works', lambda r, q: ((its := r.choice(q['villages'])[3]), r.choice(range(len(its)))), 0, 10**6)),
    'services': ([word('far'), word('near')] + number('le', 0, FAR) + number('lh', 0, FAR), [empty('villages'), ('22', '22 distances', lambda r, q: r.choice(q['villages']).pop()), ('24', '24 distances', lambda r, q: r.choice(q['villages']).append([5, 0]))],
                 cell_faults('a distance', lambda r, q: (r.choice(q['villages']), r.randrange(22)), 0, FAR)),
    'settlements': ([word('gaps')], [('long', 'a settlement of 1,001 characters', long_text('records', [0], 'Asha')), ('long', 'a type of 1,001 characters', long_text('records', [1], 'Pond'))], cell_faults('the households', place_of('records', 2), 0, 10**7)),
    'villages': ([word(name) for name in ('by', 'op', 'gaps', 'unknown', 'absent')] + number('limit', -A14, A14) + number('W', 1, 100_000),
                 [('F', 'F is 0', works_length(0)), ('F', 'F is 1,001', works_length(1_001)), ('twice', 'a village is asked for twice', twice)],
                 [('asked', 'the village 0 is asked for', not_asked(0)), ('asked', 'the village 10^9 + 1 is asked for', not_asked(10**9 + 1)), ('key', 'a key of the lists below 1', key_out('lists')), ('key', 'a key of the data below 1', key_out('data')),
                  ('value', 'a number of works is -1', value_at(-1, True)), ('value', 'a number of works is 1,000,001', value_at(10**6 + 1, True)), ('value', 'an amount is -10^14 - 1', value_at(-A14 - 1, False)), ('value', 'an amount is 10^14 + 1', value_at(A14 + 1, False))]),
}
REFUSALS = 'Argument', 'Size', 'Range'
MAKE = {'land': make_land, 'drought': make_drought, 'fish': make_fish, 'works': make_works, 'services': make_services, 'settlements': make_settlements, 'villages': make_villages}
EXPECTED = {'land': expected_land, 'drought': expected_drought, 'fish': expected_fish, 'works': expected_works, 'services': expected_services, 'settlements': expected_settlements, 'villages': expected_villages}
LOOK = {'land': look_land, 'drought': look_drought, 'fish': look_fish, 'works': look_works, 'services': look_services, 'settlements': look_settlements, 'villages': look_villages}
CASES = {'land': LAND_CASES, 'drought': DROUGHT_CASES, 'fish': FISH_CASES, 'works': WORKS_CASES, 'services': SERVICES_CASES, 'settlements': SETTLEMENTS_CASES, 'villages': VILLAGES_CASES}


def spoil(r, kind, turn, changes):
    """A small question with the changes, the later ones on what the earlier ones leave. None when a change finds no place."""
    for _ in range(60):
        q = MAKE[kind](r, turn * 32 + r.randrange(1, 23))
        try:
            for change in changes:
                change(r, q)
            return q
        except IndexError:
            continue


def plans(kind):
    """The faults alone and in pairs of neighbouring names, 20 times each. Each two faults of a pair of kinds come once at least."""
    names, rows = FAULTS[kind], []
    for refusal, faults in zip(REFUSALS, names):
        rows += [(refusal, [f'{refusal}: {name}'], [change]) for _, name, change in faults for _ in range(20)]
    for i in (0, 1):
        kinds = {}
        for a, b in product(names[i], names[i + 1]):
            if spoil(random.Random('a trial'), kind, 1, [a[2], b[2]]):
                kinds.setdefault((a[0], b[0]), []).append((a, b))
        for (first, second), its in kinds.items():
            pair = f'{REFUSALS[i]}, {first}, beside {REFUSALS[i + 1]}, {second}'
            rows += [(REFUSALS[i], [pair, f'{REFUSALS[i]}: {a[1]} / {REFUSALS[i + 1]}: {b[1]}'], [a[2], b[2]]) for a, b in (its[n % len(its)] for n in range(max(20, len(its))))]
    return rows


PLANS = {}


def refused_cases(kind):
    """The names of the faults and of the pairs of kinds, and those of two single faults."""
    rows = PLANS.setdefault(kind, plans(kind))
    return sorted({tags[0] for _, tags, _ in rows}), sorted({tags[1] for _, tags, _ in rows if len(tags) > 1})


# ================================================ all questions

def made(seed, count, kind):
    rows = PLANS.setdefault(kind, plans(kind))
    accepted = refused = 0
    for turn in range(count):
        r = random.Random(f'{seed} {kind} {turn}')
        if (turn + 1) * len(rows) // 2_000 > turn * len(rows) // 2_000:
            name, tags, changes = rows[refused % len(rows)]
            refused += 1
            yield {'question': kind, **spoil(r, kind, turn, changes)}, set(tags), {'refused': name}
            continue
        q = MAKE[kind](r, accepted)
        crowd = CROWD[kind](r, q) if accepted % 5 == 2 else set()
        accepted += 1
        found, seen = EXPECTED[kind](q)
        tags = crowd
        LOOK[kind](tags, q, found, seen)
        yield {'question': kind, **q}, tags, {'answer': found}


def large(seed):
    """(name, question, answer): the largest sizes that are taken, and the first that are not."""
    r = random.Random(f'large {seed}')

    def of(kind, turn, name, count):
        q = MAKE[kind](random.Random(f'large {seed} {kind}'), turn)
        while not q[name]:
            q = MAKE[kind](r, turn)
        years = min(len(w[1]) for w in q[name]) if kind in ('drought', 'fish') else 0
        size = min(len(v[3]) for v in q[name]) if kind == 'works' else 0
        rows = [row for t in range(40) for row in MAKE[kind](r, turn + 32 * t + 1)[name] if (not years or len(row[1]) >= years) and (not size or len(row[3]) >= size)] or q[name]
        rows = [[row[0], row[1][:years]] if years else [*row[:3], row[3][:size]] if size else row for row in rows]
        return {**q, name: [r.choice(rows) for _ in range(count)]}

    for kind, name, most in (('land', 'watersheds', 100_000), ('drought', 'watersheds', 100_000), ('fish', 'watersheds', 100_000), ('works', 'villages', 100_000), ('services', 'villages', 100_000), ('settlements', 'records', 1_000_000)):
        for count in (most, most + 1):
            q = of(kind, 33, name, count)
            if count > most:
                q[name][-1] = [*q[name][-1]]
                q[name][-1][{'works': 1, 'settlements': 2}.get(kind, 0)] = [-1, 0]
            yield f'{kind}: {count:,} {name}' + (', and a number of -1' if count > most else ''), {'question': kind, **q}, {'answer': EXPECTED[kind](q)[0]} if count == most else {'refused': 'Size'}
    for by in ('villages', 'works'):
        n = 100_000
        q = {'by': by, 'gaps': 'skip', 'unknown': 'open', 'absent': 'zero', 'op': '<', 'limit': 100, 'W': n, 'lists': [[w, [10 + w, 11 + w]] for w in range(1, n + 1) if w % 7], 'asked': [*range(10, 211)]}
        q |= {'F': 3, 'data': [[w, [r.randint(0, 60) for _ in range(3)]] for w in range(1, n + 1) if w % 5]} if by == 'works' else {'data': [[v, r.randint(0, 200)] for v in range(10, n + 12) if v % 3]}
        sums = dict((key, sum(v) if by == 'works' else v) for key, v in q['data'])
        marks = []
        for w in range(1, n + 1):
            if by == 'works':
                marks.append([int(sums.get(w, 0) < 100), 0])
            elif w % 7 == 0:
                marks.append([None, 2])
            else:
                its = [sums.get(10 + w), sums.get(11 + w)]
                marks.append([1, 0] if any(v is not None and v < 100 for v in its) else [None, 2] if None in its else [0, 0])
        figures = []
        for v in q['asked']:
            its = [marks[w - 1] for w in (v - 11, v - 10) if w >= 1 and w % 7]
            values = [m for m, _ in its if m is not None]
            figures.append([[max(values), 0] if values else [None, 2 if its else 5], len(values), len(its)])
        values = [figure[0][0] for figure in figures]
        yield f'villages: W is 100,000, {by}', {'question': 'villages', **q}, {'answer': {'villages': figures, 'numbers': [values.count(1), values.count(0), values.count(None)], 'marks': marks, 'without': n // 7}}


def main():
    from report_chains import answer
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    kinds = arguments[2:3] or [*MAKE]
    if kinds == ['large']:
        for name, q, wanted in large(seed):
            got = answer(q)
            if got != wanted:
                sys.exit(f'DIFFERS: {name}')
            print(json.dumps([q, got]) if write else f'agrees   {name}')
        return
    few = 0
    for kind in kinds:
        singles, pairs = refused_cases(kind)
        reached, refused = Counter(), 0
        for q, tags, wanted in made(seed, count, kind):
            got = answer(q)
            if got != wanted:
                sys.exit(f'DIFFERS: {json.dumps(q)[:3000]}\nreport_chains.py {got}\nmade_up.py {wanted}')
            if write:
                print(json.dumps([q, got]))
            reached.update(tags)
            refused += 'refused' in got
        if write:
            continue
        print(f'\n{kind}: {count} questions, {refused} of them refused')
        for name in CASES[kind] + CROWD_CASES[kind] + singles + sorted(set(reached) - set(CASES[kind]) - set(CROWD_CASES[kind]) - set(singles) - set(pairs)):
            listed = name in CASES[kind] + CROWD_CASES[kind] or name in singles
            low = listed and reached[name] * 2_000 < 20 * count
            few += low
            print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if listed else '  (not in the list)'))
        met = sum(name in reached for name in pairs)
        print(f'{met:6}  of {len(pairs)} pairs of two single faults with neighbouring names')
        few += count >= 2_000 and met < len(pairs)
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
