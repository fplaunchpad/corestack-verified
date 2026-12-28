"""The indicators over villages, features and the tehsil: a plain program for
experiments/coverage/report_indicators/rule_2.md, with a function for each section.

Sections 1 and 2 are the same as in rule_1.md, as the words say, and come from rule_1.py.
The form of layers, lines and figures is explained there.
"""
from collections import defaultdict

from rule_1 import (KNOWN, M, NO_ANSWER, NO_LAYER, R, Refused, by_key, cell, check_asked,
                    check_entries, check_lines, check_ranges, check_W, figure, note, one_of,
                    refuse_unless, whole, with_gaps, ANY, MOST_ENTRIES, MOST_LINES)

AREA = (0, 10**13)
HEIGHT = (-1_000_000, 10_000_000)
DISTANCE = (0, 10**8)
ANIMALS = (0, 10**7)
SHARE = (0, 10_000)
MOST_SECTORS = 1_000


# ---------------------------------------------------------------- section 3

def villages(W, w, lists, distances, animals, people, of, over, gaps):
    """Lines of `lists`: key, a list or M. By village, of `distances`: key, a, b, c, o; of
    `animals`: key, l, s; of `people`: key, g."""
    check_asked(W, w)
    refuse_unless(one_of(of, 'all', 'any') and one_of(over, 'first', 'largest')
                  and one_of(gaps, 'strict', 'skip'), 'Argument')
    check_W(W)
    check_lines(lists, distances, animals, people)
    check_entries(lists, MOST_ENTRIES)
    check_ranges(lists, ANY)
    check_ranges(distances, DISTANCE, DISTANCE, DISTANCE, DISTANCE)
    check_ranges(animals, ANIMALS, ANIMALS)
    check_ranges(people, SHARE)

    distances, animals, people = by_key(distances), by_key(animals), by_key(people)
    extreme = max if of == 'all' else min
    questions = {
        'bank': lambda v: figure([cell(distances, v, i) for i in (1, 2, 3)],
                                 lambda a, b, c: extreme(a, b, c)),
        'cooperative': lambda v: cell(distances, v, 4),
        'animals': lambda v: figure([cell(animals, v, 1), cell(animals, v, 2)],
                                    lambda large, small: 3 * large + small),
        'groups': lambda v: cell(people, v, 1)}

    entries, reason = cell(by_key(lists), w, 1)
    if reason != KNOWN:
        note('3: the list is missing')
        return {name: (M, reason, 0, 0) for name in questions}
    asked = []
    for v in entries:
        if v < 1:
            note('3: an entry that is no village')
        elif v in asked:
            note('3: a village twice')
        else:
            asked.append(v)
    if not asked:
        note('3: a list without a village')
        return {name: (M, NO_ANSWER, 0, 0) for name in questions}

    answers = {}
    for name, of_village in questions.items():
        if over == 'first':
            value, reason = of_village(asked[0])
            answers[name] = value, reason, 1 if reason == KNOWN else 0, len(asked)
        else:
            answers[name] = with_gaps([of_village(v) for v in asked], gaps, max)
    return answers


# ---------------------------------------------------------------- section 4

def features(W, S, layer):
    """Lines of `layer`: key, full, sector. Answers for the watersheds 1 to W."""
    refuse_unless(whole(S, 0, MOST_SECTORS), 'Argument')
    check_W(W)
    check_lines(layer)
    for key, full, sector in layer or []:
        refuse_unless(whole(key, 1, None) and one_of(full, 0, 1)
                      and (one_of(sector, M) or whole(sector, 1, S)), 'Range')

    full_lines = [line for line in layer or [] if line[1] == 1]
    if layer is None or (layer and not full_lines):
        note('4: absent')
        note('4: only blank lines', layer is not None)
        missing = M, NO_LAYER
        return {'numbers': [missing] * W, 'flags': [missing] * W, 'sectors': [missing] * S,
                'without': missing}
    note('4: empty, 0 everywhere', not layer)
    note('4: a full and a blank line', len(full_lines) < len(layer))
    numbers = [0] * (W + 1)
    sectors = [0] * (S + 1)
    without = 0
    for key, _, sector in full_lines:
        if key > W:
            note('4: a feature outside the tehsil')
            continue
        numbers[key] += 1
        if sector == M:
            without += 1
        else:
            sectors[sector] += 1
    return {'numbers': [(v, KNOWN) for v in numbers[1:]],
            'flags': [(1 if v >= 1 else 0, KNOWN) for v in numbers[1:]],
            'sectors': [(v, KNOWN) for v in sectors[1:]],
            'without': (without, KNOWN)}


# ---------------------------------------------------------------- section 5

def relief(W, heights, areas, weigh, gaps):
    """Lines of `heights`: key, lo, hi, m. Of `areas`: key, A. Answers for 1 to W. With
    `weigh` = `equal` the areas are not looked at."""
    refuse_unless(one_of(weigh, 'equal', 'area') and one_of(gaps, 'strict', 'skip'), 'Argument')
    check_W(W)
    check_lines(heights)
    if weigh == 'area':
        check_lines(areas)
    check_ranges(heights, HEIGHT, HEIGHT, HEIGHT)
    if weigh == 'area':
        check_ranges(areas, AREA)

    heights = by_key(heights)
    everyone = range(1, W + 1)
    means = [cell(heights, w, 3) for w in everyone]
    if weigh == 'area':
        areas = by_key(areas)
        places = [figure([m, cell(areas, w, 1)], lambda m, A: (m, A))
                  for w, m in zip(everyone, means)]
    else:
        places = [(m if reason != KNOWN else (m, 1), reason) for m, reason in means]

    def quotient(known):
        """B and D, or None when D is 0."""
        D = sum(weight for _, weight in known)
        note('5: all areas are 0', D == 0)
        return None if D == 0 else (sum(m * weight for m, weight in known), D)

    exact, reason, k, n = with_gaps(places, gaps, quotient)

    def climb(hi, lo):
        note('5: highest below lowest', hi < lo)
        note('5: highest equal to lowest', hi == lo)
        return None if hi < lo else hi - lo

    def relative(own):
        if own[1] != KNOWN:
            return own
        if reason != KNOWN:
            note('5: own height known, but not that of the tehsil')
            return M, reason
        B, D = exact
        return R(own[0] * D - B, D), KNOWN

    note('5: the mean of the tehsil is 0', reason == KNOWN and exact[0] == 0)
    return {'relief': [figure([cell(heights, w, 2), cell(heights, w, 1)], climb) for w in everyone],
            'mean': (R(*exact) if reason == KNOWN else M, reason, k, n),
            'relative': [relative(m) for m in means]}


# ---------------------------------------------------------------- section 6

def panchayats(ours, source):
    """`ours`: a list of villages. `source`: a list of (village, GP)."""
    refuse_unless(len(ours) <= MOST_LINES and len(source) <= MOST_LINES, 'Size')
    note('6: a number below 1 that is not M', any(v < 1 and v != M for v in ours))
    note('6: one of ours twice', len(set(ours)) < len(ours))
    mine = {v for v in ours if v >= 1}
    pairs = {(v, gp) for v, gp in source if v >= 1 and gp >= 1}
    note('6: a village of the source without a number', any(v < 1 for v, _ in source))
    note('6: a village of the source without a GP', any(v in mine and gp < 1 for v, gp in source))
    note('6: a pair twice', len(set(source)) < len(source))

    known = {(v, gp) for v, gp in pairs if v in mine}
    our_gps = {gp for _, gp in known}
    added = {(v, gp) for v, gp in pairs if v not in mine and gp in our_gps}
    without = mine - {v for v, _ in known}
    note('6: a GP that has none of ours', any(gp not in our_gps for _, gp in pairs))

    lines = ([(1, v, gp) for v, gp in known] + [(2, v, gp) for v, gp in added]
             + [(3, v, M) for v in without])
    lines.sort(key=lambda line: (line[2] == M, line[2], line[1]))

    gps = defaultdict(set)
    for v, gp in known:
        gps[v].add(gp)
    return {'lines': lines, 'missing': sum(1 for v in ours if v < 1),
            'two or more': sum(1 for own in gps.values() if len(own) >= 2)}
