"""Made-up questions for image_labels.py, and what they reach.

    python made_up.py [SEED [COUNT [KIND]]]
    python made_up.py SEED COUNT KIND --write

Makes COUNT (default 2,000) questions of each kind and prints how often each case occurs. It
ends with an error when a case of the list occurs less than 20 times in 2,000 questions, or
when a refusal is not the one that was built in. With --write it prints instead one line of
JSON for each question, with its answer. A question depends only on the seed, its kind and its
number.

A part of the questions is built to be refused, for one fault or for two at once. The others
are drawn so that ends and ties are common. `look_at_...` says which cases a question and its
answer are, and does so from the words, apart from image_labels.py.
"""
import json
import random
import sys
from collections import Counter
from itertools import combinations, product

import image_labels as il

M = None
TOP = 10**12
GAPS = ('no', 'skip', 'sure', 'all')


def draw(r, low, high, often=()):
    """A number of a range: an end, a number that is often of interest, or any."""
    kind = r.random()
    if kind < 0.1:
        return low
    if kind < 0.2:
        return high
    return r.choice(often) if often and kind < 0.8 else r.randint(low, high)


def ends(tags, name, v, low, high):
    if v == low:
        tags.add(f'{name} is {low:,}')
    if v == high:
        tags.add(f'{name} is {high:,}')


def both_ends(name, low, high):
    return [f'{name} is {low:,}', f'{name} is {high:,}']


def said(v):
    return 'M' if v is None else str(v)


def put(**arguments):
    return lambda r, q: q.update(arguments)


def beyond_ends(refusal, name, low, high):
    return [(refusal, f'{name} {v:,}', put(**{name: v})) for v in (low - 1, high + 1)]


def put_in(name, v, otherwise=0):
    """One entry of a list gets the value v. A list without an entry gets one."""
    def change(r, q):
        entries = q[name] = list(q[name]) or [otherwise]
        entries[r.randrange(len(entries))] = v
    return change


# ------------------------------------------------ a vote from a figure

def make_vote(r, turn):
    ranges = []
    for _ in range((1, 1, 2, 3, 20)[turn % 5]):
        low = draw(r, -TOP, TOP, (0, 1, 6, 13, 51, -16_000_001))
        ranges.append((low, r.choice([low, min(TOP, low + 1), min(TOP, low + 8), min(TOP, low + 41), TOP, r.randint(low, TOP)])))
    if len(ranges) > 3 or r.random() < 0.3:              # many short ones
        ranges = [(low, min(TOP, low + r.choice([0, 1, 5]))) for low, _ in ranges]
    low, high = r.choice(ranges)
    v = r.choice([low, high, low - 1, high + 1, low - 1, high + 1, (low + high) // 2, r.randint(-TOP, TOP), M, 0, -TOP, TOP])
    return {'v': v if v is None else max(-TOP, min(TOP, v)), 'ranges': ranges}


def look_at_vote(tags, q, got):
    v, ranges = q['v'], q['ranges']
    tags.add(f'the vote is {said(got["vote"])}')
    ends(tags, 'v', v, -TOP, TOP)
    ends(tags, 'the number of ranges', len(ranges), 1, 20)
    for low, high in ranges:
        ends(tags, 'from', low, -TOP, TOP)
        ends(tags, 'to', high, -TOP, TOP)
        if low == high:
            tags.add('from is to')
        for there, name in ((v == low, 'v is from'), (v == high, 'v is to')):
            if there:
                tags.add(name)
        if v is not None and got['vote'] == 0:
            for there, name in ((v == low - 1, 'v is one below from, the vote is 0'), (v == high + 1, 'v is one above to, the vote is 0')):
                if there:
                    tags.add(name)
    if v is None:
        return
    inside = [low <= v <= high for low, high in ranges]
    if sum(inside) > 1:
        tags.add('v is in two ranges')
    if len(inside) > 1 and sum(inside) == 1:
        tags.add('v is in the first range only' if inside[0] else 'v is in the last range only' if inside[-1] else 'v is in a middle range only')
    if not any(inside) and min(low for low, _ in ranges) < v < max(high for _, high in ranges):
        tags.add('v is between two ranges')


VOTE_CASES = [
    'the vote is 0', 'the vote is 1', 'the vote is M', *both_ends('v', -TOP, TOP), *both_ends('the number of ranges', 1, 20), *both_ends('from', -TOP, TOP),
    *both_ends('to', -TOP, TOP), 'from is to', 'v is from', 'v is to', 'v is one below from, the vote is 0', 'v is one above to, the vote is 0',
    'v is in two ranges', 'v is in the first range only', 'v is in the last range only', 'v is in a middle range only', 'v is between two ranges']


def put_range(low, high):
    return put_in('ranges', (low, high))


VOTE_FAULTS = [
    ('Size', 'no range', put(ranges=[])), ('Size', '21 ranges', put(ranges=[(1, 2)] * 21)), ('Range', 'from -10^12 - 1', put_range(-TOP - 1, 0)),
    ('Range', 'to 10^12 + 1', put_range(0, TOP + 1)), ('Range', 'from and to 10^12 + 1', put_range(TOP + 1, TOP + 1)),
    ('Range', 'from and to -10^12 - 1', put_range(-TOP - 1, -TOP - 1)), ('Range', 'from is to + 1', put_range(5, 4)), *beyond_ends('Value', 'v', -TOP, TOP)]


# ------------------------------------------------ votes counted

def make_votes(r, turn):
    gap = GAPS[turn % 4]
    n = (0, 1, 2, 3, 3, 4, 4, 4, 5, 6, 8, 100)[turn // 4 % 12]
    votes = r.choices([1, 0, M], r.choice([(1, 1, 1), (3, 1, 1), (2, 1, 0), (1, 2, 1), (0, 0, 1), (4, 0, 1), (0, 1, 1)]), k=n)
    yes, missing = votes.count(1), votes.count(M)
    near = [max(1, min(100, need)) for need in (yes, yes + 1, yes + missing, yes + missing + 1)]
    kind = r.random()
    if kind < 0.5:                                       # the same need for every number of votes
        needs = [r.choice(near)] * n
    elif kind < 0.8:                                     # more votes, more yes
        needs = [max(1, min(100, r.choice(near) - (n - c) // 2)) for c in range(1, n + 1)]
    else:
        needs = [draw(r, 1, 100, near) for _ in range(n)]
    return {'votes': votes, 'needs': needs, 'gap': gap}


def by_the_words(yes, no, missing, need_of, gap):
    """Answer and reason, with the missing votes tried out as yes and as no for `sure`."""
    n = yes + no + missing
    if n == 0:
        return M, 1
    if gap == 'skip':
        return (M, 2) if yes + no == 0 else (int(yes >= need_of(yes + no)), 0)
    if gap == 'all' and missing:
        return M, 3
    results = {int(more >= need_of(n)) for more in (range(yes, yes + missing + 1) if gap == 'sure' else (yes,))}
    return (results.pop(), 0) if len(results) == 1 else (M, 4)


def look_at_votes(tags, q, got):
    votes, needs, gap = q['votes'], q['needs'], q['gap']
    n, yes, no, missing, need = len(votes), got['yes'], got['no'], got['missing'], got['need']
    if (got['answer'], got['reason']) != by_the_words(yes, no, missing, lambda c: needs[c - 1], gap):
        sys.exit(f'the count of the words is another one: {q} {got}')
    ends(tags, 'the number of votes', n, 0, 100)
    if n == 1:
        tags.add('the number of votes is 1')
    for v in set(needs):
        ends(tags, 'an entry of `needs`', v, 1, 100)
    tags.add(f'`{gap}`, ' + (f'the answer is {got["answer"]}' if got['reason'] == 0 else f'reason {got["reason"]}'))
    if not n:
        return
    tags.add(f'`{gap}`, ' + ('no vote is missing' if not missing else 'all votes are missing' if missing == n else 'some votes are missing'))
    if need is None:
        return
    if need > n:
        tags.add('the need is above the number of votes')
    if got['reason'] == 0:
        for there, name in ((yes == need, 'as many yes as needed'), (yes == need - 1, 'one yes too few')):
            if there:
                tags.add(f'`{gap}`, {name}')
    if gap == 'sure' and missing:
        for there, name in ((yes == need, 'needed without the missing'), (yes == need - 1, 'one short, and one is missing or more'),
                            (yes + missing == need, 'needed with all the missing'), (yes + missing == need - 1, 'one short with all the missing')):
            if there:
                tags.add(f'`sure`, votes missing, as many yes as {name}' if name.startswith('needed') else f'`sure`, votes missing, {name}')
    if gap == 'skip' and missing:
        if needs[yes + no - 1] != needs[n - 1]:
            tags.add('`skip`, another need than for all votes')
        if int(yes >= needs[n - 1]) != got['answer']:
            tags.add('`skip`, another answer than with the need for all votes')
    if gap != 'no' and missing and got['answer'] != by_the_words(yes, no, missing, lambda c: needs[c - 1], 'no')[0]:
        tags.add(f'`{gap}`, another answer than with `no`')


VOTES_CASES = [
    *both_ends('the number of votes', 0, 100), 'the number of votes is 1', *both_ends('an entry of `needs`', 1, 100),
    *[f'`{gap}`, {what}' for gap in GAPS for what in ('the answer is 0', 'the answer is 1', 'reason 1', 'no vote is missing', 'some votes are missing',
                                                     'all votes are missing', 'as many yes as needed', 'one yes too few')],
    '`skip`, reason 2', '`all`, reason 3', '`sure`, reason 4', 'the need is above the number of votes',
    *[f'`sure`, votes missing, {what}' for what in ('as many yes as needed without the missing', 'one short, and one is missing or more',
                                                    'as many yes as needed with all the missing', 'one short with all the missing')],
    '`skip`, another need than for all votes', '`skip`, another answer than with the need for all votes',
    *[f'`{gap}`, another answer than with `no`' for gap in GAPS[1:]]]


def other_length(more):
    def change(r, q):
        q['votes'] = q['votes'] or [1]
        q['needs'] = [2] * (len(q['votes']) + more)
    return change


def a_vote(v):
    """Keeps the length of `needs` as it is, or as wrong as it is."""
    def change(r, q):
        if not q['votes']:
            q.update(votes=[1], needs=[*q['needs'], 1])
        put_in('votes', v)(r, q)
    return change


def a_need(v):
    def change(r, q):
        if not q['needs']:
            q.update(needs=[1], votes=[*q['votes'], 1])
        put_in('needs', v)(r, q)
    return change


VOTES_FAULTS = [
    ('Size', '101 votes', put(votes=[1] * 101, needs=[3] * 101)), ('Size', 'one need too many', other_length(1)), ('Size', 'one need too few', other_length(-1)),
    ('Need', 'a need 0', a_need(0)), ('Need', 'a need 101', a_need(101)), ('Vote', 'a vote 2', a_vote(2)), ('Vote', 'a vote -1', a_vote(-1))]


# ------------------------------------------------ a label by steps

TESTS = ('below', 'most', 'above', 'least', 'equal')
ENTRIES = [                       # starts, figures that are near the limits, and the steps of section 6
    ((5, 6, 7, M), ((29_999_999, 30_000_000, 10_000_000), (149_999, 150_000, 299_999, 300_000)),
     [([5], 1, 'least', 30_000_000, 6, 'stay'), ([5], 2, 'below', 150_000, 7, 'stay'), ([6], 2, 'below', 300_000, 7, 'stay')]),
    ((0,), ((6, 6, 6, 5, 7), (250_000, 250_001, -7), (500_000, 500_001, 9)),
     [([0], 1, 'equal', 6, 1, 'drop'), ([1], 2, 'above', 250_000, 0, 'stay'), ([1], 3, 'above', 500_000, 0, 'stay')]),
    ((0,), ((6, 7, 8),), [([0], 1, 'equal', 7, 7, 'drop')]), ((8, 9, 12, M), ((4, 5, 6),), [([8], 1, 'equal', 5, 12, 'stay')]),
    ((0, 2, 3, 4, M), ((149_999, 150_000),), [([2, 3, 4], 1, 'below', 150_000, 0, 'stay')])]


def make_steps(r, turn):
    if turn % 6 == 0:
        starts, near, steps = r.choice(ENTRIES)
        return {'start': r.choice(starts), 'figures': [r.choice([*v, *v, M]) for v in near], 'steps': steps}
    labels = r.choice([(0, 1), (5, 6, 7), (0, 255), (0, 2, 3, 4), (8, 12)])
    gaps = r.choice([0, 0, 0.2, 0.5])
    figures = [M if r.random() < gaps else draw(r, -TOP, TOP, (-1, 0, 1, 5, 150_000)) for _ in range(r.choice([1, 2, 3, 4]))]
    count = r.choice([1, 1, 2, 3, 3, 4, 6])
    if turn % 50 == 1:
        figures = [r.choice([M, 0, 1, 2]) for _ in range(100)]
    if turn % 50 in (1, 2):
        count = 100
    if turn % 50 == 3:
        return {'start': r.choice([M, 0, 255, 9]), 'figures': [], 'steps': []}
    if turn % 50 == 4:                                   # the largest and the smallest distance
        v = r.choice([-TOP, TOP])
        return {'start': 5, 'figures': [v], 'steps': [([5], 1, r.choice(TESTS), -v, 7, 'stay')]}
    steps = []
    for number in range(count):
        place = r.randint(1, len(figures)) if number else len(figures)
        v = figures[place - 1]
        limit = 0 if v is None else max(-TOP, min(TOP, v + r.choice([-1, 0, 0, 1, 1000])))
        among = r.choice([[r.choice(labels)], [r.choice(labels)], r.sample(labels, 2), list(labels), [*labels, r.choice(labels)]])
        if r.random() < 0.06:
            among = r.sample(range(256), 256)
        steps.append((among, place, r.choice(TESTS), draw(r, -TOP, TOP, (limit,)), r.choice(labels), r.choice(['stay', 'stay', 'drop'])))
    return {'start': r.choice([*labels, *labels, *labels, *labels, M]), 'figures': figures, 'steps': steps}


HOLDS = {'below': (-1,), 'most': (-1, 0), 'above': (1,), 'least': (0, 1), 'equal': (0,)}


def look_at_steps(tags, q, got):
    figures, steps, states = q['figures'], q['steps'], got['states']
    ends(tags, 'the number of figures', len(figures), 0, 100)
    ends(tags, 'the number of steps', len(steps), 0, 100)
    ends(tags, 'start', q['start'], 0, 255)
    if q['start'] is None:
        tags.add('start is M')
    for v in figures:
        ends(tags, 'a figure', v, -TOP, TOP)
    tags.add('the label is ' + ('M' if got['label'] is None else 'start' if got['label'] == q['start'] else 'another one'))
    tags.add('last is ' + ('0' if not got['last'] else 'the last step' if got['last'] == len(steps) else 'an earlier step'))
    if got['last'] and states[got['last'] - 1] == 4:
        tags.add('last is a step that drops')
    label, changed = q['start'], set()                   # the labels that steps have given so far
    if len({place for _, place, *_ in steps}) < len(steps) <= 6:
        tags.add('two steps ask the same figure')
    for number, ((among, place, test, limit, to, gap), state, distance) in enumerate(zip(steps, states, got['distances'])):
        v = figures[place - 1]
        tags.add(f'state {state}')
        ends(tags, 'the length of `among`', len(among), 1, 256)
        if len(set(among)) < len(among):
            tags.add('a label twice in `among`')
        ends(tags, 'a limit', limit, -TOP, TOP)
        ends(tags, '`to`', to, 0, 255)
        ends(tags, 'the place of a figure', place, 1, 100)
        if state == 5 and number and states[number - 1] == 4:
            tags.add('state 5 after a step that drops')
        if state == 0:
            if v is None:
                tags.add('state 0 with a missing figure, `' + gap + '`')
            elif (v > limit) - (v < limit) in HOLDS[test]:
                tags.add('state 0 though the test holds')
            if number and states[number - 1] == 2:
                tags.add('state 0 after a step that acted')
        if state in (1, 2):
            side = (v > limit) - (v < limit)
            if (state == 2) != (side in HOLDS[test]):
                sys.exit(f'the test of the words is another one: {q} {got}')
            tags.add(f'`{test}`, the figure is ' + ('one ' if abs(v - limit) == 1 else 'far ' if side else '') + ('below' if side < 0 else 'at' if side == 0 else 'above') + ' the limit')
            ends(tags, 'the distance', distance, -2 * TOP, 2 * TOP)
            if label in changed:
                tags.add('a step asks a label that an earlier step gave')
        if state == 2:
            tags.add('acted, to ' + ('the same label' if to == label else 'another label'))
            changed.add(to)
            label = to
        if state == 4:
            label = M


STEPS_CASES = [
    *both_ends('the number of figures', 0, 100), *both_ends('the number of steps', 0, 100), *both_ends('start', 0, 255), 'start is M', *both_ends('a figure', -TOP, TOP),
    'the label is M', 'the label is start', 'the label is another one', 'last is 0', 'last is an earlier step', 'last is the last step', 'last is a step that drops',
    'two steps ask the same figure', *[f'state {n}' for n in range(6)], *both_ends('the length of `among`', 1, 256), 'a label twice in `among`',
    *both_ends('a limit', -TOP, TOP), *both_ends('`to`', 0, 255), *both_ends('the place of a figure', 1, 100), 'state 5 after a step that drops',
    'state 0 with a missing figure, `stay`', 'state 0 with a missing figure, `drop`', 'state 0 though the test holds', 'state 0 after a step that acted',
    *[f'`{test}`, the figure is {where} the limit' for test in TESTS for where in ('far below', 'one below', 'at', 'one above', 'far above')],
    *both_ends('the distance', -2 * TOP, 2 * TOP), 'a step asks a label that an earlier step gave', 'acted, to the same label', 'acted, to another label']


def spoil_step(place, v):
    """One part of one step. The place 'beyond' is one more than there are figures."""
    def change(r, q):
        steps = q['steps'] = list(q['steps']) or [([5], 1, 'equal', 1, 6, 'stay')]
        k = r.randrange(len(steps))
        parts = list(steps[k])
        parts[place] = len(q['figures']) + 1 if v == 'beyond' else [*parts[0][:-1], v] if place == 0 and isinstance(v, int) else v
        steps[k] = tuple(parts)
    return change


STEPS_FAULTS = [
    ('Size', '101 figures', put(figures=[1] * 101)), ('Size', '101 steps', put(steps=[([5], 1, 'equal', 1, 6, 'stay')] * 101)), *beyond_ends('Label', 'start', 0, 255),
    *[('Figure', f'a figure {v:,}', put_in('figures', v)) for v in (-TOP - 1, TOP + 1)], ('Step', '`among` without a label', spoil_step(0, [])),
    ('Step', '`among` with 257', spoil_step(0, [*range(256), 7])), *[('Step', f'a label {v} in `among`', spoil_step(0, v)) for v in (-1, 256)],
    *[('Step', f'`to` {v}', spoil_step(4, v)) for v in (-1, 256)], ('Step', 'the place 0', spoil_step(1, 0)), ('Step', 'a place beyond the figures', spoil_step(1, 'beyond')),
    ('Step', 'a step and no figure', put(figures=[], steps=[([5], 1, 'equal', 1, 6, 'stay')])), *[('Step', f'a limit {v:,}', spoil_step(3, v)) for v in (-TOP - 1, TOP + 1)]]


# ------------------------------------------------ the nearest centre

FAR = 1_000_000


def make_centre(r, turn):
    n, many = r.choice([1, 2, 3, 3, 4, 5]), r.choice([0, 1, 1, 2, 3, 4, 5, 8])
    big = turn % 40 == 0
    if big:
        n, many = (1_000, 1_000) if turn % 80 == 0 else (2, 1_000)
    pool = r.choice([(-1, 0, 1), (0, 1), range(-5, 6), (-FAR, FAR), range(-FAR, FAR + 1)]) if not big else (-1, 0, 1)
    gaps = r.choice([0, 0, 0.2, 0.5]) if not big else 0.01
    series = [M if r.random() < gaps else r.choice(pool) for _ in range(n)]
    classes = r.choice([(8, 9, 10), (8, 9), (0, 255), (8, 12), (7,)])
    holes = r.choice([0, 0, 0.2, 0.3]) if not big else 0
    rows = [[M if r.random() < holes else r.choice(pool) for _ in range(n)] for _ in range(min(many, 9))]
    if rows and r.random() < 0.3:                        # the series itself, and doubles
        rows[r.randrange(len(rows))] = [r.choice(pool) if v is None else v for v in series]
        rows[r.randrange(len(rows))] = r.choice(rows)
    if turn % 40 == 1:                                   # as far away as can be
        n, many, series, rows = 1_000, 1, [FAR] * 1_000, [[-FAR] * 1_000]
    if turn % 40 == 2:                                   # two classes tied for the next
        n, many, series, classes = 1, 6, [0], (9, 8, 10)
        rows = [[r.choice([-1, 1])] for _ in range(6)]
        rows[r.randrange(6)] = [0]
    centres = [(r.choice(classes), r.choice(rows) if many > 9 else rows[k]) for k in range(many)]
    leave = [] if turn % 40 == 2 else r.choice([[], [], [12], [8], [r.choice(classes)], [8, 8], [9, 200]])
    if r.random() < 0.05:
        leave = r.choice([[*range(256)], [200] * 256])
    k = sum(v is not None for v in series)
    least = max(1, min(n, r.choice([n, 1, k, k, k + 1])))
    return {'series': series, 'centres': centres, 'leave': leave, 'least': least}


def look_at_centre(tags, q, got):
    series, centres, leave, least = q['series'], q['centres'], q['leave'], q['least']
    n = len(series)
    ends(tags, 'the number of dates', n, 1, 1_000)
    ends(tags, 'the number of centres', len(centres), 0, 1_000)
    ends(tags, 'the length of `leave`', len(leave), 0, 256)
    if len(set(leave)) < len(leave):
        tags.add('a class twice in `leave`')
    if leave and not {c for c, _ in centres} & {*leave}:
        tags.add('`leave` has no class of a centre')
    for c, _ in centres:
        ends(tags, 'the class of a centre', c, 0, 255)
    for v in series:
        ends(tags, 'a number of the series', v, -FAR, FAR)
    for v in {v for _, numbers in centres[:9] for v in numbers}:
        ends(tags, 'a number of a centre', v, -FAR, FAR)
    tags.add('least is ' + ('1, and n is 1' if n == 1 else '1' if least == 1 else 'n' if least == n else 'between'))
    there = [(v, i) for i, v in enumerate(series) if v is not None]
    tags.add('known dates: ' + ('none' if not there else 'all' if len(there) == n else 'some'))
    if len(there) == least and least < n:
        tags.add('exactly `least` dates are known')
    if len(there) == least - 1:
        tags.add('one known date too few')
    tags.add(f'reason {got["reason"]}')
    if got['reason'] == 1:
        return
    distances = []                                       # M for a centre that is not in use
    for c, numbers in centres:
        if len(there) < n and c not in leave and any(numbers[i] is None for i in range(n) if series[i] is None):
            tags.add('a centre is missing on a date that is not in use')
        distances.append(M if any(numbers[i] is None for _, i in there) else sum((numbers[i] - v)**2 for v, i in there))
    in_use = [d if c not in leave else M for d, (c, _) in zip(distances, centres)]
    if got['reason'] == 2:
        tags.add('reason 2, ' + ('no centre' if not centres else 'all are left out' if all(c in leave for c, _ in centres) else 'all others are missing on a date in use'))
        return
    if M in [d for d, (c, _) in zip(distances, centres) if c not in leave]:
        tags.add('a centre is missing on a date in use, another is not')
    if any(d is not None and d < got['D'] for d in distances):
        tags.add('a centre that is left out is nearer')
    of_class = [(d, c) for d, (c, _) in zip(in_use, centres) if d is not None]
    first = [d for d, _ in of_class].count(got['D'])
    if min(of_class)[0] != got['D'] or in_use.index(got['D']) + 1 != got['place'] or centres[got['place'] - 1][0] != got['class']:
        sys.exit(f'the nearest by the words is another one: {q} {got}')
    tied = {c for d, c in of_class if d == got['D']}
    if first > 1:
        tags.add('a tie of ' + ('one class' if len(tied) == 1 else 'two classes or more'))
        if got['class'] != min(tied):
            tags.add('a tie, and the first in the list is not the lowest class')
    tags.add('the place is ' + ('1' if got['place'] == 1 else 'later'))
    if any(d is None for d in in_use[:got['place'] - 1]):
        tags.add('a centre before it in the list is not in use')
    ends(tags, 'D', got['D'], 0, 4 * 10**15)
    others = [(d, c) for d, c in of_class if c != got['class']]
    if not others:
        tags.add('no next, ' + ('one centre in use' if len(of_class) == 1 else 'several of one class'))
        return
    nearest = min(others)[0]
    if got['next D'] != nearest or got['next class'] != next(c for d, c in others if d == nearest):
        sys.exit(f'the next by the words is another one: {q} {got}')
    tags.add('the next is ' + ('as near' if nearest == got['D'] else 'farther'))
    if len({c for d, c in others if d == nearest}) > 1:
        tags.add('a tie of two classes for the next')
    if sorted(d for d, _ in of_class)[1] < nearest:
        tags.add('a second centre of the class is nearer than the next')


CENTRE_CASES = [
    *both_ends('the number of dates', 1, 1_000), *both_ends('the number of centres', 0, 1_000), *both_ends('the length of `leave`', 0, 256), 'a class twice in `leave`',
    '`leave` has no class of a centre', *both_ends('the class of a centre', 0, 255), *both_ends('a number of the series', -FAR, FAR), *both_ends('a number of a centre', -FAR, FAR),
    'least is 1, and n is 1', 'least is 1', 'least is between', 'least is n', 'known dates: none', 'known dates: some', 'known dates: all', 'exactly `least` dates are known',
    'one known date too few', 'reason 0', 'reason 1', 'reason 2', 'reason 2, no centre', 'reason 2, all are left out', 'reason 2, all others are missing on a date in use',
    'a centre is missing on a date that is not in use', 'a centre is missing on a date in use, another is not', 'a centre that is left out is nearer',
    'a tie of one class', 'a tie of two classes or more', 'a tie, and the first in the list is not the lowest class', 'the place is 1', 'the place is later',
    'a centre before it in the list is not in use', *both_ends('D', 0, 4 * 10**15), 'no next, one centre in use', 'no next, several of one class', 'the next is as near',
    'the next is farther', 'a tie of two classes for the next', 'a second centre of the class is nearer than the next']


def no_date(r, q):
    q.update(series=[], centres=[(c, []) for c, _ in q['centres']])


def dates_too_many(r, q):
    q.update(series=[1] * 1_001, centres=[(c, [0] * 1_001) for c, _ in q['centres'][:3]])


def centres_too_many(r, q):
    q['centres'] = [(8, [0] * len(q['series']))] * 1_001


def spoil_centre(c=M, v=M):
    def change(r, q):
        centres = q['centres'] = list(q['centres']) or [(8, [0] * len(q['series']))]
        k = r.randrange(len(centres))
        its, numbers = centres[k]
        if v is not None:
            numbers = list(numbers)
            numbers[r.randrange(len(numbers))] = v
        centres[k] = (its if c is None else c, numbers)
    return change


CENTRE_FAULTS = [
    ('Size', 'no date', no_date), ('Size', '1,001 dates', dates_too_many), ('Size', '1,001 centres', centres_too_many), ('Size', '`leave` with 257', put(leave=[*range(256), 7])),
    *[('Class', f'a centre of class {c}', spoil_centre(c=c)) for c in (-1, 256)], *[('Class', f'a class {c} in `leave`', put_in('leave', c)) for c in (-1, 256)],
    *[('Value', f'a number {v:,} in the series', put_in('series', v)) for v in (-FAR - 1, FAR + 1)], *[('Value', f'a number {v:,} in a centre', spoil_centre(v=v)) for v in (-FAR - 1, FAR + 1)],
    ('Least', 'least 0', put(least=0)), ('Least', 'least is n + 1', lambda r, q: q.update(least=len(q['series']) + 1))]


# ------------------------------------------------ water of a year

SEASONS = [*product((1, 0, M), repeat=3)]


def make_water(r, turn):
    wanted = SEASONS[turn % 27]
    gap, dry = GAPS[turn // 27 % 4], ('drop', 'stay')[turn // 108 % 2]
    if M in wanted and gap == 'no':                      # with `no` a season always has an answer
        gap = r.choice(GAPS[1:])

    def season(answer, need):
        """Four votes that give this answer, by trying."""
        while True:
            votes = r.choices([1, 0, M], r.choice([(1, 1, 1), (2, 1, 0), (0, 0, 1), (1, 1, 0), (3, 1, 2)]), k=4)
            if by_the_words(votes.count(1), votes.count(0), votes.count(M), lambda c: need, gap)[0] == answer:
                return votes

    kharif, rabi, zaid = (season(v, need) for v, need in zip(wanted, (3, 2, 2)))
    return {'radar': kharif, 'wet': rabi + zaid, 'index': r.choice([M, 149_999, 150_000, 150_001, 200_000, -900_000, draw(r, -TOP, TOP), r.choice([-TOP, TOP])]), 'gap': gap, 'dry': dry}


def look_at_water(tags, q, got):
    index, states = q['index'], got['states']
    tags.add('the seasons are ' + ' '.join(said(v) for v in got['seasons']))
    for name, votes, v, need in (('kharif', q['radar'], got['seasons'][0], 3), ('rabi', q['wet'][:4], got['seasons'][1], 2), ('zaid', q['wet'][4:], got['seasons'][2], 2)):
        yes, no, missing = (votes.count(u) for u in (1, 0, M))
        if v != by_the_words(yes, no, missing, lambda c: need, q['gap'])[0]:
            sys.exit(f'{name} by the words is another one: {q} {got}')
        if yes in (need - 1, need):
            tags.add(f'{name} with {yes} yes')
        if missing:
            tags.add(f'{name}, votes missing, `{q["gap"]}`')
    tags.add(f'the label is {said(got["label"])}')
    tags.add(f'last is {got["last"]}')
    for number, state in enumerate(states, 1):
        tags.add(f'step {number}, state {state}')
    tags.add(f'`{q["dry"]}`, kharif is {said(got["seasons"][0])}')
    ends(tags, 'the index', index, -TOP, TOP)
    for v in (149_999, 150_000, 150_001, M):
        if index == v:
            tags.add(f'the index is {said(v)}, the label before is ' + ('M' if states[3] == 5 else '0' if states[3] == 0 else '2 to 4'))


WATER_CASES = [
    *['the seasons are ' + ' '.join(said(v) for v in seasons) for seasons in SEASONS], 'kharif with 2 yes', 'kharif with 3 yes', 'rabi with 1 yes', 'rabi with 2 yes',
    'zaid with 1 yes', 'zaid with 2 yes', *[f'{name}, votes missing, `{gap}`' for name in ('kharif', 'rabi', 'zaid') for gap in GAPS],
    *[f'the label is {v}' for v in ('M', 0, 2, 3, 4)], *[f'last is {v}' for v in range(5)], *[f'step 1, state {v}' for v in (1, 2, 3, 4)],
    *[f'step {number}, state {v}' for number in (2, 3) for v in (1, 2, 3, 5)], *[f'step 4, state {v}' for v in (0, 1, 2, 3, 5)],
    *[f'`{dry}`, kharif is {v}' for dry in ('drop', 'stay') for v in ('M', 0, 1)], *both_ends('the index', -TOP, TOP),
    *[f'the index is {v}, the label before is {label}' for v in (149_999, 150_000, 150_001, 'M') for label in ('M', '0', '2 to 4')]]
WATER_FAULTS = [*[('Vote', f'a vote {v} in `{name}`', put_in(name, v)) for name in ('radar', 'wet') for v in (-1, 2)], *beyond_ends('Figure', 'index', -TOP, TOP)]


# ------------------------------------------------ trees of a year

OUTS = [(1, 1, 1)] * 2 + [(1, 0, 0), (1, 0, 1), (1, 1, 0)] + [(0, 0, 0)] * 3 + [(0, 1, 1)] * 3 + [(0, 0, 1)] * 3 + [(0, 1, 0)] * 2     # which products are out


def make_trees(r, turn):
    y = r.choice([2014, 2015, 2017, 2022, 2023, 2023, 2199, 2000, draw(r, 2000, 2199)])
    out = OUTS[turn % 16]
    last = r.choice([y - 1, 2000]) if out[0] else r.choice([y, y + 1, y + 1, y + 1, 2200])
    since = [r.choice([y + 1, 2200]) if o else r.choice([y, y - 1, 2000]) for o in out[1:]]
    if r.random() < 0.1 and out != (1, 1, 1):
        last, *since = 2022, 2015, 2017
    last, *since = (max(2000, min(2200, v)) for v in (last, *since))
    glc = [r.choice(r.choice([(51, 60, 92), (50, 93, 10, 0, 255), (M,)])) for _ in range(2)]
    if r.random() < 0.3:
        glc[1] = r.choice([glc[0], glc[0], M])
    if last == y and r.random() < 0.3:
        glc = [10, 60]
    return {'y': y, 'glc0': glc[0], 'glc1': glc[1], 'world': r.choice([0, 1, 1, 1, 2, 255, M, M]), 'sat': r.choice([5, 6, 6, 7, 12, 13, 13, 14, 8, 0, 255, M, M]),
            'last': last, 'from_world': since[0], 'from_sat': since[1], 'needs': r.choice([[1, 2, 2], [1, 2, 2], [r.randint(1, 3) for _ in range(3)]]),
            'bands': GAPS[turn // 16 % 4], 'gap': GAPS[turn // 64 % 4]}


def look_at_trees(tags, q, got):
    y, last, products, gap, bands = q['y'], q['last'], got['products'], q['gap'], q['bands']
    ends(tags, 'y', y, 2000, 2199)
    for name in ('last', 'from_world', 'from_sat'):
        ends(tags, name, q[name], 2000, 2200)
        if y - q[name] in (-1, 0, 1):
            tags.add(f'y is {name}' + {-1: ' - 1', 0: '', 1: ' + 1'}[y - q[name]])
    for name in ('glc0', 'glc1', 'world', 'sat'):
        ends(tags, name, q[name], 0, 255)
    for v in q['needs']:
        ends(tags, 'an entry of `needs`', v, 1, 3)
    used = ('glc0', 'glc1')[:max(0, min(2, last - y + 1))]
    for name in used:
        if q[name] in (50, 51, 92, 93):
            tags.add(f'{name} is {q[name]}')
    tags.add('years of GLC: ' + str(len(used)))
    if len(used) == 1 and products[0] == 0 and q['glc1'] is not None and 51 <= q['glc1'] <= 92:
        tags.add('glc1 is trees but its year is after `last`')
    if len(used) == 2:
        votes = [M if q[name] is None else int(51 <= q[name] <= 92) for name in used]
        tags.add(f'`bands` {bands}, the years say ' + ' and '.join(sorted((said(v) for v in votes), reverse=True)))
    if products[1] != 'out' and q['world'] in (0, 1, 2):
        tags.add(f'world is {q["world"]}')
    if products[2] != 'out' and q['sat'] in (5, 6, 7, 12, 13, 14):
        tags.add(f'sat is {q["sat"]}')
    tags.add('there are ' + ' and '.join(name for name, v in zip(('GLC', 'World', 'IndiaSat'), products) if v != 'out') if set(products) != {'out'} else 'all are out')
    for name, v in zip(('GLC', 'World', 'IndiaSat'), products):
        tags.add(f'{name} is {said(v)}')
    votes = [v for v in products if v != 'out']
    result = by_the_words(votes.count(1), votes.count(0), votes.count(M), lambda c: q['needs'][c - 1], gap)
    if result != (got['answer'], got['reason']):
        sys.exit(f'the vote by the words is another one: {q} {got}')
    tags.add(f'`{gap}`, ' + (f'the answer is {got["answer"]}' if got['reason'] == 0 else f'reason {got["reason"]}'))
    if M in votes:
        tags.add(f'`{gap}`, a vote is missing')
    if got['need']:
        tags.add(f'the need is {got["need"]}')
        if got['need'] > len(votes):
            tags.add('the need is above the number of products')
        if len(q['needs']) > len(votes) and q['needs'][-len(votes):] != q['needs'][:len(votes)]:
            tags.add('the first of `needs` are not the last')


TREES_CASES = [
    *both_ends('y', 2000, 2199), *[case for name in ('last', 'from_world', 'from_sat') for case in both_ends(name, 2000, 2200)],
    *[f'y is {name}{more}' for name in ('last', 'from_world', 'from_sat') for more in (' - 1', '', ' + 1')], *[case for name in ('glc0', 'glc1', 'world', 'sat') for case in both_ends(name, 0, 255)],
    *both_ends('an entry of `needs`', 1, 3), *[f'{name} is {v}' for name in ('glc0', 'glc1') for v in (50, 51, 92, 93)], *[f'years of GLC: {v}' for v in range(3)],
    'glc1 is trees but its year is after `last`', *[f'`bands` {bands}, the years say {votes}' for bands in GAPS for votes in ('1 and 1', '1 and 0', '0 and 0', 'M and 1', 'M and 0', 'M and M')],
    *[f'world is {v}' for v in range(3)], *[f'sat is {v}' for v in (5, 6, 7, 12, 13, 14)],
    *['there are ' + ' and '.join(names) for names in (('GLC',), ('World',), ('IndiaSat',), ('GLC', 'World'), ('GLC', 'IndiaSat'), ('World', 'IndiaSat'), ('GLC', 'World', 'IndiaSat'))], 'all are out',
    *[f'{name} is {v}' for name in ('GLC', 'World', 'IndiaSat') for v in (1, 0, 'M', 'out')],
    *[f'`{gap}`, {what}' for gap in GAPS for what in ('the answer is 1', 'the answer is 0', 'reason 1', 'a vote is missing')], '`skip`, reason 2', '`all`, reason 3', '`sure`, reason 4',
    *[f'the need is {v}' for v in (1, 2, 3)], 'the need is above the number of products', 'the first of `needs` are not the last']


def class_of_what_is_out(r, q):
    q.update(y=2010, last=2009, from_world=2011, from_sat=2011)
    q[r.choice(['glc0', 'glc1', 'world', 'sat'])] = r.choice([-1, 256])


TREES_FAULTS = [
    *beyond_ends('Year', 'y', 2000, 2199), *[fault for name in ('last', 'from_world', 'from_sat') for fault in beyond_ends('Year', name, 2000, 2200)],
    *[fault for name in ('glc0', 'glc1', 'world', 'sat') for fault in beyond_ends('Class', name, 0, 255)], ('Class', 'of a product that is out', class_of_what_is_out),
    *[('Need', f'a need {v}', put_in('needs', v)) for v in (0, 4)]]


# ------------------------------------------------ all of them

KINDS = {                         # how to make one, how to look at it, its cases, its faults, the order of its refusals
    'vote': (make_vote, look_at_vote, VOTE_CASES, VOTE_FAULTS, ('Size', 'Range', 'Value')),
    'votes': (make_votes, look_at_votes, VOTES_CASES, VOTES_FAULTS, ('Size', 'Need', 'Vote')),
    'steps': (make_steps, look_at_steps, STEPS_CASES, STEPS_FAULTS, ('Size', 'Label', 'Figure', 'Step')),
    'centre': (make_centre, look_at_centre, CENTRE_CASES, CENTRE_FAULTS, ('Size', 'Class', 'Value', 'Least')),
    'water': (make_water, look_at_water, WATER_CASES, WATER_FAULTS, ('Vote', 'Figure')),
    'trees': (make_trees, look_at_trees, TREES_CASES, TREES_FAULTS, ('Year', 'Class', 'Need'))}
ALONE = ('no range', 'no date', 'a step and no figure', 'of a product that is out')      # a second fault has no place there


def spoilers(kind):
    """What is built in to be refused: each fault, and each two refusals at once. An entry is
    the refusal that is expected, its name in the list of cases, and the faults to choose from."""
    faults, order = KINDS[kind][3:]
    plans = [(name, f'refused, {name}: {what}', [[f]]) for name, what, f in faults]
    small = {name: [f for other, what, f in faults if other == name and what not in ALONE] for name in order}
    return plans + [(one, f'refused, {one} before {two}', [small[one], small[two]]) for one, two in combinations(order, 2)]


def questions(kind, seed, count):
    """Each question with its answer and the names of its cases."""
    make, look = KINDS[kind][:2]
    plans = spoilers(kind)
    share = 21 * len(plans) / 2000
    turn = 0                                             # counts the questions without a fault
    for i in range(count):
        r = random.Random(f'{seed} {kind} {i}')
        q, tags = make(r, turn), set()
        k = int(i * share)
        plan = plans[k % len(plans)] if int((i + 1) * share) > k else None
        turn += plan is None
        if plan:
            for faults in plan[2]:                       # in the order of the refusals: a later fault keeps the earlier
                r.choice(faults)(r, q)
        q = {'question': kind, **q}
        got = il.answer(q)
        if plan:
            if got != {'refused': plan[0]}:
                sys.exit(f'{kind} {i}: {plan[1]} was built in, and the answer is {str(got)[:200]}')
            tags.add(plan[1])
        else:
            if 'refused' in got:
                sys.exit(f'{kind} {i}: refused with {got["refused"]} and no fault was built in')
            look(tags, q, got)
        yield q, got, tags


def cases(kind):
    return [*KINDS[kind][2], *[plan[1] for plan in spoilers(kind)]]


def main():
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    few = []
    for kind in arguments[2:] or KINDS:
        seen = Counter()
        for q, got, tags in questions(kind, seed, count):
            if '--write' in sys.argv:
                print(json.dumps([q, got]))
            seen.update(tags)
        if '--write' in sys.argv:
            continue
        print(f'\n{kind}, {count:,} questions')
        names = cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = seen[name] * 2000 < 20 * count and name in names
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
            if low:
                few.append(name)
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
