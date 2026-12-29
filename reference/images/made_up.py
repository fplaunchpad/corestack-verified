"""Made-up questions for images.py, and what they reach.

    python made_up.py [SEED [COUNT [KIND]]]
    python made_up.py SEED COUNT KIND --write

Makes COUNT (default 2,000) questions of each kind and prints how often each case occurs. It
ends with an error when a case of the list occurs less than 20 times in 2,000 questions, or
when a refusal is not the one that was built in. With --write it prints instead one line of
JSON for each question, with its answer; `null` is missing. A question depends only on the
seed, its kind and its number.

Of each kind a part of the questions is built to be refused, for one fault or for two at
once. The others are drawn so that ends and ties are common. `look_at_...` says which cases
a question and its answer are, and does so from the words, apart from images.py.
"""
import json
import random
import sys
from collections import Counter
from itertools import combinations

import images as im

M = None
TOP = 10**9
FEBRUARIES = {29: 'a February of 29 days', 28: 'a February of 28 days'}


def draw(r, low, high, often=()):
    """A number of a range: an end, a number that is often of interest, or any."""
    kind = r.random()
    if kind < 0.12:
        return low
    if kind < 0.24:
        return high
    return r.choice(often) if often and kind < 0.7 else r.randint(low, high)


def ends(tags, name, v, low, high):
    if v == low:
        tags.add(f'{name} is {low:,}')
    if v == high:
        tags.add(f'{name} is {high:,}')


def both_ends(name, low, high):
    return [f'{name} is {low:,}', f'{name} is {high:,}']


def scale(r):
    if r.random() < 0.3:                                 # halves are common
        return {'a': r.choice([1, 1, 3, 5]), 'b': r.choice([2, 2, 4])}
    return {'a': draw(r, 1, 100_000, (1, 1, 2, 100, 1000)), 'b': draw(r, 1, 100_000, (1, 1, 2, 2, 10))}


def look_at_scale(tags, q):
    ends(tags, 'a', q['a'], 1, 100_000)
    ends(tags, 'b', q['b'], 1, 100_000)


SCALE_CASES = both_ends('a', 1, 100_000) + both_ends('b', 1, 100_000)
HALVES = ['a half above 0 goes up', 'a half below 0 goes up']


def put(name, *choices):
    """A fault: the argument `name` gets one of the numbers."""
    def change(r, q):
        q[name] = r.choice(choices)
    return change


def fault_of_ends(refusal, name, low, high, what=None):
    return [(refusal, f'{what or name} {v:,}', put(name, v)) for v in (low - 1, high + 1)]


SCALE_FAULTS = fault_of_ends('Scale', 'a', 1, 100_000) + fault_of_ends('Scale', 'b', 1, 100_000)
ZONE_FAULTS = fault_of_ends('Zone', 'zone', -720, 840)


def put_window(start, end):
    def change(r, q):
        q.update(start=start, end=end)
    return change


def end_before_start(r, q):
    q['start'] = r.randint(1, im.LAST_DAY)
    q['end'] = q['start'] - 1


WINDOW_FAULTS = [('Window', 'from is -1', put_window(-1, 5)), ('Window', 'to is 84,006', put_window(84_000, 84_006)),
                 ('Window', 'from and to are 84,006', put_window(84_006, 84_006)),
                 ('Window', 'to is the day before from', end_before_start)]


# ------------------------------------------------ windows

def put_way(*way):
    def change(r, q):
        q['way'] = tuple(r.choice(w) if isinstance(w, list) else w for w in way)
    return change


def steps_beyond(end_by):
    """1,001 windows begin at or before B."""
    def change(r, q):
        step, a = r.randint(1, 80), r.randint(0, 3000)
        q['way'] = ('steps', a, a + 1000 * step + r.randrange(step), step, r.randint(1, 366), end_by)
    return change


ENDS = ['cut', 'whole', 'fit']
WINDOWS_FAULTS = [
    ('Window', 'from is -1', put_way('one', -1, 5)), ('Window', 'to is 84,006', put_way('one', 84_000, 84_006)),
    ('Window', 'from and to are 84,006', put_way('one', 84_006, 84_006)),
    ('Window', 'to is the day before from', put_way('one', 41, 40)),
    ('Window', 'A is -1', put_way('steps', -1, 40, 16, 16, ENDS)),
    ('Window', 'B is 84,006', put_way('steps', 84_000, 84_006, 16, 1, ENDS)),
    ('Window', 'B is the day before A', put_way('steps', 41, 40, 16, 16, ENDS)),
    *[('Window', f'S is {s}', put_way('steps', 10, 40, s, 16, ENDS)) for s in (0, 367)],
    *[('Window', f'L is {n}', put_way('steps', 10, 40, 16, n, ENDS)) for n in (0, 367)],
    ('Window', '`whole` ends on day 84,006', put_way('steps', 83_990, 84_000, 10, 6, 'whole')),
    *[('Window', f'm is {m}', put_way('months', 2022, m, [1, 14])) for m in (0, 13)],
    *[('Window', f'y of months is {y}', put_way('months', y, [1, 11], 1)) for y in (1969, 2200)],
    *[('Window', f'y of a year is {y}', put_way('year', y)) for y in (1969, 2200)],
    ('Window', 'the month of December 2199', put_way('months', 2199, 12, 1)),
    ('Window', 'the last of several months is December 2199', put_way('months', 2199, 6, 7)),
    ('Window', 'the year 2199', put_way('year', 2199)),
    *ZONE_FAULTS,
    ('Size', 'n is 0', put_way('months', [1970, 2022, 2199], [1, 12], 0)),
    ('Size', 'n is 1,001', put_way('months', [1970, 2022, 2115], [1, 7], 1001)),
    *[('Size', f'1,001 windows, `{e}`', steps_beyond(e)) for e in ENDS]]

def window_and_size(r, q):
    q['way'] = r.choice([('months', 2022, 13, 0), ('months', 1969, 1, 1001), ('months', 2199, 1, 1001),
                         ('steps', 0, 84_005, 1, 2, 'whole'), ('steps', 0, 84_006, 3, 2, 'cut'),
                         ('steps', 0, 5000, 1, 367, 'fit')])


def make_windows(r, turn):
    kind = r.choice(['one', 'months', 'months', 'year', *['steps'] * 7])
    zone = draw(r, -720, 840, (0, 330))
    if kind == 'one':
        start = r.choice([0, im.LAST_DAY, r.randint(0, im.LAST_DAY)])
        return {'way': (kind, start, r.choice([start, im.LAST_DAY, r.randint(start, im.LAST_DAY)])), 'zone': zone}
    if kind == 'year':
        return {'way': (kind, r.choice([1970, 1970, 2198, 2198, 2023, 2023, 2099, 1999, r.randint(1970, 2198)])), 'zone': zone}
    if kind == 'months' and r.random() < 0.1:            # up to the last month that there is
        y, m = r.randint(2120, 2199), r.randint(1, 11)
        return {'way': (kind, y, m, (2199 - y) * 12 + 12 - m), 'zone': zone}
    if kind == 'months':
        y, m = r.choice([1970, 1970, 2199, 2022, 2023, 2100, r.randint(1970, 2199)]), draw(r, 1, 12, (1, 2, 6, 12))
        if y == 2199:
            m = min(m, 11)
        most = min(1000, (2199 - y) * 12 + 12 - m)       # the last window is November 2199 at the latest
        n = r.choice([1, 2, 14, most, r.randint(1, most)])
        return {'way': (kind, y, m, min(n, most)), 'zone': zone}
    step, length = draw(r, 1, 366, (14, 16)), draw(r, 1, 366, (14, 16))
    count = r.choice([1, 1, 2, 3, 26, 1000 if step < 80 else 3, 1000 if step < 80 else 3])
    beyond = r.choice([0, 0, 1, 1, step - 1, length, length, length - 1, length - 1, r.randrange(step)])      # B after the last step
    if turn % 4 == 0 and step > 2:                       # the last window ends at or before B
        length = r.randint(1, step - 2)
        beyond = r.choice([length, r.randint(length + 1, step - 1)])
    b_after_a = (count - 1) * step + min(beyond, step - 1)
    if r.random() < 0.05:
        b_after_a = 0
    a = r.choice([0, im.LAST_DAY - b_after_a - length, r.randint(0, im.LAST_DAY - b_after_a - length)])
    if r.random() < 0.05:                                # `whole` up to the last day that there is
        return {'way': (kind, im.LAST_DAY - length - (count - 1) * step, im.LAST_DAY - length, step, length, 'whole'), 'zone': zone}
    if r.random() < 0.13:                                # B is the last day that there is
        return {'way': (kind, im.LAST_DAY - b_after_a, im.LAST_DAY, step, length, r.choice(['cut', 'fit'])), 'zone': zone}
    return {'way': (kind, a, a + b_after_a, step, length, r.choice([*ENDS, 'fit'])), 'zone': zone}


def look_at_windows(tags, q, got):
    kind, *w = q['way']
    found = got['windows']
    ends(tags, 'zone', q['zone'], -720, 840)
    tags.add(f'`{kind}`')
    if kind == 'one':
        ends(tags, 'from', w[0], 0, 84_005)
        ends(tags, 'to', w[1], 0, 84_005)
        tags.add('from is to' if w[0] == w[1] else 'from is before to')
    elif kind == 'year':
        ends(tags, 'y of a year', w[0], 1970, 2198)
        tags.add(f'a year of {found[0][1] - found[0][0]} days')
    elif kind == 'months':
        y, m, n = w
        ends(tags, 'y of months', y, 1970, 2199)
        ends(tags, 'm', m, 1, 12)
        ends(tags, 'n', n, 1, 1000)
        if m + n > 13:
            tags.add('months go into the next year')
        if y * 12 + m + n == 2199 * 12 + 12:
            tags.add('the last month is November 2199')
        for k in range(n):
            if (m + k) % 12 == 2:
                tags.add(FEBRUARIES[found[k][1] - found[k][0]])
        if m <= (2100 - y) * 12 + 2 < m + n:
            tags.add('February 2100 is among the months')
    else:
        a, b, step, length, by = w
        ends(tags, 'S', step, 1, 366)
        ends(tags, 'L', length, 1, 366)
        ends(tags, 'A', a, 0, 84_005)
        ends(tags, 'B', b, 0, 84_005)
        begun = (b - a) // step + 1
        last = a + (begun - 1) * step
        tags.add('S below L' if step < length else 'S is L' if step == length else 'S above L')
        tags.add(f'`{by}`, ' + ('one window begins' if begun == 1 else '1,000 windows begin' if begun == 1000 else 'some windows begin'))
        tags.add(f'`{by}`, a step ' + ('lands on B' if last == b else 'lands on the day before B' if last == b - 1 else 'lands before that'))
        if (b + 1 - a) % step == 0 and step > 1:
            tags.add(f'`{by}`, the next step is the day after B')
        if a == b:
            tags.add(f'`{by}`, A is B')
        tags.add(f'`{by}`, the last window would end ' + ('after B' if last + length > b else 'on B' if last + length == b else 'before B'))
        if last + length == b + 1:
            tags.add(f'`{by}`, the last window would end the day after B')
        if by == 'fit':
            if last + length > im.LAST_DAY:
                tags.add('`fit` leaves out a window that would end after day 84,005')
            tags.add('`fit` leaves out ' + ('none' if len(found) == begun else 'all' if not found else 'some'))
        if by == 'whole' and found[-1][1] == im.LAST_DAY:
            tags.add('`whole` ends on day 84,005')


WINDOWS_CASES = [
    '`one`', '`months`', '`year`', '`steps`', *both_ends('zone', -720, 840), *both_ends('from', 0, 84_005),
    *both_ends('to', 0, 84_005)[1:], 'from is to', 'from is before to', *both_ends('y of a year', 1970, 2198),
    'a year of 365 days', 'a year of 366 days', *both_ends('y of months', 1970, 2199), *both_ends('m', 1, 12),
    *both_ends('n', 1, 1000), 'months go into the next year', 'the last month is November 2199', *FEBRUARIES.values(),
    'February 2100 is among the months', *both_ends('S', 1, 366), *both_ends('L', 1, 366), *both_ends('A', 0, 84_005)[:1],
    *both_ends('B', 0, 84_005)[1:], 'S below L', 'S is L', 'S above L',
    *[f'`{by}`, {what}' for by in ENDS for what in (
        'one window begins', 'some windows begin', '1,000 windows begin', 'a step lands on B',
        'a step lands on the day before B', 'a step lands before that', 'the next step is the day after B', 'A is B',
        'the last window would end before B', 'the last window would end on B', 'the last window would end after B',
        'the last window would end the day after B')],
    '`fit` leaves out a window that would end after day 84,005', '`fit` leaves out none', '`fit` leaves out some', '`fit` leaves out all', '`whole` ends on day 84,005']


# ------------------------------------------------ images of a window

def moments(start, end, zone):
    """The first moment of the window, and the first after it."""
    return [day * im.DAY - zone * im.MINUTE for day in (start, end)]


def some_window(r):
    start = draw(r, 0, im.LAST_DAY, (0, 19_174))
    end = min(im.LAST_DAY, start + r.choice([0, 1, 1, 2, 14, 365]))
    if r.random() < 0.1:
        end = im.LAST_DAY
    return {'start': start, 'end': end, 'zone': draw(r, -720, 840, (0, 330))}


def times_near(r, w):
    first, after = moments(w['start'], w['end'], w['zone'])
    times = [first - 1, first, first + 1, (first + after) // 2, after - 1, after, after + 1, 0, im.LAST_TIME]
    return [t for t in times if 0 <= t <= im.LAST_TIME]


MANY = [(7 * im.DAY + 61 * i, i % 5) for i in range(100_001)]          # shared, so that they are made once
MANY_TIMES = [t for t, _ in MANY]


def make_times(r, turn):
    w = some_window(r)
    if turn % 50 == 0:
        return {'times': MANY_TIMES[:100_000], 'start': 5, 'end': r.choice([7, 8, 20]), 'zone': w['zone']}
    times = [r.choice(times_near(r, w)) for _ in range(r.choice([0, 1, 2, 5, 9]))]
    return {'times': times, **w}


def look_at_window(tags, q, times):
    first, after = moments(q['start'], q['end'], q['zone'])
    ends(tags, 'zone', q['zone'], -720, 840)
    ends(tags, 'from', q['start'], 0, 84_005)
    ends(tags, 'to', q['end'], 0, 84_005)
    tags.add('from is to' if q['start'] == q['end'] else 'from is before to')
    tags.add('zone below 0' if q['zone'] < 0 else 'zone above 0' if q['zone'] else 'zone is 0')
    if q['start'] < q['end']:
        for t, what in ((first - 1, 'just before the first moment'), (first, 'at the first moment'),
                        (after - 1, 'just before the end'), (after, 'at the end')):
            if t in times:
                tags.add('an image ' + what)
    elif first in times:
        tags.add('an image at the moment of an empty window')
    if len(set(times)) < len(times):
        tags.add('two images at the same time')
    days = [t // im.DAY for t in set(times)]
    if len(set(days)) < len(days):
        tags.add('two images on one day at different times')
    if not times:
        tags.add('no image at all')
    if 0 in times:
        tags.add('an image at time 0')
    if im.LAST_TIME in times:
        tags.add('an image at time 10^13')


def look_at_times(tags, q, got):
    look_at_window(tags, q, q['times'])
    n = len(got['times'])
    if len(q['times']) == 100_000:
        tags.add('100,000 images')
    tags.add('all images are in' if n == len(q['times']) and n else 'some images are in' if n else 'no image is in')


WINDOW_CASES = [
    *both_ends('zone', -720, 840), 'zone below 0', 'zone is 0', 'zone above 0', *both_ends('from', 0, 84_005),
    *both_ends('to', 0, 84_005), 'from is to', 'from is before to', 'an image just before the first moment',
    'an image at the first moment', 'an image just before the end', 'an image at the end',
    'an image at the moment of an empty window', 'two images at the same time',
    'two images on one day at different times', 'no image at all', 'an image at time 0', 'an image at time 10^13']
TIMES_CASES = WINDOW_CASES + ['100,000 images', 'all images are in', 'some images are in', 'no image is in']


def put_time(t):
    def change(r, q):
        q['times'] = (q['times'][1:] if len(q['times']) == 100_000 else q['times']) + [t]
    return change


TIMES_FAULTS = [*WINDOW_FAULTS, *ZONE_FAULTS, ('Size', '100,001 images', put('times', MANY_TIMES)),
                ('Time', 'a time -1', put_time(-1)), ('Time', 'a time 10^13 + 1', put_time(im.LAST_TIME + 1))]


# ------------------------------------------------ a figure of a window

FIGURES = ['sum', 'count', 'mean', 'largest', 'percentile']
WORDS = ('no_image', 'no_value', 'none_kept')


def make_figure(r, turn):
    """Of 12 turns with each figure, six are for the three reasons with each of the two words."""
    what, case = [*FIGURES, 'percentile'][turn % 6], turn // 6 % 12
    p = r.choice([0, 0, 100, 100, 50, 50, 50, 50, 50, 25, 75, 95, 95, r.randint(1, 99), r.randint(1, 99)])
    words = {w: r.choice(['none', 'zero']) for w in WORDS}
    if case < 6:
        words[WORDS[case // 2]] = ('none', 'zero')[case % 2]
    if what != 'percentile':                             # not looked at
        p = r.choice([M, -1, 50, 101])
    rest = {'what': what, 'p': p, **words, **scale(r)}
    if case == 11 and (what == 'sum' or what == 'mean' and r.random() < 0.3):
        return {'values': [r.choice((-TOP, TOP))] * 10_000, 'limit2': im.NO_LIMIT, **rest}
    if what == 'percentile':
        n = r.choice([1, 2, 2, 3, 4, 4, 5, 6, 8, 20, 20, 100])
    else:
        n = {6: 1, 7: 2, 8: r.choice([3, 5]), 9: r.choice([4, 6])}.get(case, r.choice([2, 3, 4, 5, 20, 101]))
    values = r.choice([range(-3, 4), range(-9, 0), range(-9, 0), range(0, 3), range(990, 1010), (-TOP, TOP), (TOP,), range(-TOP, TOP + 1)])
    values = [r.choice(values) for _ in range(n)]
    some_dropped = case >= 10 or what == 'percentile' and case == 9
    if some_dropped and len(set(values)) == 1:
        values[0] = 1 if values[0] == 0 else 0
    twice = sorted(2 * v for v in values)
    if case in (4, 5):                                   # all are dropped
        limit2 = r.choice([twice[-1], twice[-1], 2 * TOP, min(2 * TOP, twice[-1] + 1)])
    elif some_dropped and len(values) > 1:
        limit2 = r.choice([twice[0], twice[0] + 1, r.choice([t for t in twice if t < twice[-1]]), twice[-1] - 1])
    else:
        limit2 = r.choice([im.NO_LIMIT, im.NO_LIMIT, max(-2 * TOP, twice[0] - 1), -2 * TOP if twice[0] > -2 * TOP else im.NO_LIMIT])
    values += [M] * r.choice([0, 0, 1, 3])
    r.shuffle(values)
    if case in (0, 1):
        values = []
    if case in (2, 3):
        values = [M] * r.choice([1, 1, 2, 3, 9])
    return {'values': values, 'limit2': limit2, **rest}


def look_at_figure(tags, q, got):
    look_at_scale(tags, q)
    values, what, m = q['values'], q['what'], q['limit2']
    known = [v for v in values if v is not None]
    n, k = len(values), got['kept']
    if n == 10_000:
        tags.add('10,000 images')
    if n > len(known) > 0:
        tags.add('some values are missing')
    if TOP in known:
        tags.add('a value is 1,000,000,000')
    if -TOP in known:
        tags.add('a value is -1,000,000,000')
    if what != 'percentile':
        tags.add('p is ' + ('not given' if q['p'] is None else 'in its range' if q['p'] == 50 else 'outside its range') + ', another figure')
    if m == im.NO_LIMIT:
        tags.add('no limit')
    else:
        ends(tags, 'limit2', m, -2 * TOP, 2 * TOP)
        tags.add('limit2 is odd' if m % 2 else 'limit2 is even')
        for away, name in ((-1, 'twice a value is one below limit2'), (0, 'twice a value is limit2'), (1, 'twice a value is one above limit2')):
            if any(2 * v == m + away for v in known):
                tags.add(name)
    if got['reason']:
        tags.add(f'{what}, reason {got["reason"]}, `{q[WORDS[got["reason"] - 1]]}`')
        return
    tags.add(f'{what} of ' + (f'{k} kept' if k < 3 else 'an even number above 2' if k % 2 == 0 else 'an odd number above 1'))
    tags.add(f'{what}, ' + ('without a limit' if m == im.NO_LIMIT else 'all known are kept' if k == len(known) else 'some are not kept'))
    if got['value'] == 0:
        tags.add('the figure is 0 with reason 0')
    if got['value'] < 0:
        tags.add('the figure is below 0')
    kept = sorted(v for v in known if m == im.NO_LIMIT or 2 * v > m)
    if what == 'largest' and k > 1 and kept[-1] == kept[-2]:
        tags.add('largest, a tie')
    if what == 'sum' and abs(sum(kept)) == 10**13:
        tags.add('the largest or the smallest sum, 10^13')
    if what == 'percentile':
        p, q_ = q['p'], k * q['p'] // 100
        ends(tags, 'p', p, 0, 100)
        if p == 50:
            tags.add('the median, ' + ('even' if k % 2 == 0 else 'odd'))
        if 0 < p < 100:
            if k * p % 100:
                tags.add('a broken place' + (', the first value' if q_ == 0 else ', the last value' if q_ + 1 == k else ''))
            else:
                tags.add('a whole place, two ' + ('equal values' if kept[q_ - 1] == kept[q_] else 'values that differ'))
        if len(set(kept)) < k:
            tags.add('percentile with equal values')


FIGURE_CASES = [
    '10,000 images', 'some values are missing', 'a value is 1,000,000,000', 'a value is -1,000,000,000', 'no limit',
    *both_ends('limit2', -2 * TOP, 2 * TOP), 'limit2 is odd', 'limit2 is even', 'twice a value is one below limit2',
    *[f'p is {n}, another figure' for n in ('not given', 'in its range', 'outside its range')],
    'twice a value is limit2', 'twice a value is one above limit2',
    *[f'{what}, reason {n}, `{word}`' for what in FIGURES for n in (1, 2, 3) for word in ('none', 'zero')],
    *[f'{what} of {n}' for what in FIGURES for n in ('1 kept', '2 kept', 'an even number above 2', 'an odd number above 1')],
    *[f'{what}, {n}' for what in FIGURES for n in ('without a limit', 'all known are kept', 'some are not kept')],
    'the figure is 0 with reason 0', 'the figure is below 0', 'largest, a tie', 'the largest or the smallest sum, 10^13',
    *both_ends('p', 0, 100), 'the median, even', 'the median, odd', 'a broken place', 'a broken place, the first value',
    'a broken place, the last value', 'a whole place, two equal values', 'a whole place, two values that differ',
    'percentile with equal values', *SCALE_CASES, *HALVES]


def one_of_the_values(*choices):
    def change(r, q):
        values = q['values'] = q['values'] or [1]
        values[r.randrange(len(values))] = r.choice(choices)
    return change


def put_percent(p):
    def change(r, q):
        q.update(what='percentile', p=p)
    return change


def too_many_values(r, q):
    q['values'] = [r.choice((M, 1, 2))] * 10_001


FIGURE_FAULTS = [
    ('Size', '10,001 images', too_many_values), ('Value', 'a value 1,000,000,001', one_of_the_values(TOP + 1)),
    ('Value', 'a value -1,000,000,001', one_of_the_values(-TOP - 1)),
    *fault_of_ends('Value', 'limit2', -2 * TOP, 2 * TOP), ('Percent', 'p -1', put_percent(-1)),
    ('Percent', 'p 101', put_percent(101)), *SCALE_FAULTS]


def make_above(r, turn):
    q = make_figure(r, turn)
    m = q.pop('limit2')
    if turn // 6 % 2:
        q['other'] = (M, turn // 12 % 3 + 1)
    elif m == im.NO_LIMIT:                               # a 0 in the place of a missing answer
        q['other'] = (0, r.randint(1, 3))
    else:
        q['other'] = (m, 0)
    return q


def look_at_above(tags, q, got):
    look_at_scale(tags, q)
    value, reason = q['other']
    if value is None:
        tags.add(f'the other is missing, reason {reason}, {q["what"]}')
        for w in WORDS:
            tags.add(f'the other is missing, `{w}` is `{q[w]}`')
        return
    tags.add(f'the other is a number, {q["what"]}, ' + ('a figure' if got['reason'] == 0 else 'a reason of its own'))
    tags.add(f'the other is a number with reason {reason}')
    ends(tags, 'the other', value, -2 * TOP, 2 * TOP)


def put_other(value):
    def change(r, q):
        q['other'] = (value, 0)
    return change


ABOVE_CASES = [
    *[f'the other is missing, reason {n}, {what}' for what in FIGURES for n in (1, 2, 3)],
    *[f'the other is missing, `{w}` is `{word}`' for w in WORDS for word in ('none', 'zero')],
    *[f'the other is a number, {what}, {n}' for what in FIGURES for n in ('a figure', 'a reason of its own')],
    *[f'the other is a number with reason {n}' for n in range(4)], *both_ends('the other', -2 * TOP, 2 * TOP), *SCALE_CASES, *HALVES]
ABOVE_FAULTS = [*[f for f in FIGURE_FAULTS if not f[1].startswith('limit2')],
                *[('Value', f'the other is {v:,}', put_other(v)) for v in (-2 * TOP - 1, 2 * TOP + 1)]]


# ------------------------------------------------ the most frequent class

def make_class(r, turn):
    w = some_window(r)
    if turn % 60 == 0:
        w.update(start=5, end=100, zone=0)
        return {'images': MANY[:100_000], **w, 'tie': r.choice(['low', 'late', 'none'])}
    first, after = moments(w['start'], w['end'], w['zone'])
    near = times_near(r, w)
    if r.random() < 0.7 and first < after:               # most of the images inside
        near = [t for t in near if first <= t < after] * 3 + [max(0, first) + 5, max(0, first) + 6] * 3 + near
    tie = ('low', 'late', 'late', 'none')[turn % 4]
    if first < after and turn // 4 % 3 == 0:             # leaders with as many votes, and at times one class with fewer
        votes = r.choice([1, 2, 2, 3])
        few, *leaders = r.sample([0, 1, 4, 7, 255], r.choice([3, 3, 4]))
        if r.random() < 0.5 and min(leaders) < few:
            few, leaders = min(leaders), [few, *sorted(leaders)[1:]]
        inside = max(0, first)
        found = [(inside + r.choice([40, r.randint(1, 40), r.randint(1, 40)]), c) for c in leaders * votes]
        found += [(inside + r.choice([20, 40, 41, 41, max(t for t, _ in found) - inside]), few)] * (votes - 1)
        r.shuffle(found)
        return {'images': found, **w, 'tie': tie}
    kinds = r.choice([(0, 4), (1, 4, 7), (0, 255), (3,), (0, 1, 2, 3, 4), range(256)])
    gaps = r.choice([0, 0, 0.3, 1])
    found = [(r.choice(near), M if r.random() < gaps else r.choice(kinds)) for _ in range(r.choice([0, 1, 2, 2, 3, 4, 4, 5, 6, 9]))]
    if r.random() < 0.05:                                # a class outside the window only
        found = [(t, c if c is None or not first <= t < after else M) for t, c in found] + [(im.LAST_TIME, 4)]
    return {'images': found, **w, 'tie': tie}


def look_at_class(tags, q, got):
    look_at_window(tags, q, [t for t, _ in q['images']])
    first, after = moments(q['start'], q['end'], q['zone'])
    inside = [(t, c) for t, c in q['images'] if first <= t < after]
    if len(q['images']) == 100_000:
        tags.add('100,000 images')
    if got['reason'] == 1:
        tags.add('reason 1, ' + ('images outside only' if q['images'] else 'no image'))
        return
    if got['reason'] == 2:
        tags.add('reason 2, ' + ('one image' if len(inside) == 1 else 'several images'))
        if any(c is not None for _, c in q['images']):
            tags.add('reason 2, with a class outside the window')
        return
    voters = [(t, c) for t, c in inside if c is not None]
    if len(voters) < len(inside):
        tags.add('some images in the window have no class')
    n = got['leaders']
    tags.add(f'`{q["tie"]}`, ' + ('one leader' if n == 1 else 'two leaders' if n == 2 else 'more leaders'))
    if got['votes'] > 1:
        tags.add(f'`{q["tie"]}`, ' + ('one leader' if n == 1 else 'a tie') + ' with more than one vote')
    ends(tags, 'the class', got['class'], 0, 255)
    if len(voters) == 1:
        tags.add('one image with a class')
    if n > 1 and q['tie'] == 'late':
        votes = Counter(c for _, c in voters)
        leaders = {c for c in votes if votes[c] == got['votes']}
        latest = max(t for t, _ in voters)
        last = {c for t, c in voters if t == latest}
        tags.add('`late`, the latest image is of ' + (
            'no leader' if not last & leaders else 'one leader' if len(last & leaders) == 1 else 'several leaders'))
        if last & leaders and min(last) < min(last & leaders):
            tags.add('`late`, at the latest time also a lower class that is no leader')
        tags.add('`late` gives ' + ('the lowest leader' if got['class'] == min(leaders) else 'another leader than `low`'))


CLASS_CASES = WINDOW_CASES + [
    '100,000 images', 'reason 1, images outside only', 'reason 1, no image', 'reason 2, one image', 'reason 2, several images',
    'reason 2, with a class outside the window', 'some images in the window have no class', 'one image with a class',
    *[f'`{tie}`, {n}' for tie in ('low', 'late', 'none') for n in (
        'one leader', 'two leaders', 'more leaders', 'one leader with more than one vote', 'a tie with more than one vote')],
    *both_ends('the class', 0, 255), '`late`, the latest image is of no leader', '`late`, the latest image is of one leader',
    '`late`, the latest image is of several leaders', '`late`, at the latest time also a lower class that is no leader',
    '`late` gives the lowest leader', '`late` gives another leader than `low`']


def put_class_at(time, c):
    def change(r, q):
        q['images'] = (q['images'][1:] if len(q['images']) == 100_000 else q['images']) + [(time, c)]
    return change


def put_class(c, far=False):
    def change(r, q):
        time = moments(q['start'], q['end'], 0)[0] if not far else (im.LAST_TIME if q['end'] < 80_000 else 0)
        put_class_at(min(max(0, time), im.LAST_TIME), c)(r, q)
    return change


def many_images(r, q):
    q['images'] = MANY


CLASS_FAULTS = [*WINDOW_FAULTS, *ZONE_FAULTS, ('Size', '100,001 images', many_images),
                ('Time', 'a time -1', put_class_at(-1, 3)), ('Time', 'a time 10^13 + 1', put_class_at(im.LAST_TIME + 1, M)),
                ('Class', 'a class -1', put_class(-1)), ('Class', 'a class 256', put_class(256)),
                ('Class', 'a class 256 outside the window', put_class(256, True))]


# ------------------------------------------------ a month from images of several days

def series_of_images(r, start, end):
    """Images in order, from before the window to after it."""
    d, found = max(0, start - r.randint(0, 12)), []
    small, sizes = r.random() < 0.7, r.choice([(-9, 40), (-40, -1)])
    gaps = r.choice([0, 0, 0, 0.4, 0.4, 1])
    regular, tight = r.random() < 0.5, r.random() < 0.6
    while d < min(end + 12, im.LAST_DAY + 1):
        s = 8 if regular else r.randint(1, 8)
        v = r.randint(*sizes) if small else draw(r, -10**6, 10**6)
        found.append((d, M if r.random() < gaps else v, s))
        d += s + (0 if tight else r.choice([0, 1, 5, 20]))
    return found


def make_month(r, turn):
    if r.random() < 0.5:
        way = ('months', r.choice([1970, 2199, 2023, 2024, 2100, r.randint(1970, 2199)]), r.randint(1, 12))
        if way[1] == 2199:
            way = (*way[:2], min(way[2], 11))
        start, end = im.windows((*way, 1), 0)[0]
    else:
        start = draw(r, 0, im.LAST_DAY, (100, 19_174))
        end = min(im.LAST_DAY, start + r.choice([0, 1, 1, 1, 2, 2, 3, 3, 8, 31, 31, 366]))
        if r.random() < 0.1:                             # the first and the last day that there are
            start, end = r.choice([(0, 0), (im.LAST_DAY - r.randint(0, 9), im.LAST_DAY)])
        way = ('one', start, end)
    found = series_of_images(r, start, end)
    thin = r.choice([0, 0, 0, 0, 0, 0.5, 1])
    found = [i for i in found if r.random() >= thin]
    if end == im.LAST_DAY and r.random() < 0.6:
        found = [i for i in found if i[0] + i[2] <= end] + [(end, 5, r.randint(1, 8))]
    elif found and r.random() < 0.3:
        found = [r.choice(found)]
    if turn % 40 == 3:
        found = [(8 * k + max(0, min(start, 70_000) - 1_000), r.choice([M, 10**6, -10**6]), 8) for k in range(1_000)]
    covered = sum(min(d + s, end) - max(d, start) for d, v, s in found if v is not None and d < end and d + s > start)
    least = r.choice([1, 1, 366, 30, max(1, min(366, covered)), min(366, covered + 1)])
    q = {'way': way, 'images': found, 'by': ('start', 'days')[turn % 2], 'what': ('total', 'mean')[turn // 2 % 2],
         'least': least, **scale(r)}
    if turn % 8 == 0:                                    # halves are common
        q.update(images=[(d, v if v is None or r.random() < 0.7 else r.choice([-1, 1]) * r.randint(1, 9), s) for d, v, s in found],
                 by='start', what='total', a=1, b=2)
    return q


def look_at_month(tags, q, got):
    look_at_scale(tags, q)
    way, found, by = q['way'], q['images'], q['by']
    start, end = way[1:] if way[0] == 'one' else im.windows((*way, 1), 0)[0]
    tags.add('one month' if way[0] == 'months' else 'from and to')
    if way[0] == 'months':
        ends(tags, 'y', way[1], 1970, 2199)
        ends(tags, 'm', way[2], 1, 12)
    else:
        ends(tags, 'from', start, 0, 84_005)
        ends(tags, 'to', end, 0, 84_005)
        if start == end:
            tags.add('from is to')
    ends(tags, 'the number of images', len(found), 0, 1000)
    ends(tags, 'least', q['least'], 1, 366)
    for (d, _, s), (later, _, _) in zip(found, found[1:]):
        if d + s == later:
            tags.add('an image ends where the next begins')
    for d, v, s in found:
        ends(tags, 'a first day', d, 0, 84_005)
        ends(tags, 'a value', v, -10**6, 10**6)
        if d + s - 1 > im.LAST_DAY:
            tags.add('an image goes beyond day 84,005')
        if start == end:
            continue
        for there, name in ((d + s == start, 'ends on the day before from'), (d + s - 1 == start, 'ends on from'),
                            (d == start, 'begins on from'), (d == end - 1, 'begins on the last day'),
                            (d == end, 'begins on to'), (d < start and d + s > end, 'covers the whole window and more'),
                            (d < start < d + s, 'begins before from and goes on'), (start <= d < end < d + s, 'goes on after the window')):
            if there:
                tags.add(f'`{by}`, an image {name}')
        if start <= d and d + s <= end and v is not None:
            tags.add(f'a span of {s} in the window')
    if got['reason'] == 1:
        tags.add(f'`{by}`, reason 1, ' + ('images outside only' if found else 'no image'))
    elif got['reason']:
        tags.add(f'`{by}`, reason {got["reason"]}')
        if got['reason'] == 3 and got['days'] == q['least'] - 1:
            tags.add('the days are one less than least')
    else:
        tags.add(f'`{by}`, `{q["what"]}`, ' + ('one image' if got['n'] == 1 else 'several images'))
        if by == 'days' and got['days'] == q['least']:
            tags.add('the days are exactly least')
        if by == 'start' and got['days'] < q['least']:
            tags.add('`start` with fewer days than least')
        if by == 'start' and got['days'] < 8 * got['n']:
            tags.add(f'`start`, `{q["what"]}`, a span below 8')
        if got['value'] < 0:
            tags.add('the figure is below 0')
        if any(v is None and d < end and d + s > start for d, v, s in found):
            tags.add('some values in the window are missing')


BESIDE = ('ends on the day before from', 'ends on from', 'begins on from', 'begins on the last day', 'begins on to',
          'covers the whole window and more', 'begins before from and goes on', 'goes on after the window')
MONTH_CASES = [
    'one month', 'from and to', *both_ends('y', 1970, 2199), *both_ends('m', 1, 12), *both_ends('from', 0, 84_005),
    *both_ends('to', 0, 84_005), 'from is to', *both_ends('the number of images', 0, 1000), *both_ends('least', 1, 366),
    'an image ends where the next begins', *both_ends('a first day', 0, 84_005), *both_ends('a value', -10**6, 10**6),
    'an image goes beyond day 84,005', *[f'`{by}`, an image {name}' for by in ('start', 'days') for name in BESIDE],
    *[f'a span of {s} in the window' for s in range(1, 9)],
    *[f'`{by}`, reason {n}' for by in ('start', 'days') for n in ('1, images outside only', '1, no image', '2')],
    '`days`, reason 3', 'the days are one less than least', 'the days are exactly least', '`start` with fewer days than least',
    *[f'`{by}`, `{what}`, {n}' for by in ('start', 'days') for what in ('total', 'mean') for n in ('one image', 'several images')],
    '`start`, `total`, a span below 8', '`start`, `mean`, a span below 8', 'the figure is below 0',
    'some values in the window are missing', *SCALE_CASES, *HALVES]


def way_fault(*way):
    def change(r, q):
        q['way'] = tuple(way)
    return change


def add_image(*image):
    """Puts an image at the end of the list where its day belongs, in the place of another."""
    def change(r, q):
        d, _, s = image
        if d < 0:
            q['images'] = [image] + [i for i in q['images'] if i[0] >= d + s][:max(0, len(q['images']) - 1)]
        else:
            q['images'] = [i for i in q['images'] if i[0] + i[2] <= d][:max(0, len(q['images']) - 1)] + [image]
    return change


def pair_of_images(*days):
    """Two images with a span of 8 that begin on these days, at the end of the list."""
    def change(r, q):
        before = [i for i in q['images'] if i[0] + i[2] <= 83_000]
        q['images'] = before[:max(0, len(q['images']) - 2)] + [(83_000 + d, r.choice([M, 3]), 8) for d in days]
    return change


def put_value(v):
    def change(r, q):
        if q['images']:
            k = r.randrange(len(q['images']))
            d, _, s = q['images'][k]
            q['images'][k] = (d, v, s)
        else:
            q['images'] = [(5, v, 8)]
    return change


def put_span(s):
    def change(r, q):
        found = q['images'] = q['images'] or [(5, 1, 8)]
        found[-1] = (*found[-1][:2], s)
    return change


def least_with(by, least):
    def change(r, q):
        q.update(by=by, least=least)
    return change


def many_spans(r, q):
    q['images'] = [(8 * k + 16, r.choice([M, 5]), 8) for k in range(1_001)]


MONTH_FAULTS = [
    ('Window', 'from is -1', way_fault('one', -1, 5)), ('Window', 'to is 84,006', way_fault('one', 84_000, 84_006)),
    ('Window', 'to is the day before from', way_fault('one', 41, 40)),
    *[('Window', f'm is {m}', way_fault('months', 2022, m)) for m in (0, 13)],
    *[('Window', f'y is {y}', way_fault('months', y, 5)) for y in (1969, 2200)],
    ('Window', 'the month of December 2199', way_fault('months', 2199, 12)), ('Size', '1,001 images', many_spans),
    ('Image', 'a span 0', put_span(0)), ('Image', 'a span 9', put_span(9)), ('Image', 'a first day -1', add_image(-1, 5, 1)),
    ('Image', 'a first day 84,006', add_image(84_006, 5, 1)), ('Image', 'two overlap by one day', pair_of_images(0, 7)),
    ('Image', 'two of the same day', pair_of_images(0, 0)), ('Image', 'two in the wrong order', pair_of_images(8, 0)),
    ('Value', 'a value 1,000,001', put_value(10**6 + 1)), ('Value', 'a value -1,000,001', put_value(-10**6 - 1)),
    *[('Least', f'least is {n}, `{by}`', least_with(by, n)) for by in ('start', 'days') for n in (0, 367)], *SCALE_FAULTS]


# ------------------------------------------------ the value of one image

def make_difference(r, turn):
    small = r.randint(0, 9)
    p, q = r.choice([(small, r.randint(0, 9)), (0, 0), (small, small), (draw(r, -TOP, TOP), draw(r, -TOP, TOP)),
                     (r.randint(0, TOP), r.randint(0, TOP)), *[(128 + small, 128 - small), (128 - small, 128 + small)] * 2, (-TOP, small), (TOP, TOP), (TOP, r.choice([0, 1])), (0, TOP),
                     (-1, small), (small, -1), (-1, -1), (-1, 1), (TOP, -TOP)])
    p, q = r.choice([(p, q)] * 8 + [(q, p)] * 2 + [(M, q), (p, M), (M, M)])
    return {'p': p, 'q': q, 'both': r.choice(['none', 'zero'])}


def look_at_difference(tags, q, got):
    p, q_, v = q['p'], q['q'], got['value']
    for name, x in (('p', p), ('q', q_)):
        ends(tags, name, x, -TOP, TOP)
        tags.add(f'{name} is ' + ('missing' if x is None else '-1' if x == -1 else 'below 0' if x < 0 else '0' if x == 0 else 'above 0'))
    if p is None and q_ is None:
        tags.add('both are missing')
    if p == q_ == 0:
        tags.add(f'both are 0, `{q["both"]}`')
    elif v is None:
        tags.add(f'missing for another reason, `{q["both"]}`')
    elif p == q_:
        tags.add('p is q and above 0')
    ends(tags, 'the difference', v, -10**6, 10**6)
    if v is not None and v < 0:
        tags.add('the difference is below 0')
    if p is not None and q_ is not None and p + q_ == 0 and p:
        tags.add('the sum is 0 but one is below 0')


DIFFERENCE_CASES = [
    *[f'{n} is {w}' for n in 'pq' for w in ('missing', '-1', 'below 0', '0', 'above 0', '1,000,000,000', '-1,000,000,000')],
    'both are missing', 'both are 0, `none`', 'both are 0, `zero`', 'missing for another reason, `none`',
    'missing for another reason, `zero`', 'p is q and above 0', *both_ends('the difference', -10**6, 10**6),
    'the difference is below 0', 'the sum is 0 but one is below 0', *HALVES]
DIFFERENCE_FAULTS = fault_of_ends('Value', 'p', -TOP, TOP) + fault_of_ends('Value', 'q', -TOP, TOP)

FAST = 500_000_000


def make_speed(r, turn):
    k = r.choice([1, 2, 1000, 2_000_000, 100_000_000, r.randint(1, 100_000_000)])
    n = r.randint(1, 20)                                 # (2n)² + (2n²)² is (2n² + 1)² - 1
    u, v = r.choice([(3 * k, 4 * k), (0, k), (k, 1), (0, 0), (1, 1), (6_000_000, 8_000_001), (6_000_000, 8_000_000),
                     (5_999_999, 8_000_000), (2 * n, 2 * n * n), (FAST, FAST), (draw(r, -FAST, FAST), draw(r, -FAST, FAST))])
    u, v = r.choice([-1, 1]) * u, r.choice([-1, 1]) * v
    return dict(zip('uv', r.choice([(u, v)] * 5 + [(v, u)] * 4 + [(M, v), (u, M), (M, M)])))


def look_at_speed(tags, q, got):
    u, v, s = q['u'], q['v'], got['value']
    for name, x in (('u', u), ('v', v)):
        ends(tags, name, x, -FAST, FAST)
        tags.add(f'{name} is ' + ('missing' if x is None else 'below 0' if x < 0 else '0' if x == 0 else 'above 0'))
    if s is None:
        tags.add('missing')
        return
    square = u * u + v * v
    tags.add('a whole speed' if s * s == square else 'rounded up')
    if square and square == (s - 1) ** 2 + 1:
        tags.add('the square is one above a square')
    if square == s * s - 1:
        tags.add('the square is one below a square')
    for limit in (10_000_000, 10_000_001):
        if s == limit:
            tags.add(f'the speed is {limit:,}')
    if u == v == 0:
        tags.add('no wind')
    if s == 707_106_782:
        tags.add('the largest speed, 707,106,782')


SPEED_CASES = [
    *[f'{n} is {w}' for n in 'uv' for w in ('missing', 'below 0', '0', 'above 0', '500,000,000', '-500,000,000')], 'missing',
    'a whole speed', 'rounded up', 'the square is one above a square', 'the square is one below a square',
    'the speed is 10,000,000', 'the speed is 10,000,001', 'no wind', 'the largest speed, 707,106,782']
SPEED_FAULTS = fault_of_ends('Value', 'u', -FAST, FAST) + fault_of_ends('Value', 'v', -FAST, FAST)


def make_valid(r, turn):
    low = draw(r, -TOP, TOP, (0, -5))
    high = r.choice([low, TOP, min(TOP, low + 32_700), r.randint(low, TOP)])
    v = r.choice([low - 1, low, high, high + 1, (low + high) // 2, draw(r, -TOP, TOP), M])
    return {'v': v if v is None else max(-TOP, min(TOP, v)), 'lo': low, 'hi': high}


def look_at_valid(tags, q, got):
    v, low, high = q['v'], q['lo'], q['hi']
    for name, x in (('v', v), ('lo', low), ('hi', high)):
        ends(tags, name, x, -TOP, TOP)
    tags.add('v is missing' if v is None else 'v stays' if got['value'] is not None else 'v is below lo' if v < low else 'v is above hi')
    if low == high:
        tags.add('lo is hi')
    if v is not None:
        for there, name in ((v == low - 1, 'v is one below lo'), (v == low, 'v is lo'), (v == high, 'v is hi'), (v == high + 1, 'v is one above hi')):
            if there:
                tags.add(name)


VALID_CASES = [*both_ends('v', -TOP, TOP), *both_ends('lo', -TOP, TOP), *both_ends('hi', -TOP, TOP), 'v is missing', 'v stays',
               'v is below lo', 'v is above hi', 'lo is hi', 'v is one below lo', 'v is lo', 'v is hi', 'v is one above hi']


def low_above_high(r, q):
    q['hi'] = r.randint(-TOP, TOP - 1)
    q['lo'] = q['hi'] + 1


VALID_FAULTS = [
    *fault_of_ends('Value', 'v', -TOP, TOP), ('Value', 'lo -1,000,000,001', put('lo', -TOP - 1)),
    ('Value', 'hi 1,000,000,001', put('hi', TOP + 1)), ('Value', 'lo is hi + 1', low_above_high),
    ('Value', 'lo and hi are 1,000,000,001', lambda r, q: q.update(lo=TOP + 1, hi=TOP + 1)),
    ('Value', 'lo and hi are -1,000,000,001', lambda r, q: q.update(lo=-TOP - 1, hi=-TOP - 1))]


# ------------------------------------------------ the gaps in a series

def make_gaps(r, turn):
    n = r.choice([1, 2, 3, 3, 5, 8, 12])
    if turn % 40 == 0:
        n = 1_000
    steps = r.choice([(16,), (14,), (28, 30, 31), (120,), (1, 2, 4), (45, 46), (1, 100, 200, 400), (1,), (400,)])
    if n == 1_000:
        steps = r.choice([(16,), (30, 31), (1,)])
    days = [0]
    for _ in range(n - 1):
        days.append(days[-1] + r.choice(steps))
    first = r.choice([0, im.LAST_DAY - days[-1], r.randint(0, im.LAST_DAY - days[-1])])
    days = [first + d for d in days]
    pool = r.choice([range(-5, 6), range(-5, 6), (-TOP, TOP), range(-TOP, TOP + 1)])
    gaps = r.choice([0, 0.3, 0.5, 0.7, 0.9, 1]) if n < 1_000 else 0.5
    values = [M if r.random() < gaps else r.choice(pool) for _ in days]
    marks = least = M
    if r.random() < 0.5:
        marks, least = [r.choice((0, 2, 3, 5, 8, 10)) for _ in days], draw(r, 0, 10, (3, 6, 9))

    def distance():
        a, b = r.choice(days), r.choice(days)
        return max(0, min(400, r.choice([abs(a - b), abs(a - b), abs(a - b) + 1, abs(a - b) - 1, abs(a - b) - 1, 45, 0, 400])))

    if r.random() < 0.5:
        method = {'method': 'mean', 'before': distance(), 'after': distance(), 'reach': r.choice([M, M, 45, 401]), 'single': M}
    else:
        beside = r.choice([M, M, 45, -1])                # not looked at
        method = {'method': 'line', 'before': beside, 'after': beside, 'reach': distance(), 'single': r.choice(['copy', 'none'])}
    if turn % 20 == 1:                                   # the shortest and the longest line
        far = (1, 400)[turn // 20 % 2]
        days = [days[0] // 2, days[0] // 2 + far, days[0] // 2 + 2 * far]
        values, marks, least = [r.choice(pool), M, r.choice(pool)], M, M
        method = {'method': 'line', 'before': M, 'after': M, 'reach': far, 'single': r.choice(['copy', 'none'])}
    return {'days': days, 'values': values, 'marks': marks, 'least': least, **method, **scale(r)}


def look_at_gaps(tags, q, got):
    look_at_scale(tags, q)
    days, marks, least, kind = q['days'], q['marks'], q['least'], q['method']
    before, after, reach = q['before'], q['after'], q['reach']
    ends(tags, 'the number of dates', len(days), 1, 1000)
    ends(tags, 'the first date', days[0], 0, 84_005)
    ends(tags, 'the last date', days[-1], 0, 84_005)
    ends(tags, 'least', least, 0, 10)
    for name in ('before', 'after') if kind == 'mean' else ('reach',):
        ends(tags, name, q[name], 0, 400)
    other, name = (reach, '`mean`, `reach`') if kind == 'mean' else (before, '`line`, `before` and `after`')
    tags.add(name + (' not given' if other is None else ' in the range' if other == 45 else ' outside the range'))
    tags.add('no marks' if marks is None else 'marks')
    known = {}
    for i, (d, v) in enumerate(zip(days, q['values'])):
        ends(tags, 'a value', v, -TOP, TOP)
        if marks is not None:
            ends(tags, 'a mark', marks[i], 0, 10)
            side = 'below' if marks[i] < least else 'at' if marks[i] == least else 'above'
            tags.add(f'a mark {side} least' + (', no value' if v is None else ''))
            if v is not None and marks[i] < least:
                continue
        if v is not None:
            known[d] = v
    if len(known) == len(days):
        tags.add('no gap')
    if not known:
        tags.add('no known value')
    filled = False
    for t, (v, how, number) in zip(days, got['dates']):
        name = f'`{kind}`' + (f' `{q["single"]}`' if kind == 'line' and how in (2, 3, 5) else '')
        tags.add(f'`{kind}`, a value stays' if how == 0 else f'{name}, reason {how}' if how > 3 else f'{name}, way {how}')
        if how == 0:
            filled = False
            continue
        if filled:
            tags.add(f'`{kind}`, a gap beside a date that was filled')
        filled = how < 4
        if kind == 'mean':
            if how == 1:
                tags.add('the mean of ' + ('one value' if number == 1 else 'two values' if number == 2 else 'more values'))
            for there, what in ((t - before, 'exactly `before` days earlier'), (t - before - 1, 'one day more than `before` earlier'),
                                (t + after, 'exactly `after` days later'), (t + after - 1, 'one day less than `after` later')):
                if there in known and (there < t) == ('earlier' in what):
                    tags.add('a known value ' + what)
        else:
            for sign, side in ((-1, 'before'), (1, 'after')):
                nearest = min((abs(u - t) for u in known if (u - t) * sign > 0), default=None)
                if nearest is None:
                    tags.add(f'no known value {side}')
                elif nearest == reach:
                    tags.add(f'the next value {side} is exactly `reach` away')
                elif nearest == reach + 1:
                    tags.add(f'the next value {side} is one day more than `reach` away')
                if sum(0 < (u - t) * sign <= reach for u in known) > 1:
                    tags.add(f'several known values {side} within reach')
            if how == 1:
                ends(tags, 'a line over days', number, 2, 800)


GAPS_CASES = [
    *both_ends('the number of dates', 1, 1000), 'the first date is 0', 'the first date is 84,005', 'the last date is 0',
    'the last date is 84,005', *both_ends('least', 0, 10), *both_ends('before', 0, 400), *both_ends('after', 0, 400),
    *both_ends('reach', 0, 400), 'no marks', 'marks', *both_ends('a value', -TOP, TOP), *both_ends('a mark', 0, 10),
    *[f'a mark {side} least{more}' for side in ('below', 'at', 'above') for more in ('', ', no value')],
    *[f'{name} {n}' for name in ('`mean`, `reach`', '`line`, `before` and `after`') for n in ('not given', 'in the range', 'outside the range')],
    'no gap', 'no known value', '`mean`, a value stays', '`line`, a value stays', '`mean`, way 1', '`mean`, reason 4',
    '`line`, way 1', '`line` `copy`, way 2', '`line` `copy`, way 3', '`line` `none`, reason 5', '`line`, reason 4',
    '`mean`, a gap beside a date that was filled', '`line`, a gap beside a date that was filled', 'the mean of one value',
    'the mean of two values', 'the mean of more values', 'a known value exactly `before` days earlier',
    'a known value one day more than `before` earlier', 'a known value exactly `after` days later',
    'a known value one day less than `after` later',
    *[f'the next value {side} is {far} `reach` away' for side in ('before', 'after') for far in ('exactly', 'one day more than')],
    *[f'no known value {side}' for side in ('before', 'after')], *[f'several known values {side} within reach' for side in ('before', 'after')],
    *both_ends('a line over days', 2, 800), *SCALE_CASES, *HALVES]


def many_dates(n):
    def change(r, q):
        q['days'] = [50 * k + 2 for k in range(n)]
        q['values'] = [r.choice([M, 1])] * n
        if q['marks'] is not None:
            q['marks'] = [5] * n
    return change


def put_date(kind):
    """A fault in the first or the last date, or in the last two."""
    def change(r, q):
        days = q['days']
        if kind in ('equal', 'earlier') and len(days) == 1:
            many_dates(2)(r, q)
            days = q['days']
        if kind == 'low':
            days[0] = -1
        elif kind == 'high':
            days[-1] = im.LAST_DAY + 1
        elif kind == 'equal':
            days[-1] = days[-2]
        else:
            days[-1], days[-2] = days[-2], days[-1]
    return change


def put_mark(m, of_a_gap):
    def change(r, q):
        q['marks'] = q['marks'] or [5] * len(q['days'])
        q['least'] = 3
        k = r.randrange(len(q['days']))
        q['marks'][k] = m
        if of_a_gap:
            if not im.value_outside(q['values'][k], TOP):    # another fault stays
                q['values'][k] = M
        elif q['values'][k] is None:
            q['values'][k] = 4
    return change


def put_least(n):
    def change(r, q):
        q.update(marks=q['marks'] or [5] * len(q['days']), least=n)
    return change


def put_reach(**method):
    def change(r, q):
        q.update(before=M, after=M, reach=M, single=M)
        q.update(method)
    return change


GAPS_FAULTS = [
    ('Size', 'no date', many_dates(0)), ('Size', '1,001 dates', many_dates(1_001)), ('Date', 'a day -1', put_date('low')),
    ('Date', 'a day 84,006', put_date('high')), ('Date', 'two equal dates', put_date('equal')),
    ('Date', 'a date before the one before it', put_date('earlier')), ('Value', 'a value 1,000,000,001', one_of_the_values(TOP + 1)),
    ('Value', 'a value -1,000,000,001', one_of_the_values(-TOP - 1)),
    *[('Mark', f'a mark {m}' + (' of a gap' if gap else ''), put_mark(m, gap)) for m in (-1, 11) for gap in (False, True)],
    *[('Mark', f'least is {n}', put_least(n)) for n in (-1, 11)],
    *[('Reach', f'before {n}', put_reach(method='mean', before=n, after=45)) for n in (-1, 401)],
    *[('Reach', f'after {n}', put_reach(method='mean', before=45, after=n)) for n in (-1, 401)],
    *[('Reach', f'reach {n}', put_reach(method='line', reach=n, single='copy')) for n in (-1, 401)], *SCALE_FAULTS]


# ------------------------------------------------ all of them

KINDS = {                         # how to make one, how to look at it, its cases, its faults, the order of its refusals
    'windows': (make_windows, look_at_windows, WINDOWS_CASES, WINDOWS_FAULTS, ('Window', 'Zone', 'Size')),
    'images of a window': (make_times, look_at_times, TIMES_CASES, TIMES_FAULTS, ('Window', 'Zone', 'Size', 'Time')),
    'figure': (make_figure, look_at_figure, FIGURE_CASES, FIGURE_FAULTS, ('Size', 'Value', 'Percent', 'Scale')),
    'figure above another': (make_above, look_at_above, ABOVE_CASES, ABOVE_FAULTS, ('Size', 'Value', 'Percent', 'Scale')),
    'class': (make_class, look_at_class, CLASS_CASES, CLASS_FAULTS, ('Window', 'Zone', 'Size', 'Time', 'Class')),
    'month': (make_month, look_at_month, MONTH_CASES, MONTH_FAULTS, ('Window', 'Size', 'Image', 'Value', 'Least', 'Scale')),
    'difference': (make_difference, look_at_difference, DIFFERENCE_CASES, DIFFERENCE_FAULTS, ('Value',)),
    'speed': (make_speed, look_at_speed, SPEED_CASES, SPEED_FAULTS, ('Value',)),
    'valid': (make_valid, look_at_valid, VALID_CASES, VALID_FAULTS, ('Value',)),
    'gaps': (make_gaps, look_at_gaps, GAPS_CASES, GAPS_FAULTS, ('Size', 'Date', 'Value', 'Mark', 'Reach', 'Scale'))}


def refused_name(first, what):
    return f'refused, {first}: {what}'


def spoilers(kind):
    """What is built in to be refused: each fault, and each two refusals at once."""
    faults, order = KINDS[kind][3], KINDS[kind][4]
    single = [(name, refused_name(name, what), [f]) for name, what, f in faults]
    double = [(first, refused_name(first, 'before ' + second), None, second) for first, second in combinations(order, 2)]
    return single + double


def spoil(r, kind, q, plan):
    faults = KINDS[kind][3]
    if plan[2]:
        plan[2][0](r, q)
    elif kind == 'windows' and (plan[0], plan[3]) == ('Window', 'Size'):
        window_and_size(r, q)
    else:
        for name in (plan[0], plan[3]):                  # in this order, as the later faults keep the earlier
            r.choice([f for n, what, f in faults if n == name and what != 'no date'])(r, q)


def questions(kind, seed, count):
    """Each question with its answer and the names of its cases."""
    make, look = KINDS[kind][:2]
    plans = spoilers(kind)
    turn = 0                                             # counts the questions without a fault
    share = max(0.1, min(0.6, 21 * len(plans) / 2000))
    exact, halves = im.nearest, set()

    def watched(v):
        if v - v // 1 == im.Fraction(1, 2):
            halves.add(HALVES[v < 0])
        return exact(v)

    for i in range(count):
        r = random.Random(f'{seed} {kind} {i}')
        q, tags = make(r, turn), set()
        k = int(i * share)
        plan = plans[k % len(plans)] if int((i + 1) * share) > k else None
        if plan:
            spoil(r, kind, q, plan)
        turn += plan is None
        q = {'question': kind, **q}
        halves.clear()
        im.nearest = watched
        try:
            got = im.answer(q)
        finally:
            im.nearest = exact
        if plan:
            if got != {'refused': plan[0]}:
                sys.exit(f'{kind} {i}: {plan[1]} was built in, and the answer is {str(got)[:200]}')
            tags.add(plan[1])
        else:
            if 'refused' in got:
                sys.exit(f'{kind} {i}: refused with {got["refused"]} and no fault was built in')
            look(tags, q, got)
            tags |= halves
        yield q, got, tags


def cases(kind):
    return [*KINDS[kind][2], *[plan[1] for plan in spoilers(kind)]]


def main():
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    kinds = arguments[2:] or KINDS
    few = []
    for kind in kinds:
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
            low = seen[name] * 2000 < 20 * count
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low and name in names else ''))
            if low and name in names:
                few.append(f'{kind}: {name}')
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
