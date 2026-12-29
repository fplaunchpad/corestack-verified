"""Made-up questions for from_stored.py, and what they reach.

    python made_up_stored.py [SEED [COUNT [KIND]]]
    python made_up_stored.py SEED COUNT KIND --write
    python made_up_stored.py --long [--write]

KIND is `figures` or `months`. Makes COUNT (default 2,000) questions of each kind and prints
how often each case occurs, with an error when a case of the list occurs less than 20 times in
2,000. With --write it prints one line of JSON for each question, with its answer. --long does
the same for the few questions of `long_lists`.

Each answer is worked out a second time by `figures_again` and `months_again`, which use
nothing of images.py and from_stored.py: other ways to find a window, a percentile and a
speed, the calendar of Python, and all that is refused in a question and not only the first.
The program stops at a difference, unless `check` is False.
"""
import copy
import json
import random
import sys
from collections import Counter
from datetime import date
from fractions import Fraction
from itertools import combinations
from math import isqrt

import from_stored
from made_up import WINDOWS_FAULTS

M = None
DAY = 86_400_000
LAST_DAY = 84_005
LAST_TIME = 10**13
BLOCK = 2000                                             # the plans are drawn for so many questions at once
LIMITS = ('no limit', 'limit2', 'other')
REASONS = ((1, 'no_image'), (2, 'no_value'), (3, 'none_kept'))
CASES_OF_A_FAULT = {'': 'other images', 'no image': 'no image', 'outside': 'all images are outside every window',
                    'unknown': 'no number but the faulty one is there'}


# ------------------------------------------------ the second way: what both kinds use

def number_of_day(y, m):
    return (date(y + (m - 1) // 12, (m - 1) % 12 + 1, 1) - date(1970, 1, 1)).days


def windows_again(way):
    """The windows, or the names of what is refused. The zone is not looked at here."""
    kind, *n = way
    wrong = set()
    if kind == 'one':
        if not 0 <= n[0] <= n[1] <= LAST_DAY:
            return None, {'Window'}
        return [(n[0], n[1])], wrong
    if kind == 'steps':
        a, b, step, length, by = n
        if not (0 <= a <= b <= LAST_DAY and 1 <= step <= 366 and 1 <= length <= 366):
            wrong.add('Window')
            if step < 1:
                return None, wrong
        begins = range(a, b + 1, step)
        if by == 'whole' and begins and begins[-1] + length > LAST_DAY:
            wrong.add('Window')
        if not 1 <= len(begins) <= 1000:
            wrong.add('Size')
        if wrong:
            return None, wrong
        ends = [(s, s + length) for s in begins]
        return {'cut': [(s, e if e < b else b) for s, e in ends], 'whole': ends, 'fit': [w for w in ends if not w[1] > b]}[by], wrong
    y, m, count = n if kind == 'months' else (n[0], 7, 1)
    months = 1 if kind == 'months' else 12
    if not (1 <= m <= 12 and 1970 <= y <= 2199) or count > 0 and 12 * y + m + months * count > 12 * 2199 + 12:
        wrong.add('Window')
    if not 1 <= count <= 1000:
        wrong.add('Size')
    if wrong:
        return None, wrong
    first = [number_of_day(y, m + months * k) for k in range(count + 1)]
    return list(zip(first, first[1:])), wrong


def nearest_again(v):
    v = Fraction(v)
    return (2 * v.numerator + v.denominator) // (2 * v.denominator)


def far(v, most):
    return v is not None and abs(v) > most


def range_faults(step, stored):
    """Whether a stored number, `lo` or `hi` is refused, for the figures."""
    most = 5 * 10**8 if step[0] == 'speed' else 10**9
    return any(far(v, most) for v in stored) or limits_of_valid(step)


def limits_of_valid(step):
    return step[0] == 'valid' and (far(step[1], 10**9) or far(step[2], 10**9) or step[1] > step[2])


def value_again(step, stored):
    if None in stored:
        return None
    if step[0] == 'nothing':
        return stored[0]
    if step[0] == 'valid':
        return stored[0] if stored[0] in range(step[1], step[2] + 1) else None
    x, y = stored
    if step[0] == 'speed':
        square = x**2 + y**2
        return isqrt(square - 1) + 1 if square else 0
    if min(x, y) < 0:
        return None
    if x == y == 0:
        return {'zero': 0, 'none': None}[step[1]]
    return nearest_again(10**6 * (1 - Fraction(2 * y, x + y)))


# ------------------------------------------------ the second way: figures

def section_3(values, what, p, limit2, choices):
    """The exact figure or None, reason, images, known, kept. `choices` are those of the three reasons."""
    known = [v for v in values if v is not None]
    kept = Counter(v for v in known if limit2 == 'no limit' or v > Fraction(limit2, 2))
    k = sum(kept.values())
    counts = (len(values), len(known), k)
    if 0 in counts:
        reason = counts.index(0) + 1
        return ({'none': None, 'zero': 0}[choices[reason - 1]], reason, *counts)
    total = sum(v * n for v, n in kept.items())
    if what == 'percentile':
        def at(place):                                   # the smallest value with so many values up to it
            up_to = 0
            for v in sorted(kept):
                up_to += kept[v]
                if up_to >= place:
                    return v
        if k * p % 100:
            exact = at(k * p // 100 + 1)
        else:
            exact = Fraction(at(max(1, k * p // 100)) + at(min(k, k * p // 100 + 1)), 2)
            if p in (0, 100):
                exact = {0: min, 100: max}[p](kept)
    else:
        exact = {'sum': total, 'count': k, 'mean': Fraction(total, k), 'largest': max(kept)}[what]
    return (Fraction(exact), 0, *counts)


def figures_again(q, tags):
    """The answer and all that is refused. The names of the cases are put into `tags`."""
    step, other, zone, images = q['step'], q.get('other'), q['zone'], q['images']
    found, wrong = windows_again(q['way'])
    if other and not 0 <= other['start'] <= other['end'] <= LAST_DAY:
        wrong.add('Window')
    if not -720 <= zone <= 840:
        wrong.add('Zone')
    by_day = {}                                          # by the day of the local clock
    values = []
    for t, *stored in images:
        values.append(None)
        by_day.setdefault((t + zone * 60_000) // DAY, []).append(len(values) - 1)
        if not 0 <= t <= LAST_TIME:
            wrong.add('Time')
        if range_faults(step, stored):
            wrong.add('Value')
    if limits_of_valid(step) or any(x != 'no limit' and far(x, 2 * 10**9) for x in (q.get('limit2', 'no limit'), other['limit2'] if other else 0)):
        wrong.add('Value')

    def of(window):
        return [i for day in range(*window) if day in by_day for i in by_day[day]]

    if len(images) > 100_000 or any(len(of(w)) > 10_000 for w in found or ()) or (
            other and other['start'] <= other['end'] and len(of((other['start'], other['end']))) > 10_000):
        wrong.add('Size')
    if any(x['what'] == 'percentile' and not 0 <= x['p'] <= 100 for x in (q, other) if x):
        wrong.add('Percent')
    if not (1 <= q['a'] <= 10**5 and 1 <= q['b'] <= 10**5):
        wrong.add('Scale')
    if wrong:
        return None, wrong

    values = [value_again(step, stored) for _, *stored in images]
    five = None
    if other:
        its = section_3([values[i] for i in of((other['start'], other['end']))], other['what'], other['p'], other['limit2'], ['none'] * 3)
        five = [None if its[0] is None else nearest_again(2 * its[0]), *its[1:]]
    limit2 = five[0] if other else q['limit2']
    choices = [q[name] for _, name in REASONS]
    answers, details = [], []
    for w in found:
        inside = of(w)
        if other and five[0] is None:
            answers.append([None, five[1], None, None, None])
            continue
        exact, reason, *counts = section_3([values[i] for i in inside], q['what'], q['p'], limit2, choices)
        given = exact if reason else nearest_again(exact * q['a'] / q['b'])
        answers.append([given, reason, *counts])
        details.append((w, inside, exact, reason))
    look_at_figures(tags, q, found, values, five, its if other else None, details, by_day)
    return {'windows': [list(w) for w in found], 'other': five, 'figures': answers}, wrong


# ------------------------------------------------ the cases of figures

WAYS = ['one', 'months', 'year', 'steps, `cut`', 'steps, `whole`', 'steps, `fit`']
FIGURE_WORDS = ['sum', 'count', 'mean', 'largest', 'percentile']
OTHER_WORDS = FIGURE_WORDS[2:]
SCALE_CASES = ['a is 1', 'a is 100,000', 'b is 1', 'b is 100,000']
HALVES = ['a half above 0 goes up', 'a half below 0 goes up']
BESIDE = {-1: 'one below', 0: 'at', 1: 'one above'}
EDGES = ['just before the first moment', 'at the first moment', 'at the last moment', 'just after the last moment']


def look_at_way(tags, way, found):
    tags.add('way ' + (f'steps, `{way[-1]}`' if way[0] == 'steps' else way[0]))
    tags.add({0: 'no window', 1: 'one window', 1000: '1,000 windows'}.get(len(found), 'several windows'))
    if any(s == e for s, e in found):
        tags.add('an empty window')
    if any(b[0] < a[1] for a, b in zip(found, found[1:])):
        tags.add('windows overlap')


WAY_CASES = [*['way ' + w for w in WAYS], 'no window', 'one window', 'several windows', '1,000 windows', 'an empty window', 'windows overlap']


def look_at_scale(tags, q, names, prefix=''):
    for name in names:
        if q[name] in (1, 100_000):
            tags.add(f'{prefix}{name} is {q[name]:,}')


def look_at_half(tags, v, prefix=''):
    if v.denominator == 2:
        tags.add(prefix + HALVES[v < 0])


def look_at_figures(tags, q, found, values, five, its, details, by_day):
    step, images, other = q['step'], q['images'], q.get('other')
    look_at_way(tags, q['way'], found)
    look_at_scale(tags, q, 'ab')
    for name, zone in (('zone is -720', -720), ('zone is 840', 840), ('zone is 0', 0)):
        if q['zone'] == zone:
            tags.add(name)
    name = step[0] + (f' `{step[1]}`' if step[0] == 'difference' else '')
    tags.add('step ' + name)
    for _, *stored in images[:200]:
        gone = [k for k, v in enumerate(stored) if v is None]
        if len(stored) == 1:
            tags.add(f'{name}, ' + ('the number is missing' if gone else 'the number is there'))
        else:
            tags.add(f'{name}, ' + {0: 'both are there', 2: 'both are missing'}.get(len(gone), f'the {"first" if gone == [0] else "second"} is missing'))
        if gone:
            continue
        if step[0] == 'difference':
            if min(stored) < 0:
                tags.add(f'difference, the {"first" if stored[0] < 0 else "second"} is below 0')
            elif sum(stored) == 0:
                tags.add(f'{name}, 0 and 0')
        if step[0] == 'speed':
            tags.add('speed, ' + ('whole' if isqrt(sum(v * v for v in stored))**2 == sum(v * v for v in stored) else 'rounded up'))
        if step[0] == 'valid':
            for place, v in (('one below lo', step[1] - 1), ('at lo', step[1]), ('at hi', step[2]), ('one above hi', step[2] + 1)):
                if stored[0] == v:
                    tags.add('valid, ' + place)
    if [t for t, *_ in images] != sorted(t for t, *_ in images):
        tags.add('the images are not in the order of time')
    if not images:
        tags.add('no image at all')
    for name, t in (('a time is 0', 0), ('a time is 10^13', LAST_TIME)):
        if any(image[0] == t for image in images):
            tags.add(name)

    windows = [('', w) for w in found[:200]] + ([('`other`: ', (other['start'], other['end']))] if other else [])
    times = {t for t, *_ in images}
    for prefix, (s, e) in windows:
        first, end = (day * DAY - q['zone'] * 60_000 for day in (s, e))
        if s < e:
            for case, t in zip(EDGES, (first - 1, first, end - 1, end)):
                if t in times:
                    tags.add(f'{prefix}an image {case}')
    if len(found) <= 200:
        for day in by_day:
            n = sum(s <= day < e for s, e in found)
            tags.add('an image is in ' + {0: 'no window', 1: 'one window'}.get(n, 'several windows'))
    if not other:
        limit = 'no limit' if q['limit2'] == 'no limit' else 'limit2'
    else:
        limit = '`other`'
        tags.add(f'`other` is a figure `{other["what"]}`')
        tags.add('`other` ' + ('without a limit' if other['limit2'] == 'no limit' else 'with its own limit'))
        if (other['start'], other['end']) in found:
            tags.add('`other` has one of the windows')
        if five[2] == 10_000:
            tags.add('`other`: 10,000 images')
        if five[0] is None:
            tags.add(f'`other` is missing, reason {five[1]}')
            for reason, choice in REASONS:
                tags.add(f'`other` is missing, `{choice}` is `{q[choice]}`')
            if images and any(day in by_day for s, e in found[:200] for day in range(s, e)):
                tags.add('`other` is missing, and a window has images')
        else:
            tags.add('`other` is a number' + (' with a half of the unit' if five[0] % 2 else ''))
            if its[0].denominator > 2 and other['what'] == 'mean':
                tags.add('`other`, a mean that is rounded')
    if other and five[0] is None:
        return
    tags.add('limit: ' + limit)
    if q['what'] == 'percentile':
        tags.update(f'p is {p}' for p in (0, 50, 100) if q['p'] == p)
    elif q['p'] is None or not 0 <= q['p'] <= 100:
        tags.add('p is not given or outside its range, another figure')
    for _, inside, exact, reason in details[:200]:
        if len(inside) == 10_000:
            tags.add('10,000 images in a window')
        if limit != 'no limit':
            limit2 = five[0] if other else q['limit2']
            for i in inside[:200]:
                if values[i] is not None and 2 * values[i] - limit2 in BESIDE:
                    tags.add(f'{limit}, twice a value is {BESIDE[2 * values[i] - limit2]} it')
                if other and values[i] is not None and values[i] > its[0] and 2 * values[i] <= limit2:
                    tags.add('`other`, a value above the exact mean is not above the rounded one')
        if reason:
            choice = dict(REASONS)[reason]
            tags.add(f'{limit}, reason {reason}, `{q[choice]}`')
        else:
            tags.add(f'{limit}, {q["what"]}')
            look_at_half(tags, exact * q['a'] / q['b'])


PAIR = ['both are there', 'the first is missing', 'the second is missing', 'both are missing']
SINGLE = ['the number is there', 'the number is missing']
STEP_NAMES = {'nothing': SINGLE, 'difference `none`': [*PAIR, '0 and 0'], 'difference `zero`': [*PAIR, '0 and 0'],
              'speed': [*PAIR, 'whole', 'rounded up'], 'valid': [*SINGLE, 'one below lo', 'at lo', 'at hi', 'one above hi']}
FIGURES_CASES = [
    *WAY_CASES, 'zone is -720', 'zone is 0', 'zone is 840', *['step ' + s for s in STEP_NAMES],
    *[f'{s}, {c}' for s, cases in STEP_NAMES.items() for c in cases],
    *[f'difference, the {n} is below 0' for n in ('first', 'second')], 'the images are not in the order of time', 'no image at all',
    'a time is 0', 'a time is 10^13', *[f'{o}an image {c}' for o in ('', '`other`: ') for c in EDGES],
    *[f'an image is in {n}' for n in ('no window', 'one window', 'several windows')],
    '10,000 images in a window', '`other`: 10,000 images',
    *[f'limit: {n}' for n in ('no limit', 'limit2', '`other`')],
    *[f'`other` is a figure `{w}`' for w in OTHER_WORDS], '`other` without a limit', '`other` with its own limit', '`other` has one of the windows',
    *[f'`other` is missing, reason {n}' for n in (1, 2, 3)],
    *[f'`other` is missing, `{c}` is `{w}`' for _, c in REASONS for w in ('none', 'zero')], '`other` is missing, and a window has images',
    '`other` is a number', '`other` is a number with a half of the unit', '`other`, a mean that is rounded',
    '`other`, a value above the exact mean is not above the rounded one',
    *[f'{n}, twice a value is {w} it' for n in ('limit2', '`other`') for w in BESIDE.values()],
    *[f'{n}, reason {k}, `{w}`' for n in ('no limit', 'limit2', '`other`') for k in (1, 2, 3) for w in ('none', 'zero')
      if n != 'no limit' or k < 3],
    *[f'{n}, {w}' for n in ('no limit', 'limit2', '`other`') for w in FIGURE_WORDS],
    'p is 0', 'p is 50', 'p is 100', 'p is not given or outside its range, another figure', *SCALE_CASES, *HALVES]


# ------------------------------------------------ to make a question: windows and scale

def make_scale(r):
    if r.random() < 0.4:                                 # halves are common
        return r.choice([1, 1, 3]), r.choice([2, 2, 4])
    return r.choice([1, 1, 2, 100, 1000, 100_000, r.randint(1, 100_000)]), r.choice([1, 1, 1, 2, 10, 100_000, r.randint(1, 100_000)])


def make_way(r, want):
    kind = want.get('way') or r.choice(WAYS)
    if want.get('special') == 'no window':
        a = r.randint(0, LAST_DAY - 30)
        return ['steps', a, a + r.randint(0, 9), r.randint(1, 9), r.randint(10, 30), 'fit']
    if want.get('special') == '1,000 windows':
        if r.random() < 0.3:
            return ['months', r.randint(1970, 2115), r.randint(1, 8), 1000]
        a, step = r.randint(0, 1000), r.randint(1, 20)
        return ['steps', a, a + 999 * step + r.randrange(step), step, r.randint(1, 30), r.choice(['cut', 'whole'])]
    if kind == 'one':
        start = r.choice([0, r.randint(0, LAST_DAY), LAST_DAY - r.randint(0, 40)])
        return ['one', start, min(LAST_DAY, start + r.choice([0, 1, 1, 2, 16, r.randint(1, 60)]))]
    if kind == 'months':
        if r.random() < 0.1:
            return ['months', 2199, 12 - (n := r.randint(1, 4)), n]
        return ['months', r.choice([1970, 2022, 2023, 2100, r.randint(1970, 2198)]), r.randint(1, 12), r.randint(1, 4)]
    if kind == 'year':
        return ['year', r.choice([1970, 2198, r.randint(1970, 2198)])]
    a, step = r.choice([0, r.randint(0, LAST_DAY - 400)]), r.choice([1, 2, 14, 16, r.randint(1, 60)])
    b = a + step * r.randint(0, 4) + r.choice([0, 0, r.randrange(step)])
    return ['steps', a, b, step, r.choice([1, 2, 16, 16, step, r.randint(1, 60)]), kind[8:-1]]


# ------------------------------------------------ to make a question: figures

def pool(r, step):
    """Some stored numbers that lie close together, so that ties are common."""
    kind = step[0]
    if kind == 'difference':
        few = [[r.randint(0, 5), r.randint(0, 5)] for _ in range(5)] + [[0, 0], [r.choice([-1, -10**9]), r.randint(0, 5)], [r.randint(0, 5), -1]]
        return few + [[10**9, r.choice([0, 1, 10**9])]] * (r.random() < 0.2)
    if kind == 'speed':
        k = r.choice([1, 2, 2_000_000])
        return [[3 * k, 4 * k], [-4 * k, 3 * k], [3 * k, 4 * k + 1], [r.randint(-3, 3), r.randint(-3, 3)], [0, 5 * k], [5 * k, 0]] + [
            [-5 * 10**8, 5 * 10**8]] * (r.random() < 0.2)
    c = step[1] + 1 if kind == 'valid' else r.choice([0, 0, 5, 1000, -7, 10**9 - 2, 2 - 10**9])
    few = [c + d for d in (-1, 0, 0, 1, 2)]
    if kind == 'valid':
        few += [step[1] - 1, step[1], step[2], step[2] + 1]
    return [[max(-10**9, min(10**9, v))] for v in few]


def make_step(r, name):
    if name == 'valid':
        lo = r.choice([0, -5, 1000, 10**9 - 3, -10**9, r.randint(-100, 100)])
        return ['valid', lo, min(10**9, lo + r.choice([0, 2, 3, 3, 4]))]
    if name.startswith('difference'):
        return ['difference', name[12:-1]]
    return [name]


def moment(r, window, zone):
    """A time of a window, often at one of its two ends."""
    first, end = (day * DAY - zone * 60_000 for day in window)
    t = r.choice([first - 1, first, first, end - 1, end - 1, end, *[r.randint(first, max(first, end - 1)) for _ in range(6)]])
    return max(0, t)


def inside_of(images, window, zone):
    return [i for i in images if window[0] <= (i[0] + zone * 60_000) // DAY < window[1]]


def make_figures(r, want):
    special, context = want.get('special'), want.get('context', '')
    way = make_way(r, want)
    found = windows_again(way)[0]
    zone = r.choice([0, 0, 330, -300, -720, 840, r.randint(-720, 840)])
    step = make_step(r, want.get('step') or r.choice(list(STEP_NAMES)))
    stored = pool(r, step)
    width = len(stored[0])
    choices = {name: r.choice(['none', 'zero']) for _, name in REASONS}
    what = want.get('what') or r.choice(FIGURE_WORDS)
    a, b = make_scale(r)
    q = {'question': 'figures from images', 'way': way, 'zone': zone, 'images': None, 'step': step, 'what': what,
         'p': r.choice([0, 0, 0, 50, 50, 100, 100, 100, 95, 25, r.randint(0, 100)]) if what == 'percentile' else r.choice([M, 50, 101, -1]),
         **choices, 'a': a, 'b': b}

    limit = want.get('limit') or r.choice(LIMITS)
    spans = found or [(way[1], way[1] + 9)]
    last = max(e for _, e in spans)
    window = r.choice(spans)
    if limit.startswith('other'):
        kind = r.choice(OTHER_WORDS)
        around = r.choice([(spans[0][0], last), window, (max(0, window[0] - r.randint(0, 20)), min(LAST_DAY, window[1] + r.randint(0, 20)))])
        if limit == 'other 1' and r.random() < 0.7:
            day = min(LAST_DAY, last + 3)
            around = r.choice([(day, day), (day, min(LAST_DAY, day + 2)), (window[0], window[0])])
        q['other'] = {'start': around[0], 'end': max(around), 'what': kind, 'p': r.choice([50, 50, 0, 95, 100, 25]) if kind == 'percentile'
                      else r.choice([M, 101]), 'limit2': 'no limit'}
    images = []
    if context == '' and special != 'no image':
        targets = spans + ([around] * len(spans) if limit.startswith('other') else [])
        gone = r.choice([0, 0.1, 0.3, 0.5])
        for _ in range(r.choice([1, 2, 4, 8, 12])):
            images.append([moment(r, r.choice(targets), zone), *[M if r.random() < gone else v for v in r.choice(stored)]])
    if context == 'outside' or context == '' and special != 'no image' and r.random() < 0.3:
        images += [[r.choice([LAST_TIME, (LAST_DAY + 2) * DAY + r.randrange(DAY)]), *r.choice(stored)] for _ in range(r.randint(1, 3))]
    if context == 'unknown':
        images = [[moment(r, r.choice(spans), zone), *[M] * width] for _ in range(r.randint(1, 5))]
    if context == '' and r.random() < 0.3:               # a window without a value
        for image in inside_of(images, r.choice(spans), zone):
            image[r.randint(1, width)] = M
    if limit == 'other 2':
        its = inside_of(images, around, zone)
        for image in its or images[:1]:
            image[r.randint(1, width)] = M
        if not its and around[0] < around[1]:
            images.append([max(0, around[0] * DAY - zone * 60_000), *[M] * width])
    if special in ('10,000 images', '10,000 images of other'):
        target = around if special.endswith('other') else window
        here = inside_of(images, target, zone)
        if target[0] < target[1]:
            t = target[0] * DAY + DAY // 2 - min(zone, 0) * 60_000 - max(zone, 0) * 30_000
            images += [[t, *r.choice(stored)] for _ in range(10_000 - len(here))]
    r.shuffle(images)
    q['images'] = images

    def limit_beside(images):
        values = [v for v in (value_again(step, i[1:]) for i in images[:50]) if v is not None] or [r.randint(-3, 3)]
        return max(-2 * 10**9, min(2 * 10**9, r.choice([2 * r.choice(values) + r.choice([-1, 0, 1]), 2 * min(values) - 1, 2 * max(values) + r.choice([0, 1])])))

    if limit == 'limit2':
        q['limit2'] = r.choice([limit_beside(images)] * 8 + [-2 * 10**9, 2 * 10**9])
    elif limit == 'no limit':
        q['limit2'] = 'no limit'
    elif limit == 'other 3':
        values = [v for v in (value_again(step, i[1:]) for i in inside_of(images, around, zone)) if v is not None]
        q['other']['limit2'] = 2 * max(values, default=0) + r.choice([0, 0, 1]) if values and max(values) < 10**9 else 2 * 10**9
    elif r.random() < 0.4:
        q['other']['limit2'] = limit_beside(images)
    if special in ('a mean', 'a median', 'below 0') and window[0] < window[1]:
        m, noon = r.randint(-50, 50), window[0] * DAY + DAY // 2 - zone * 30_000
        numbers = [m, m + 1]
        if special == 'a mean':                          # twice the mean ends on a half
            numbers += [m + 1, m + 1]
        if special == 'below 0':                         # and here the figure itself
            numbers = [-abs(m) - 1, -abs(m)]
            q.update(what=r.choice(['mean', 'percentile']), p=50, a=1, b=1)
        else:
            q['other'].update(what=special[2:].replace('median', 'percentile'), p=50, limit2='no limit', start=window[0], end=window[1])
        q.update(step=['nothing'], images=[[noon, v] for v in numbers])
        r.shuffle(q['images'])
        if q.get('limit2', 'no limit') != 'no limit':
            q['limit2'] = -200
    return q


# ------------------------------------------------ what is refused, for both kinds
# A fault is its refusal, its name, what the question needs, which contexts it can have, and how
# it is put in. `every` context but the ordinary one leaves the faulty argument without effect.

EVERY = ('', 'no image', 'outside', 'unknown')
AT_AN_IMAGE = ('', 'outside', 'unknown')


def put(*path_and_values):
    *path, name, values = path_and_values

    def change(r, q):
        for part in path:
            q = q[part]
        q[name] = r.choice(values)
    return change


def one_of_the_window_faults(kind):
    changes = [f for name, _, f in WINDOWS_FAULTS if name == 'Window']

    def change(r, q):
        while True:
            r.choice(changes)(r, q)
            q['way'] = list(q['way'])
            if q['way'][0] == kind:
                return
    return change


def count_of_windows(low):
    def change(r, q):
        a, step = r.randint(0, 1000), r.randint(1, 80)
        q['way'] = ['months', r.randint(1970, 2115), r.randint(1, 7), 0 if low else 1001] if low or r.random() < 0.4 else [
            'steps', a, a + 1000 * step + r.randrange(step), step, r.randint(1, 366), r.choice(['cut', 'whole', 'fit'])]
    return change


def too_many_images(of_other):
    def change(r, q):
        found = windows_again(q['way'])[0] or [(5, 9)]
        s, e = (q['other']['start'], q['other']['end']) if of_other else r.choice(found)
        if s < e:
            t = max(0, s * DAY - q['zone'] * 60_000)
            q['images'] = q['images'] + [[t, *r.choice(q['images'])[1:]]] * 10_001
    return change


def bad_time(t):
    def change(r, q):
        r.choice(q['images'])[0] = t
    return change


def bad_stored(place):
    def change(r, q):
        most = 5 * 10**8 if q['step'][0] == 'speed' else 10**9
        r.choice(q['images'])[1 + place] = r.choice([-1, 1]) * (most + r.choice([1, 1, 10**6]))
    return change


def bad_valid(place):
    def change(r, q):
        q['step'] = [['valid', -10**9 - 1, 5], ['valid', 5, 10**9 + 1], ['valid', 5, 4]][place]
    return change


FAR = [2 * 10**9 + 1, -2 * 10**9 - 1]
SCALES = [(name, v) for name in 'ab' for v in (0, 100_001)]
FIGURES_FAULTS = [
    *[('Window', f'the way `{k}`', {}, EVERY, one_of_the_window_faults(k)) for k in ('one', 'months', 'year', 'steps')],
    ('Window', '`other` from -1', {'limit': 'other'}, EVERY, put('other', 'start', [-1])),
    ('Window', '`other` to 84,006', {'limit': 'other'}, EVERY, put('other', 'end', [LAST_DAY + 1])),
    ('Window', '`other`, to is before from', {'limit': 'other'}, EVERY, lambda r, q: q['other'].update(start=r.randint(5, 900), end=4)),
    *[('Zone', f'zone {z}', {}, EVERY, put('zone', [z])) for z in (-721, 841)],
    ('Size', 'n is 0', {}, EVERY, count_of_windows(True)), ('Size', '1,001 windows', {}, EVERY, count_of_windows(False)),
    ('Size', '10,001 images in a window', {}, ('', 'unknown'), too_many_images(False)),
    ('Size', '10,001 images in the window of `other`', {'limit': 'other'}, ('', 'unknown'), too_many_images(True)),
    ('Time', 'a time -1', {}, ('', 'unknown'), bad_time(-1)), ('Time', 'a time 10^13 + 1', {}, AT_AN_IMAGE, bad_time(LAST_TIME + 1)),
    ('Value', 'the number of `nothing`', {'step': 'nothing'}, AT_AN_IMAGE, bad_stored(0)),
    ('Value', 'the number of `valid`', {'step': 'valid'}, AT_AN_IMAGE, bad_stored(0)),
    *[('Value', f'the {n} number of `{s[0]}`', {'steps': s[1]}, AT_AN_IMAGE, bad_stored(k)) for k, n in enumerate(('first', 'second'))
      for s in (('difference', ('difference `none`', 'difference `zero`')), ('speed', ('speed',)))],
    *[('Value', n, {'step': 'valid'}, EVERY, bad_valid(k)) for k, n in enumerate(('lo', 'hi', 'lo above hi'))],
    *[('Value', f'limit2 {v:,}', {'limit': 'limit2'}, EVERY, put('limit2', [v])) for v in FAR],
    *[('Value', f'limit2 of `other` {v:,}', {'limit': 'other'}, EVERY, put('other', 'limit2', [v])) for v in FAR],
    *[('Percent', f'p {p}', {'what': 'percentile'}, EVERY, put('p', [p])) for p in (-1, 101)],
    *[('Percent', f'p of `other` {p}', {'limit': 'other'}, EVERY, lambda r, q, p=p: q['other'].update(what='percentile', p=p)) for p in (-1, 101)],
    *[('Scale', f'{n} {v:,}', {}, EVERY, put(n, [v])) for n, v in SCALES]]


# ------------------------------------------------ months: the second way

def months_again(q, tags):
    weights, images, step, by = q['weights'], q['images'], q['step'], q['by']
    found, wrong = windows_again(q['way'])
    if len(images) > 1000 or not 1 <= len(weights) <= 1000:
        wrong.add('Size')
    end = 0                                              # the first day after the images so far
    for d, s, stored in images:
        if d < end or d > LAST_DAY or s not in range(1, 9):
            wrong.add('Image')
        end = d + s
        if any(far(v, 10**6) for v in stored):
            wrong.add('Value')
    if limits_of_valid(step):
        wrong.add('Value')
    if q['least'] not in range(1, 367):
        wrong.add('Least')
    if not all(1 <= q[n] <= 10**5 for n in ('a', 'b', 'cell_a', 'cell_b')):
        wrong.add('Scale')
    if weights and (min(weights) < 1 or max(weights) > 10**12):
        wrong.add('Weight')
    if wrong:
        return None, wrong
    values = [[value_again(step, [v]) for v in stored] for _, _, stored in images]
    cells, details = [], []
    for window in found:
        days = range(*window)
        belonging = []
        for k, (d, s, _) in enumerate(images):
            if by == 'start':
                c = s * (d in days)
            else:
                c = sum(day in days for day in range(d, d + s))
            if c:
                belonging.append((k, c, s))
        pixels, exacts = [], []
        for i in range(len(weights)):
            there = [(values[k][i], c, s) for k, c, s in belonging if values[k][i] is not None]
            n, covered = len(there), sum(c for _, c, _ in there)
            exact, reason = None, 0
            if not belonging:
                reason = 1
            elif not there:
                reason = 2
            elif by == 'days' and covered < q['least']:
                reason = 3
            else:
                exact = Fraction(sum(v * c * (840 // s) for v, c, s in there), 840)
                if q['what'] == 'mean':
                    exact = exact / (8 * n) if by == 'start' else exact / covered
            exacts.append(exact)
            pixels.append([None if reason else nearest_again(exact * q['a'] / q['b']), reason, n, covered])
        known = [i for i, exact in enumerate(exacts) if exact is not None]
        k = sum(weights[i] for i in known)
        cell = [None, 1, 0, 0, pixels]
        if known:
            total = sum(weights[i] * exacts[i] for i in known)
            cell = [nearest_again(total * q['cell_a'] / (k * q['cell_b'])), 0, len(known), k, pixels]
        cells.append(cell)
        details.append((window, exacts, cell, belonging))
    look_at_months(tags, q, found, details)
    return {'windows': [list(w) for w in found], 'cells': cells}, wrong


# ------------------------------------------------ the cases of months

def look_at_months(tags, q, found, details):
    look_at_way(tags, q['way'], found)
    look_at_scale(tags, q, 'ab')
    look_at_scale(tags, q, ('cell_a', 'cell_b'))
    alike = (q['a'], q['b']) == (q['cell_a'], q['cell_b'])
    tags.add('the scales are ' + ('alike' if alike else 'different'))
    tags.add('step ' + q['step'][0])
    weights, mode = q['weights'], f'`{q["by"]}`, `{q["what"]}`'
    tags.add({1: 'one pixel', 1000: '1,000 pixels'}.get(len(weights), 'several pixels'))
    if 1 in weights:
        tags.add('a weight is 1')
    if 10**12 in weights:
        tags.add('a weight is 10^12')
    tags.update({0: ['no image at all'], 1000: ['1,000 images']}.get(len(q['images']), []))
    if any(v is None for _, _, stored in q['images'] for v in stored):
        tags.add('a stored number is missing')
    if q['step'][0] == 'valid' and any(v is not None and not q['step'][1] <= v <= q['step'][2] for _, _, stored in q['images'] for v in stored):
        tags.add('`valid` takes a stored number away')
    if len(found) <= 200:
        used = Counter(k for *_, belonging in details for k, _, _ in belonging)
        for k in range(len(q['images'])):
            tags.add('an image is in ' + {0: 'no window', 1: 'one window'}.get(used[k], 'several windows'))
    scale = Fraction(q['cell_a'], q['cell_b'])
    for (s, e), exacts, (cell, reason, known, k, pixels), belonging in details[:200]:
        for d, span, _ in q['images']:
            if s < e and s - 9 < d < e:
                if d < s < d + span:
                    tags.add(f'`{q["by"]}`, an image begins before the window')
                if d < e < d + span:
                    tags.add(f'`{q["by"]}`, an image goes on after the window')
        reasons = {p[1] for p in pixels}
        tags.update(f'a pixel without a figure, reason {n}' for n in reasons - {0})
        if len(pixels) == 1 and reasons & {2, 3}:
            tags.add(f'one pixel with the reason {min(reasons)}, and the cell has 1')
        if len(reasons - {0}) > 1:
            tags.add('pixels without a figure for different reasons')
        if not known:
            tags.add('no pixel is known')
            continue
        tags.add('all pixels are known' if known == len(pixels) else 'some pixels are known')
        tags.add(mode)
        if any(p[3] == q['least'] for p in pixels) and q['by'] == 'days':
            tags.add('the days are exactly least')
        if any(p[3] < q['least'] for p in pixels if not p[1]) and q['by'] == 'start':
            tags.add('`start` with fewer days than least')
        there = [(w, x, p[0]) for w, x, p in zip(weights, exacts, pixels) if x is not None]
        exact = sum(w * x for w, x, _ in there) / k * scale
        look_at_half(tags, exact, 'the cell: ')
        if known > 1:
            below = (exact + Fraction(1, 2)) % 1         # how far above a half
            if exact.denominator == 2 and len({x for _, x, _ in there}) > 1:
                tags.add('the weights put the cell on a half')
            if 0 < below < Fraction(1, 10**6):
                tags.add('the weights put the cell just above a half')
            if below > 1 - Fraction(1, 10**6):
                tags.add('the weights put the cell just below a half')
            if nearest_again(sum(x for _, x, _ in there) / known * scale) != cell:
                tags.add('equal weights would give another figure')
            # from the figures of the pixels as they are given out, brought from one scale to the other
            if nearest_again(Fraction(sum(w * v for w, _, v in there), k) * scale * q['b'] / q['a']) != cell:
                tags.add('the pixels rounded first would give another figure' + (', the scales alike' if alike else ''))
        if known < len(pixels) and nearest_again(exact * k / sum(weights)) != cell:
            tags.add('the weights of all pixels in K would give another figure')


MONTHS_CASES = [
    *WAY_CASES, *SCALE_CASES, *['cell_' + c for c in SCALE_CASES], 'the scales are alike', 'the scales are different', 'step nothing', 'step valid',
    'one pixel', 'several pixels', '1,000 pixels', 'a weight is 1', 'a weight is 10^12', 'no image at all', '1,000 images',
    'a stored number is missing', '`valid` takes a stored number away', *[f'an image is in {n}' for n in ('no window', 'one window', 'several windows')],
    *[f'`{b}`, an image {c} the window' for b in ('start', 'days') for c in ('begins before', 'goes on after')],
    *[f'a pixel without a figure, reason {n}' for n in (1, 2, 3)], *[f'one pixel with the reason {n}, and the cell has 1' for n in (2, 3)],
    'pixels without a figure for different reasons', 'no pixel is known', 'some pixels are known', 'all pixels are known',
    *[f'`{b}`, `{w}`' for b in ('start', 'days') for w in ('total', 'mean')], 'the days are exactly least', '`start` with fewer days than least',
    *['the cell: ' + h for h in HALVES], *[f'the weights put the cell {p} a half' for p in ('on', 'just above', 'just below')],
    'equal weights would give another figure', 'the pixels rounded first would give another figure',
    'the pixels rounded first would give another figure, the scales alike', 'the weights of all pixels in K would give another figure']


# ------------------------------------------------ to make a question: months

def make_months(r, want):
    special, context = want.get('special'), want.get('context', '')
    way = make_way(r, want)
    found = windows_again(way)[0] or [(way[1], way[1] + 9)]
    step = ['valid', *r.choice([(0, 32_700), (-5, 5), (0, 0), (-10**9, 10**9), (1, 10**6)])] if (
        want.get('step') or r.choice(['valid', 'nothing'])) == 'valid' else ['nothing']
    count = 1000 if special == '1,000 pixels' else 1 if special == '1,000 images' or special == 'least' and r.random() < 0.5 else r.choice([1, 1, 2, 3, 4, 5])
    weights = [r.choice([1, 1, 2, 3, 10**12, r.randint(1, 100), r.randint(1, 10**12)]) for _ in range(count)]
    base = r.choice([0, 0, 8, 100, -40, 10**6 - 9, 9 - 10**6])
    gone = r.choice([0, 0, 0.2, 0.5])
    never = {i for i in range(count) if r.random() < r.choice([0, 0.3])}

    def stored():
        return [M if i in never or r.random() < gone else base + r.randint(-9, 9) for i in range(count)]

    day = max(0, r.choice(found[:4])[0] - r.choice([0, 3, 8, 20]))
    if special == '1,000 images':
        day = min(day, LAST_DAY - 8000)
    if context == 'outside':
        day = found[-1][1] + 9 if found[-1][1] + 60 < LAST_DAY else 0
        if r.random() < 0.5 and min(s for s, _ in found) > 60:
            day = 0
    images = []
    for _ in range(1000 if special == '1,000 images' else 0 if context == 'no image' or special == 'no image' else r.choice([1, 2, 5, 12]) if count < 9 else 2):
        s = r.choice([8, 8, 8, 5, r.randint(1, 8)])
        if day > LAST_DAY:
            break
        images.append([day, s, [M] * count if context == 'unknown' else stored()])
        day += s + r.choice([0, 0, 0, 0, r.randint(1, 9) * (special != '1,000 images')])
    a, b = make_scale(r)
    cell = (a, b) if r.random() < 0.5 else make_scale(r)
    by, what = want.get('by') or r.choice(['start', 'days']), r.choice(['total', 'mean'])
    q = {'question': 'months from images', 'way': way, 'weights': weights, 'images': images, 'step': step, 'by': by, 'what': what,
         'least': r.choice([1, 1, 8, r.randint(1, 31), 366 if by == 'start' else 5]), 'a': a, 'b': b, 'cell_a': cell[0], 'cell_b': cell[1]}
    if special == 'a half':                              # two values that are neighbours, and weights that are nearly the same
        start = r.choice([w[0] for w in found])
        w = r.randint(4 * 10**11, 10**12 - 1)
        v, c = r.choice([0, 999_900, -999_900]) + r.randint(-20, 20), r.choice([0, 1, 1, -1, -1])
        q.update(images=[[start, 8, [v, v + 1]]], weights=[w, w + c], step=['nothing'], by='start', what='total', a=1, b=1, cell_a=1, cell_b=1)
    if special == 'rounded':                             # as 44: k + 0.4 and k + 0.5, and the cell k + 0.45
        v = 10 * r.randint(-9, 9) + 4
        q.update(images=[[found[0][0], 8, [v, v + 1]]], weights=[weights[0]] * 2, step=['nothing'], by='start', what='total', a=1, b=10, cell_a=1, cell_b=10)
    if special == 'least':                               # exactly the days that a pixel has, or one more
        q['by'] = 'days'
        s, e = found[0]
        covered = [sum(max(0, min(d + n, e) - max(d, s)) for d, n, v in images if v[i] is not None) for i in range(count)]
        q['least'] = max(1, min(366, r.choice(covered) + r.choice([0, 1])))
    return q


def bad_image(kind):
    def change(r, q):
        k = r.randrange(len(q['images']))
        d, s, stored = q['images'][k]
        if kind == 'first':
            q['images'][0][0] = -1
        elif kind == 'last':
            q['images'][-1][0] = LAST_DAY + 1
        elif kind in (0, 9):
            q['images'][k][1] = kind
        else:
            later = {'one day': d + s - 1, 'same day': d, 'order': max(0, d - 8)}[kind]
            q['images'][k + 1:] = [[later, 8, list(stored)]]
    return change


def bad_number(r, q):
    stored = r.choice(q['images'])[2]
    if stored:                                           # there can be no pixel, when that is the other fault
        stored[r.randrange(len(stored))] = r.choice([-1, 1]) * (10**6 + r.choice([1, 1, 10**5]))


def bad_weight(w):
    def change(r, q):
        if q['weights']:
            q['weights'][r.randrange(len(q['weights']))] = w
    return change


def number_of_pixels(n):
    def change(r, q):
        q['weights'] = (q['weights'] * (n // len(q['weights']) + 1))[:n] if n else []
        for image in q['images']:
            image[2] = (image[2] * (n // len(image[2]) + 1))[:n] if n else []
    return change


def many_images(r, q):
    stored = r.choice(q['images'])[2] if q['images'] else [M] * len(q['weights'])
    first = r.randint(0, 5000)
    q['images'] = [[first + 8 * k, 8, list(stored)] for k in range(1001)]


MONTHS_FAULTS = [
    *[('Window', f'the way `{k}`', {}, EVERY, one_of_the_window_faults(k)) for k in ('one', 'months', 'year', 'steps')],
    ('Size', 'n is 0', {}, EVERY, count_of_windows(True)), ('Size', '1,001 windows', {}, EVERY, count_of_windows(False)),
    ('Size', '1,001 images', {}, ('', 'unknown'), many_images), ('Size', 'no pixel', {}, EVERY, number_of_pixels(0)),
    ('Size', '1,001 pixels', {}, EVERY, number_of_pixels(1001)),
    *[('Image', n, {}, AT_AN_IMAGE, bad_image(k)) for k, n in (
        ('first', 'a first day -1'), ('last', 'a first day 84,006'), (0, 'a span 0'), (9, 'a span 9'),
        ('one day', 'two overlap by one day'), ('same day', 'two of one day'), ('order', 'two in the wrong order'))],
    *[('Value', f'the number of `{s}`', {'step': s}, AT_AN_IMAGE, bad_number) for s in ('nothing', 'valid')],
    *[('Value', n, {'step': 'valid'}, EVERY, bad_valid(k)) for k, n in enumerate(('lo', 'hi', 'lo above hi'))],
    *[('Least', f'least {n}, `{by}`', {'by': by}, EVERY, put('least', [n])) for n in (0, 367) for by in ('start', 'days')],
    *[('Scale', f'{c}{n} {v:,}', {}, EVERY, put(c + n, [v])) for c in ('', 'cell_') for n, v in SCALES],
    ('Weight', 'a weight 0', {}, EVERY, bad_weight(0)), ('Weight', 'a weight 10^12 + 1', {}, EVERY, bad_weight(10**12 + 1))]


# ------------------------------------------------ all of them

SPECIAL = {'figures': {'no window': 25, '1,000 windows': 26, '10,000 images': 24, '10,000 images of other': 26, 'no image': 25, 'a mean': 30, 'a median': 10, 'below 0': 22},
           'months': {'no window': 25, '1,000 windows': 23, '1,000 pixels': 23, '1,000 images': 25, 'no image': 22, 'a half': 110, 'least': 100, 'rounded': 34}}
KINDS = {'figures': (make_figures, figures_again, FIGURES_CASES, FIGURES_FAULTS, ('Window', 'Zone', 'Size', 'Time', 'Value', 'Percent', 'Scale')),
         'months': (make_months, months_again, MONTHS_CASES, MONTHS_FAULTS, ('Window', 'Size', 'Image', 'Value', 'Least', 'Scale', 'Weight'))}
OF_A_REFUSAL = 84                                        # at least so many questions with one fault for each refusal
OF_A_FAULT = 21


OF_OTHER = ('a mean', 'a median', '10,000 images of other')


def towards(case):
    """What a question needs, so that it can have the case."""
    want = {'aim': case}
    for limit, name in zip(LIMITS, ('no limit', 'limit2', '`other`')):
        if case.startswith((name, 'limit: ' + name)):
            want['limit'] = limit
    if '`other` is missing' in case:
        want['limit'] = f'other {case[-1]}' if 'reason' in case else 'other 1'
    for word in FIGURE_WORDS:
        if case.endswith(', ' + word):
            want['what'] = word
    for way in WAYS:
        if case == 'way ' + way:
            want['way'] = way
    return want


def named(refusal, what):
    return f'refused, {refusal}: {what}'


def even(r, choices, n):
    """n of the choices, each nearly as often as the others, in a random order."""
    choices = list(choices)
    r.shuffle(choices)
    found = [choices[k % len(choices)] for k in range(n)]
    r.shuffle(found)
    return found


def plans(kind, seed, block):
    """What each of 2,000 questions is to be: (what the question needs, faults, names of cases)."""
    r = random.Random(f'{seed} {kind} plans {block}')
    _, _, _, faults, order = KINDS[kind]
    found = []
    for name in order:
        own = [f for f in faults if f[0] == name]
        n = max(OF_A_REFUSAL + 20 * (name == 'Size'), OF_A_FAULT * len(own))
        used = Counter()

        def rarest(choices):
            choice = min(choices, key=lambda c: (used[c], r.random()))
            used[choice] += 1
            return choice

        for fault in even(r, own, n):
            _, what, needs, contexts, _ = fault
            want = {k: v for k, v in needs.items() if k != 'steps'}
            want['context'] = rarest(contexts)
            if kind == 'figures':
                want['step'] = needs.get('step') or rarest(needs.get('steps') or list(STEP_NAMES))
                want['limit'] = needs.get('limit') or rarest(LIMITS)
            tags = [named(name, what), named(name, CASES_OF_A_FAULT[want['context']])]
            found.append((want, [fault], tags))
    for first, second in combinations(order, 2):
        for _ in range(OF_A_FAULT):
            found.append(({}, (first, second), [named(first, 'before ' + second)]))
    left = BLOCK - len(found)
    special = [name for name, n in SPECIAL[kind].items() for _ in range(n)]
    special += [None] * (left - len(special))
    r.shuffle(special)
    for name in special:
        found.append(({'special': name, **({'limit': 'other'} if name in OF_OTHER else {})}, [], []))
    r.shuffle(found)
    return found


def make_one(r, kind, plan):
    """A question of the plan. The faults that are built in are the only ones,
    which the second way says. For the case that the plan aims at it tries for a while."""
    make, again, _, faults, _ = KINDS[kind]
    want, wanted, _ = plan
    for attempt in range(400):
        needs, chosen = dict(want), wanted
        if isinstance(wanted, tuple):                    # two refusals at once
            chosen = [r.choice([f for f in faults if f[0] == name]) for name in wanted]
            for f in chosen:
                needs.update({k: v for k, v in f[2].items() if k != 'steps'})
                if 'steps' in f[2]:
                    needs['step'] = r.choice(f[2]['steps'])
            if any(needs[k] != v for f in chosen for k, v in f[2].items() if k != 'steps'):
                continue
        q = make(r, needs)
        if kind == 'figures' and ('images' not in q or any(f[1].startswith(('a time', 'the number', 'the first', 'the second', '10,001')) for f in chosen) and not q['images']):
            continue
        q = copy.deepcopy(q) if chosen else q
        for f in chosen:
            f[4](r, q)
        tags = set()
        result, wrong = again(q, tags)
        if wrong == {f[0] for f in chosen} and (want.get('aim') is None or want['aim'] in tags or attempt > 60):
            return q, result, wrong, tags
    raise AssertionError(f'no question for {plan}')


def compare(name, q, result, wrong, order, check):
    """The answer of from_stored.py. With `check` it has to be that of the second way."""
    got = from_stored.answer(q)
    if wrong:
        result = {'refused': min(wrong, key=order.index)}
    if check and got != result:
        sys.exit(f'{name}: from_stored.py gives {str(got)[:300]}, the second way {str(result)[:300]}, question {str(q)[:600]}')
    return got


def questions(kind, seed, count, check=True):
    """Each question with its answer and the names of its cases."""
    order = KINDS[kind][4]
    for i in range(count):
        if i % BLOCK == 0:
            of_block, seen = plans(kind, seed, i // BLOCK), Counter({name: 0 for name in KINDS[kind][2]})
        plan = of_block[i % BLOCK]
        if not plan[1] and plan[0]['special'] is None:   # it is made for the case that was seen least so far
            plan = (towards(min(seen, key=seen.get)), [], [])
        r = random.Random(f'{seed} {kind} {i}')
        q, result, wrong, tags = make_one(r, kind, plan)
        got = compare(f'{kind} {i}', q, result, wrong, order, check)
        if not wrong:
            seen.update(tags & seen.keys())
        yield q, got, set(plan[2]) if wrong else tags


def cases(kind):
    _, _, names, faults, order = KINDS[kind]
    contexts = {(f[0], c) for f in faults for c in f[3]}
    return [*names, *[named(f[0], f[1]) for f in faults], *[named(n, w) for n in order for c, w in CASES_OF_A_FAULT.items() if (n, c) in contexts],
            *[named(first, 'before ' + second) for first, second in combinations(order, 2)]]


def long_lists(check=True):
    """A few questions with the longest lists, as (question, answer, names)."""
    r = random.Random('long lists')
    figures = {'question': 'figures from images', 'way': ['steps', 0, 999, 1, 16, 'whole'], 'zone': 330, 'step': ['nothing'], 'what': 'percentile',
               'p': 50, 'no_image': 'none', 'no_value': 'zero', 'none_kept': 'none', 'a': 2, 'b': 1, 'limit2': 'no limit'}
    images = [[r.randrange(1100 * DAY), r.choice([M, r.randint(0, 99)])] for _ in range(100_000)]
    other = {'start': 0, 'end': 90, 'what': 'percentile', 'p': 95, 'limit2': 2}
    above = {k: v for k, v in figures.items() if k != 'limit2'}
    winds = [[r.randrange(1100 * DAY), r.randint(-9, 9), r.randint(-9, 9)] for _ in range(100_000)]
    two = [[r.randrange(2) * DAY, r.randint(0, 9)] for _ in range(19_000)] + [[2 * DAY, 5]] * 81_000
    pixels = {'question': 'months from images', 'way': ['months', 1970, 1, 3], 'weights': [r.randint(1, 10**12) for _ in range(1000)],
              'images': [[8 * k, 8, [r.randint(-99, 99) for _ in range(1000)]] for k in range(100)], 'step': ['valid', -90, 90], 'by': 'days', 'what': 'mean',
              'least': 28, 'a': 1000, 'b': 1, 'cell_a': 1000, 'cell_b': 1}
    for name, q in (
            ('figures, 100,000 images and 1,000 windows', {**figures, 'images': images}),
            ('figures, 100,000 images and `other`', {**above, 'images': images, 'other': other}),
            ('figures, 100,000 images, `speed`', {**figures, 'images': winds, 'step': ['speed'], 'what': 'mean', 'limit2': 10}),
            ('figures, 100,000 images, 81,000 of them on one day in no window', {**figures, 'zone': 0, 'way': ['one', 0, 2], 'images': two[:9000] + two[19_000:] + [[3 * DAY, 1]] * 10_000}),
            ('figures, 100,000 images, 81,000 of them on one day in a window', {**figures, 'zone': 0, 'way': ['one', 2, 3], 'images': two}),
            ('figures, 100,001 images', {**figures, 'images': images + [[0, 1]]}),
            ('figures, 100,001 images, and a time too large', {**figures, 'images': images + [[LAST_TIME + 1, 1]]}),
            ('figures, 100,001 images, and a zone too large', {**figures, 'zone': 841, 'images': images + [[0, 1]]}),
            ('figures, 100,001 images in no window', {**figures, 'way': ['one', 5, 5], 'images': [[0, M]] * 100_001}),
            ('months, 1,000 pixels and 100 images', pixels)):
        kind = name.split(',')[0]
        result, wrong = KINDS[kind][1](q, set())
        yield q, compare(name, q, result, wrong, KINDS[kind][4], check), {name}


def main():
    arguments = [a for a in sys.argv[1:] if not a.startswith('--')]
    write, few = '--write' in sys.argv, []
    if '--long' in sys.argv:
        for q, got, (name,) in long_lists():
            print(json.dumps([q, got]) if write else f'{name}: {got.get("refused", "an answer")}')
        return
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    for kind in arguments[2:] or KINDS:
        seen = Counter()
        for q, got, tags in questions(kind, seed, count):
            if write:
                print(json.dumps([q, got]))
            seen.update(tags)
        if write:
            continue
        print(f'\n{kind}, {count:,} questions')
        names = cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = name in names and seen[name] * 2000 < 20 * count
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
            if low:
                few.append(f'{kind}: {name}')
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
