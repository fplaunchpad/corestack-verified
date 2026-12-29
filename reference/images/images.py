"""One pixel over the dates of its images: a plain program for the words of
experiments/coverage/images/rule_1.md and rule_2.md.

Every number is a whole number or a fraction. `None` is the mark for missing. `Refused` is
raised where the rule refuses a question, with the name of the refusal. `answer` takes a
question as a dictionary, which README.md describes, and gives its answer as one.
"""
from collections import Counter
from fractions import Fraction
from math import floor, isqrt

LAST_DAY = 84_005                 # 31 December 2199
DAY = 86_400_000                  # milliseconds
MINUTE = 60_000
LAST_TIME = 10**13


class Refused(Exception):
    pass


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def one_of(word, words):
    """A word that is no choice makes no question of the rule, so it is no refusal."""
    if word not in words:
        raise ValueError(f'{word!r} is none of {words}')


def outside(v, low, high):
    return not low <= v <= high


def value_outside(v, most):
    return v is not None and outside(v, -most, most)


# ------------------------------------------------ rule 1, section 1: numbers

def nearest(v):
    return floor(v + Fraction(1, 2))


def check_scale(a, b):
    refuse_if(outside(a, 1, 100_000) or outside(b, 1, 100_000), 'Scale')


def scaled(v, a, b):
    return nearest(Fraction(v) * a / b)


def leap_years_up_to(y):
    return y // 4 - y // 100 + y // 400


def is_leap(y):
    return y % 4 == 0 and y % 100 != 0 or y % 400 == 0


def first_of_month(y, m):
    """The day on which month m of year y begins. Month 13 is January of the next year."""
    y, m = y + (m - 1) // 12, (m - 1) % 12
    lengths = (31, 29 if is_leap(y) else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)
    return 365 * (y - 1970) + leap_years_up_to(y - 1) - leap_years_up_to(1969) + sum(lengths[:m])


# ------------------------------------------------ rule 1, section 2: windows

def day_outside(day):
    return outside(day, 0, LAST_DAY)


def check_window(start, end):
    refuse_if(day_outside(start) or day_outside(end) or end < start, 'Window')


def check_zone(zone):
    refuse_if(outside(zone, -720, 840), 'Zone')


def check_month(y, m):
    refuse_if(outside(m, 1, 12) or outside(y, 1970, 2199), 'Window')


def windows(way, zone):
    """The windows as pairs of days. `way` is one of
    ('one', from, to), ('months', y, m, n), ('year', y), ('steps', A, B, S, L, end)."""
    kind, *numbers = way
    one_of(kind, ('one', 'months', 'year', 'steps'))
    if kind == 'one':
        start, end = numbers
        check_window(start, end)
        count, window = 1, lambda k: (start, end)
    elif kind == 'months':
        y, m, count = numbers
        check_month(y, m)
        refuse_if(count >= 1 and day_outside(first_of_month(y, m + count)), 'Window')
        window = lambda k: (first_of_month(y, m + k), first_of_month(y, m + k + 1))
    elif kind == 'year':
        y, = numbers
        check_month(y, 7)
        count, window = 1, lambda k: (first_of_month(y, 7), first_of_month(y + 1, 7))
        refuse_if(day_outside(window(0)[1]), 'Window')
    else:
        a, b, step, length, end_by = numbers
        one_of(end_by, ('cut', 'whole', 'fit'))
        check_window(a, b)
        refuse_if(outside(step, 1, 366) or outside(length, 1, 366), 'Window')
        count = (b - a) // step + 1                      # those that begin at or before B

        def window(k):
            start = a + k * step
            end = start + length
            return start, min(end, b) if end_by == 'cut' else end

        refuse_if(end_by == 'whole' and day_outside(window(count - 1)[1]), 'Window')
    check_zone(zone)
    refuse_if(outside(count, 1, 1_000), 'Size')
    found = [window(k) for k in range(count)]
    if kind == 'steps' and end_by == 'fit':
        found = [(start, end) for start, end in found if end <= b]
    return found


def is_in(time, start, end, zone):
    return start * DAY - zone * MINUTE <= time < end * DAY - zone * MINUTE


def check_times(times):
    refuse_if(any(outside(t, 0, LAST_TIME) for t in times), 'Time')


def images_of_window(times, start, end, zone):
    """The images are given by their times, and those in the window are returned in order."""
    check_window(start, end)
    check_zone(zone)
    refuse_if(len(times) > 100_000, 'Size')
    check_times(times)
    return sorted(t for t in times if is_in(t, start, end, zone))


# ------------------------------------------------ rule 1, section 3: a figure of a window

def percentile(kept, p):
    """The value of place p of 100 among the kept values."""
    in_order = sorted(kept)
    q, rest = divmod(len(in_order) * p, 100)
    if rest:
        return in_order[q]                               # the value with the number q + 1
    if p == 0:
        return in_order[0]
    if p == 100:
        return in_order[-1]
    return Fraction(in_order[q - 1] + in_order[q], 2)


NO_LIMIT = 'no limit'


def figure(values, what, limit2, no_image, no_value, none_kept, a, b, p=None):
    """`values` are those of the images of one window. `limit2` is a number or 'no limit'.
    `p` is looked at for `percentile` only."""
    one_of(what, ('sum', 'count', 'mean', 'largest', 'percentile'))
    for word in (no_image, no_value, none_kept):
        one_of(word, ('none', 'zero'))
    if limit2 is None or what == 'percentile' and p is None:
        raise ValueError('`limit2`, or `p` of a percentile, is not given')
    refuse_if(len(values) > 10_000, 'Size')
    refuse_if(any(value_outside(v, 10**9) for v in values) 
              or limit2 != NO_LIMIT and value_outside(limit2, 2 * 10**9), 'Value')
    refuse_if(what == 'percentile' and outside(p, 0, 100), 'Percent')
    check_scale(a, b)

    known = [v for v in values if v is not None]
    kept = [v for v in known if limit2 == NO_LIMIT or 2 * v > limit2]
    counts = {'images': len(values), 'known': len(known), 'kept': len(kept)}
    for reason, there, nothing in ((1, values, no_image), (2, known, no_value), (3, kept, none_kept)):
        if not there:
            return {'value': 0 if nothing == 'zero' else None, 'reason': reason, **counts}
    if what == 'sum':
        v = sum(kept)
    elif what == 'count':
        v = len(kept)
    elif what == 'mean':
        v = Fraction(sum(kept), len(kept))
    elif what == 'largest':
        v = max(kept)
    else:
        v = percentile(kept, p)
    return {'value': scaled(v, a, b), 'reason': 0, **counts}


def figure_above_another(other, values, what, no_image, no_value, none_kept, a, b, p=None):
    """`other` is the (value, reason) of another figure, given with `a` = 2 and `b` = 1. Its
    value is the limit. When it is missing, so is this figure, with the reason of the other."""
    value, reason = other
    if value is None and reason not in (1, 2, 3):
        raise ValueError('a missing answer has a reason from 1 to 3')
    own = figure(values, what, NO_LIMIT if value is None else value, no_image, no_value, none_kept, a, b, p)
    if value is None:
        return {'value': None, 'reason': reason, 'images': None, 'known': None, 'kept': None}
    return own


# ------------------------------------------------ rule 1, section 4: the most frequent class

def most_frequent_class(images, start, end, zone, tie):
    """`images` are pairs of a time and a class. The ranges of both hold for the images outside
    the window too."""
    one_of(tie, ('low', 'late', 'none'))
    check_window(start, end)
    check_zone(zone)
    refuse_if(len(images) > 100_000, 'Size')
    check_times(t for t, _ in images)
    refuse_if(any(c is not None and outside(c, 0, 255) for _, c in images), 'Class')

    inside = [(t, c) for t, c in images if is_in(t, start, end, zone)]
    voters = [(t, c) for t, c in inside if c is not None]
    if not voters:
        return {'class': None, 'reason': 2 if inside else 1, 'votes': 0, 'known': 0, 'leaders': 0}
    votes = Counter(c for _, c in voters)
    most = max(votes.values())
    leaders = [c for c in votes if votes[c] == most]
    reason = 0
    if len(leaders) == 1 or tie == 'low':
        winner = min(leaders)
    elif tie == 'late':
        of_leaders = [(t, c) for t, c in voters if votes[c] == most]
        latest = max(t for t, _ in of_leaders)
        winner = min(c for t, c in of_leaders if t == latest)
    else:
        winner, reason = None, 3
    return {'class': winner, 'reason': reason, 'votes': most, 'known': len(voters), 'leaders': len(leaders)}


# ------------------------------------------------ rule 1, section 5: images of several days

def month(way, images, by, what, least, a, b):
    """`way` is ('one', from, to) or ('months', y, m), which is one month. `images` are
    (first day, value, span). `least` has to be in its range with `start` too."""
    one_of(way[0], ('one', 'months'))
    one_of(by, ('start', 'days'))
    one_of(what, ('total', 'mean'))
    (start, end), = windows(way if way[0] == 'one' else (*way, 1), 0)
    refuse_if(len(images) > 1_000, 'Size')
    refuse_if(any(day_outside(d) or outside(s, 1, 8) for d, _, s in images)
              or any(d + s > later for (d, _, s), (later, _, _) in zip(images, images[1:])), 'Image')
    refuse_if(any(value_outside(v, 10**6) for _, v, _ in images), 'Value')
    refuse_if(outside(least, 1, 366), 'Least')
    check_scale(a, b)

    belonging = []                                       # (days that count, span, value)
    for d, v, s in images:
        if by == 'start':
            days = s if start <= d < end else 0
        else:
            days = max(0, min(d + s, end) - max(d, start))
        if days:
            belonging.append((days, s, v))
    known = [(days, s, v) for days, s, v in belonging if v is not None]
    if not known:
        return {'value': None, 'reason': 2 if belonging else 1, 'n': 0, 'days': 0}
    n, covered = len(known), sum(days for days, _, _ in known)
    if by == 'days' and covered < least:
        return {'value': None, 'reason': 3, 'n': n, 'days': covered}
    v = sum(Fraction(v * days, s) for days, s, v in known)
    if what == 'mean':
        v /= covered if by == 'days' else 8 * n
    return {'value': scaled(v, a, b), 'reason': 0, 'n': n, 'days': covered}


# ------------------------------------------------ rule 1, section 6: the value of one image

def difference(p, q, both):
    """`p` is the near value and `q` the red one."""
    one_of(both, ('none', 'zero'))
    refuse_if(value_outside(p, 10**9) or value_outside(q, 10**9), 'Value')
    if p is None or q is None or p < 0 or q < 0:
        return None
    if p + q == 0:
        return 0 if both == 'zero' else None
    return nearest(Fraction(10**6 * (p - q), p + q))


def speed(u, v):
    refuse_if(value_outside(u, 500_000_000) or value_outside(v, 500_000_000), 'Value')
    if u is None or v is None:
        return None
    square = u * u + v * v
    r = isqrt(square)
    return r if r * r == square else r + 1


def valid(v, lo, hi):
    refuse_if(value_outside(v, 10**9) or value_outside(lo, 10**9) or value_outside(hi, 10**9)
              or lo > hi, 'Value')
    return v if v is not None and lo <= v <= hi else None


# ------------------------------------------------ rule 2: the gaps in a series

def fill_gaps(days, values, method, a, b, marks=None, least=None, before=None, after=None, reach=None, single=None):
    """`before` and `after` belong to `mean`, `reach` and `single` to `line`, and those of the
    other method are not looked at. `marks` is None for a series without marks, which has no
    `least`. The answer has for each date (value, way or reason, number)."""
    one_of(method, ('mean', 'line'))
    if method == 'line':
        one_of(single, ('copy', 'none'))
    own = (before, after) if method == 'mean' else (reach,)
    if None in own or marks is not None and least is None:
        raise ValueError('an argument is not given')
    if len(values) != len(days) or marks is not None and len(marks) != len(days):
        raise ValueError('lists of different length')
    refuse_if(outside(len(days), 1, 1_000), 'Size')
    refuse_if(any(day_outside(d) for d in days) or any(e <= d for d, e in zip(days, days[1:])), 'Date')
    refuse_if(any(value_outside(v, 10**9) for v in values), 'Value')
    refuse_if(marks is not None and any(outside(m, 0, 10) for m in [*marks, least]), 'Mark')
    refuse_if(any(outside(n, 0, 400) for n in own), 'Reach')
    check_scale(a, b)

    known = {d: v for i, (d, v) in enumerate(zip(days, values))
             if v is not None and (marks is None or marks[i] >= least)}
    filled = []
    for t in days:
        if t in known:
            v, how, number = known[t], 0, 0
        elif method == 'mean':
            v, how, number = mean_beside(known, t, before, after)
        else:
            v, how, number = on_the_line(known, t, reach, single)
        filled.append((None if v is None else scaled(v, a, b), how, number))
    return filled


def mean_beside(known, t, before, after):
    used = [v for u, v in known.items() if t - before <= u < t + after]
    if not used:
        return None, 4, 0
    return Fraction(sum(used), len(used)), 1, len(used)


def on_the_line(known, t, reach, single):
    t1 = max((u for u in known if t - reach <= u < t), default=None)
    t2 = min((u for u in known if t < u <= t + reach), default=None)
    if t1 is None and t2 is None:
        return None, 4, 0
    if t1 is not None and t2 is not None:
        v1, v2 = known[t1], known[t2]
        return v1 + Fraction((v2 - v1) * (t - t1), t2 - t1), 1, t2 - t1
    if single == 'none':
        return None, 5, 0
    return (known[t1], 2, t - t1) if t2 is None else (known[t2], 3, t2 - t)


# ------------------------------------------------ a question and its answer

def in_a_dictionary(name, f):
    return lambda **arguments: {name: f(**arguments)}


QUESTIONS = {
    'windows': in_a_dictionary('windows', windows),
    'images of a window': in_a_dictionary('times', images_of_window),
    'figure': figure,
    'figure above another': figure_above_another,
    'class': most_frequent_class,
    'month': month,
    'difference': in_a_dictionary('value', difference),
    'speed': in_a_dictionary('value', speed),
    'valid': in_a_dictionary('value', valid),
    'gaps': in_a_dictionary('dates', fill_gaps),
}


def answer(question):
    """`question` has the name of the question under 'question', and the arguments of its
    function under their names. The answer is a dictionary, {'refused': name} for a refusal."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}
