"""The arithmetic of one image at one pixel: a plain program for the words of
experiments/coverage/images/rule_5.md.

Every number is a whole number or a fraction; there is no floating-point number. `None` is the
mark for missing. `Refused` is raised where the rule refuses a question, with the name of the
refusal. `answer` takes a question as a dictionary, which README.md describes, and gives its
answer as one.
"""
from fractions import Fraction
from math import ceil, floor, isqrt

BILLION = 10**9
OFFSET = 10**12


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


def nearest(v):
    return floor(v + Fraction(1, 2))


# ------------------------------------------------ the refusals, in the order of section 1

def check(tests=(), bands=(), weights=(), plus=0, over=1, a=1, b=1):
    """A test is (v, mask, allowed), a band (x, lines, limits), a line (way, m, c, d) and
    limits 'none' or (lo, hi, under). What a question does not have is left at a value that
    is allowed."""
    for _, lines, limits in bands:
        for way, *_ in lines:
            one_of(way, ('forth', 'back'))
        if isinstance(limits, str):
            one_of(limits, ('none',))
    refuse_if(len(tests) > 4 or any(outside(len(allowed), 1, 16) for _, _, allowed in tests)
              or any(len(lines) > 3 for _, lines, _ in bands), 'Size')
    refuse_if(any(v is not None and outside(v, 0, 65_535) for v, _, _ in tests)
              or any(outside(v, 0, 65_535) for _, mask, allowed in tests for v in (mask, *allowed)), 'Test')
    refuse_if(any(x is not None and outside(x, -BILLION, BILLION) for x, _, _ in bands), 'Value')
    refuse_if(any(outside(m, 1, BILLION) or outside(c, -OFFSET, OFFSET) or outside(d, 1, BILLION)
                  for _, lines, _ in bands for _, m, c, d in lines), 'Line')
    refuse_if(any(outside(lo, -OFFSET, OFFSET) or outside(hi, -OFFSET, OFFSET) or lo > hi or outside(under, 1, BILLION)
                  for lo, hi, under in (limits for _, _, limits in bands if limits != 'none')), 'Limits')
    refuse_if(any(outside(w, -BILLION, BILLION) for w in weights) or outside(plus, -OFFSET, OFFSET)
              or outside(over, 1, BILLION), 'Weight')
    refuse_if(outside(a, 1, BILLION) or outside(b, 1, BILLION), 'Scale')


# ------------------------------------------------ section 2: is the pixel clear?

def look_at_tests(tests):
    """The reason and the parts."""
    parts = [None if v is None else v & mask for v, mask, _ in tests]
    if None in parts:
        return 1, parts
    if any(part not in allowed for part, (_, _, allowed) in zip(parts, tests)):
        return 2, parts
    return 0, parts


def clear(tests):
    check(tests)
    reason, parts = look_at_tests(tests)
    return {'reason': reason, 'parts': parts}


# ------------------------------------------------ section 3: the value of a band

def value_of(x, lines, limits):
    """The exact value, or None, and the reason."""
    if x is None:
        return None, 3
    y = Fraction(x)
    for way, m, c, d in lines:
        y = (m * y + c) / d if way == 'forth' else (d * y - c) / m
    if limits != 'none':
        lo, hi, under = limits
        if y < Fraction(lo, under) or y > Fraction(hi, under):
            return None, 4
    return y, 0


def band(x, lines, limits, a, b):
    check(bands=[(x, lines, limits)], a=a, b=b)
    y, reason = value_of(x, lines, limits)
    return {'value': None if reason else nearest(y * a / b), 'reason': reason}


def values_of(tests, bands, below):
    """Steps 1 to 3 of section 4: the values of all bands and 0, or None and the reason."""
    reason, _ = look_at_tests(tests)
    if reason:
        return None, reason
    found = [value_of(*each) for each in bands]
    reasons = {reason for _, reason in found}
    for reason in (3, 4):
        if reason in reasons:
            return None, reason
    values = [y for y, _ in found]
    if below == 'none' and min(values) < 0:
        return None, 5
    return values, 0


# ------------------------------------------------ section 4: an index of two bands

def index(tests, p, q, kind, below, zero, a, b):
    one_of(kind, ('difference', 'soil', 'modified', 'kernel'))
    one_of(below, ('none', 'use'))
    one_of(zero, ('none', 'zero'))
    check(tests, [p, q], a=a, b=b)
    values, reason = values_of(tests, [p, q], below)
    if reason:
        return {'answer': None, 'reason': reason}
    p, q = values
    if kind == 'modified':
        square = (2 * p + 1)**2 - 8 * (p - q)
        if square < 0:
            return {'answer': None, 'reason': 7}
        return {'answer': nearest_modified(p, square, a, b), 'reason': 0}
    under = p + q + (Fraction(1, 2) if kind == 'soil' else 0)
    if under == 0:
        return {'answer': 0 if zero == 'zero' else None, 'reason': 6}
    v = (p - q) / under
    if kind == 'kernel':
        return {'answer': nearest_tanh(v**2, a, b), 'reason': 0}
    if kind == 'soil':
        v *= Fraction(3, 2)
    return {'answer': nearest(v * a / b), 'reason': 0}


def nearest_modified(p, square, a, b):
    """The largest whole k with √square ≤ T, where T = 2p + 1 - (2k - 1) · b / a."""
    def holds(k):
        t = 2 * p + 1 - Fraction((2 * k - 1) * b, a)
        return t >= 0 and square <= t**2

    # the root, taken as a whole number of parts so small that k is off by one at most
    parts = 4 * a
    root = Fraction(isqrt(floor(square * parts**2)), parts)
    k = nearest((2 * p + 1 - root) * a / (2 * b))
    while not holds(k):
        k -= 1
    while holds(k + 1):
        k += 1
    return k


# ------------------------------------------------ the tanh, by whole numbers and bounds

def bounds_of_exponential(z, bits):
    """Two whole numbers L and H with L ≤ e^z · 2^bits ≤ H, for a fraction z from 0 to 256.

    z is halved nine times, so it is at most 1/2. There the series 1 + z + z²/2 + ... is cut
    where a term is below one unit: the rest is less than twice the first term left out, as
    each term is less than half of the one before. Every step rounds L down and H up. The
    result is squared nine times."""
    unit = 1 << bits
    small = z / 512
    low_z, high_z = floor(small * unit), ceil(small * unit)
    low, high, low_term, high_term, n = unit, unit, unit, unit, 0
    while high_term > 1:
        n += 1
        low_term = low_term * low_z // (unit * n)
        high_term = -(-high_term * high_z // (unit * n))
        low, high = low + low_term, high + high_term
    high += 2                                            # for the rest of the series
    for _ in range(9):
        low, high = low * low // unit, -(-high * high // unit)
    return low, high


def bounds_of_tanh(x, bits):
    """Fractions below and above tanh(x), for a fraction x > 0. The upper one can be tanh(x)
    itself only as 1, which is never reached."""
    if x > 128:                                          # 1 - tanh(x) < 2 · e^(-2x) < 2^-256
        return 1 - Fraction(1, 1 << 256), Fraction(1)
    low, high = bounds_of_exponential(2 * x, bits)
    unit = 1 << bits
    return Fraction(low - unit, low + unit), min(Fraction(1), Fraction(high - unit, high + unit))


def nearest_tanh(x, a, b):
    """nearest(tanh(x) · a / b) for a fraction x ≥ 0.

    The bounds are made closer until they decide. That comes to an end, as tanh(x) of a
    fraction x > 0 is no fraction. When the upper bound is 1, tanh(x) is below it."""
    if x == 0:
        return 0
    bits = 128
    while True:
        low, high = bounds_of_tanh(x, bits)
        first = nearest(low * a / b)
        last = ceil(high * a / b + Fraction(1, 2)) - 1   # the largest k with k - 1/2 below the upper bound
        if first >= last:
            return first
        bits *= 2


def may_be_undecided(question):
    """Whether the rule lets a program answer `M` with reason 8 here: some k + 1/2 lies within
    10^-30 of tanh(D²) · a / b. This program always gives k."""
    arguments = {name: v for name, v in question.items() if name != 'question'}
    if question['question'] != 'index' or question['kind'] != 'kernel' or index(**arguments)['reason']:
        return False
    a, b = question['a'], question['b']
    (p, q), _ = values_of(question['tests'], [question['p'], question['q']], question['below'])
    x = ((p - q) / (p + q))**2
    if x == 0:
        return False
    near = Fraction(1, 10**30)
    bits = 256
    while True:
        low, high = (v * a / b for v in bounds_of_tanh(x, bits))
        half = floor(high) + Fraction(1, 2)
        turns = [half - 1, half, half + 1]
        if any(high - near <= turn <= low + near for turn in turns):
            return True
        if all(turn < low - near or turn > high + near for turn in turns):
            return False
        bits *= 2


# ------------------------------------------------ section 5: a weighted sum of bands

def weighted_sum(tests, bands, plus, over, below, a, b):
    """A band is (weight, x, lines, limits)."""
    one_of(below, ('none', 'use'))
    refuse_if(outside(len(bands), 1, 8), 'Size')
    weights = [w for w, *_ in bands]
    bands = [each for _, *each in bands]
    check(tests, bands, weights, plus, over, a, b)
    values, reason = values_of(tests, bands, below)
    if reason:
        return {'answer': None, 'reason': reason}
    v = (sum(w * y for w, y in zip(weights, values)) + plus) / over
    return {'answer': nearest(v * a / b), 'reason': 0}


# ------------------------------------------------ a question and its answer

QUESTIONS = {'clear': clear, 'band': band, 'index': index, 'sum': weighted_sum}


def answer(question):
    """`question` has the name of the question under 'question', and the arguments of its
    function under their names. The answer is a dictionary, {'refused': name} for a refusal."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}
