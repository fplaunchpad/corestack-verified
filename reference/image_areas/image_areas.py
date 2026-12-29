"""Means and counts over the pixels of an area, image by image: a plain program for the words of
experiments/coverage/images/rule_3.md.

Every number is a whole number or a fraction. `None` is the mark for missing. `Refused` is
raised where the rule refuses a question, with the name of the refusal. `answer` takes a
question as a dictionary, which README.md describes, and gives its answer as one.
"""
from fractions import Fraction
from math import floor

MILLION = 1_000_000
MOST_PIXELS = 10_000_000
VALUE = 10**13


class Refused(Exception):
    pass


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def outside(v, low, high):
    return not low <= v <= high


def any_outside(numbers, low, high):
    """Whether a number that is there is outside the range. Equal numbers are looked at once."""
    return any(v is not None and outside(v, low, high) for v in set(numbers))


def nearest(v):
    return floor(v + Fraction(1, 2))


def bad_list(classes):
    return outside(len(classes), 1, 256)


# ------------------------------------------------ section 2: figures of groups of pixels

def share(part, whole):
    """In millionths."""
    return nearest(Fraction(MILLION * part, whole))


def mean(total, weight, a, b):
    return nearest(Fraction(total * a, weight * b))


def groups_of_pixels(weights, classes, groups, images, lo, hi, least, a, b):
    """`weights` and `classes` have an entry for each pixel, and so has each of `images`. A
    group is 'all' or a list of classes. The answer has [m, S, share] for each group, and
    [mean, reason, k, K, known share] for each group and each image."""
    n = len(weights)
    lists = [g for g in groups if g != 'all']
    if len(classes) != n or any(len(values) != n for values in images):
        raise ValueError('lists of different length')
    if any(isinstance(g, str) for g in lists):
        raise ValueError("a group is 'all' or a list of classes")
    refuse_if(n > MOST_PIXELS or outside(len(groups), 1, 300) or len(images) > 1_000
              or n * len(images) > 1_000_000_000 or any(bad_list(g) for g in lists), 'Size')
    refuse_if(any_outside(weights, 1, 10**12), 'Weight')
    refuse_if(any_outside(classes, 0, 255) or any(any_outside(g, 0, 255) for g in lists), 'Class')
    refuse_if(outside(lo, -VALUE, VALUE) or outside(hi, -VALUE, VALUE) or lo > hi, 'Limits')
    refuse_if(any(any_outside(values, -VALUE, VALUE) for values in images), 'Value')
    refuse_if(outside(least, 0, MILLION), 'Least')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**12), 'Scale')

    area = sum(weights)
    about_groups, figures = [], []
    for group in groups:
        members = [i for i in range(n) if group == 'all' or classes[i] is not None and classes[i] in group]
        weight = sum(weights[i] for i in members)
        about_groups.append([len(members), weight, share(weight, area) if n else None])
        figures.append([figure(weights, members, weight, values, lo, hi, least, a, b) for values in images])
    return {'n': n, 'W': area, 'open': sum(w for w, c in zip(weights, classes) if c is None),
            'groups': about_groups, 'figures': figures}


def figure(weights, members, weight, values, lo, hi, least, a, b):
    """Of one group, with its members and their weight, in one image."""
    known = [i for i in members if values[i] is not None and lo <= values[i] <= hi]
    of_known = sum(weights[i] for i in known)
    if not weights:
        reason = 1
    elif not members:
        reason = 2
    elif not known:
        reason = 3
    elif of_known * MILLION < least * weight:
        reason = 4
    else:
        reason = 0
    v = None if reason else mean(sum(weights[i] * values[i] for i in known), of_known, a, b)
    return [v, reason, len(known), of_known, share(of_known, weight) if members else None]


# ------------------------------------------------ section 3: rings around a point

NANO = 10**9
EAST, NORTH = 180 * NANO, 60 * NANO


def ring_of(east, north, inner, step, rings):
    """The number of the ring, or None. `east` and `north` are the distances in 10^-9 mm."""
    square = east**2 + north**2
    if square == 0 and inner == 0:
        return 1
    for k in range(1, rings + 1):
        if ((inner + (k - 1) * step) * NANO)**2 < square <= ((inner + k * step) * NANO)**2:
            return k
    return None


def code(ring, c, height, h, wanted):
    if ring is None:
        return 0
    if c is not None and c not in wanted:
        return 0
    if height is not None and h is not None and height >= h:
        return 0
    if c is None or height is None or h is None:
        return None
    return ring


def rings(px, py, h, kx, ky, inner, step, R, wanted, pixels):
    """`pixels` are (x, y, class, height). The answer has a code for each."""
    refuse_if(len(pixels) > MOST_PIXELS or outside(R, 1, 255) or bad_list(wanted), 'Size')
    refuse_if(outside(px, -EAST, EAST) or outside(py, -NORTH, NORTH), 'Point')
    refuse_if(outside(kx, 1, 112_000_000) or outside(ky, 1, 112_000_000), 'Degree')
    refuse_if(outside(inner, 0, 10_000_000) or outside(step, 1, 10_000_000), 'Ring')
    refuse_if(any(outside(x, -EAST, EAST) or outside(y, -NORTH, NORTH) for x, y, _, _ in pixels), 'Position')
    refuse_if(any_outside([c for _, _, c, _ in pixels], 0, 255) or any_outside(wanted, 0, 255), 'Class')
    refuse_if(any_outside([h, *(height for _, _, _, height in pixels)], -100_000, 1_000_000), 'Height')
    return {'codes': [code(ring_of((x - px) * kx, (y - py) * ky, inner, step, R), c, height, h, wanted)
                      for x, y, c, height in pixels]}


# ------------------------------------------------ a question and its answer

QUESTIONS = {'groups': groups_of_pixels, 'rings': rings}


def answer(question):
    """`question` has the name of the question under 'question', and the arguments of its
    function under their names. The answer is a dictionary, {'refused': name} for a refusal."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}
