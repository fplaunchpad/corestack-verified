"""From the stored numbers of the images to the figures: section 6b of
experiments/coverage/images/rule_1.md, put together from the functions of images.py.

`answer` takes a question as a dictionary, which README.md describes, and gives its answer
as one, {'refused': name} for a refusal. `None` is the mark for missing.
"""
from bisect import bisect_left
from fractions import Fraction

import images as im
from images import one_of, outside, refuse_if, value_outside

FIGURES = ('sum', 'count', 'mean', 'largest', 'percentile')
NUMBERS = {'nothing': 1, 'difference': 2, 'speed': 2, 'valid': 1}    # stored numbers of an image


def check_step(step, allowed):
    """A step is a list: ['nothing'], ['difference', both], ['speed'] or ['valid', lo, hi]."""
    one_of(step[0], allowed)
    if step[0] == 'valid':
        im.valid(None, *step[1:])                        # `lo` and `hi` are looked at without an image too


def value_of(step, stored):
    kind, *arguments = step
    if kind == 'nothing':
        refuse_if(value_outside(*stored, 10**9), 'Value')
        return stored[0]
    return {'difference': im.difference, 'speed': im.speed, 'valid': im.valid}[kind](*stored, *arguments)


def check_limit(limit2):
    refuse_if(limit2 != im.NO_LIMIT and value_outside(limit2, 2 * 10**9), 'Value')


def check_percent(what, p):
    if what == 'percentile' and p is None:
        raise ValueError('`p` of a percentile is not given')
    refuse_if(what == 'percentile' and outside(p, 0, 100), 'Percent')


def five(figure):
    return [figure[name] for name in ('value', 'reason', 'images', 'known', 'kept')]


def figures(way, zone, images, step, what, no_image, no_value, none_kept, a, b, p=None, limit2=None, other=None):
    """`images` are [time, stored number] or [time, first, second]. There is `limit2` or
    `other`, a dictionary with `start`, `end`, `what`, `p` and `limit2`."""
    one_of(what, FIGURES)
    one_of(step[0], tuple(NUMBERS))
    for word in (no_image, no_value, none_kept):
        one_of(word, ('none', 'zero'))
    if (limit2 is None) == (other is None):
        raise ValueError('one of `limit2` and `other` is given')
    if any(len(image) != 1 + NUMBERS[step[0]] for image in images):
        raise ValueError('an image has a time and the stored numbers of its step')
    if other is not None:
        one_of(other['what'], ('mean', 'largest', 'percentile'))
        im.check_window(other['start'], other['end'])
    found = im.windows(way, zone)
    refuse_if(len(images) > 100_000, 'Size')

    in_order = sorted(images, key=lambda image: image[0])
    times = [image[0] for image in in_order]

    def places(start, end):
        """Where the images of a window begin and end in the order of time."""
        first, last = (bisect_left(times, day * im.DAY - zone * im.MINUTE) for day in (start, end))
        refuse_if(last - first > 10_000, 'Size')
        return first, last

    of_windows = [places(*window) for window in found]
    of_other = places(other['start'], other['end']) if other else None
    im.check_times(times)
    check_step(step, tuple(NUMBERS))
    values = [value_of(step, stored) for _, *stored in in_order]
    check_limit(other['limit2'] if other else limit2)
    check_percent(what, p)
    if other:
        check_percent(other['what'], other['p'])
    im.check_scale(a, b)

    limit = None
    if other:
        first, last = of_other
        limit = im.figure(values[first:last], other['what'], other['limit2'], 'none', 'none', 'none', 2, 1, other['p'])
    answers = []
    for first, last in of_windows:
        rest = (values[first:last], what)
        choices = (no_image, no_value, none_kept, a, b, p)
        answers.append(im.figure_above_another((limit['value'], limit['reason']), *rest, *choices) if other
                       else im.figure(*rest, limit2, *choices))
    return {'windows': [list(window) for window in found], 'other': five(limit) if other else None,
            'figures': [five(answer) for answer in answers]}


# A span is from 1 to 8 days, and 840 can be divided by each of them. So 840 times a total is
# a whole number, and `month` gives it without rounding.
WHOLE = 840


def months(way, weights, images, step, by, what, least, a, b, cell_a, cell_b):
    """`images` are [first day, span, [a stored number for each pixel]]."""
    one_of(step[0], ('nothing', 'valid'))
    one_of(by, ('start', 'days'))
    one_of(what, ('total', 'mean'))
    if any(len(stored) != len(weights) for _, _, stored in images):
        raise ValueError('an image has a stored number or M for each pixel')
    found = im.windows(way, 0)
    refuse_if(len(images) > 1_000 or outside(len(weights), 1, 1_000), 'Size')
    refuse_if(any(im.day_outside(d) or outside(s, 1, 8) for d, s, _ in images)
              or any(d + s > later for (d, s, _), (later, _, _) in zip(images, images[1:])), 'Image')
    refuse_if(any(value_outside(v, 10**6) for _, _, stored in images for v in stored), 'Value')
    check_step(step, ('nothing', 'valid'))
    refuse_if(outside(least, 1, 366), 'Least')
    im.check_scale(a, b)
    im.check_scale(cell_a, cell_b)
    refuse_if(any(outside(w, 1, 10**12) for w in weights), 'Weight')

    images = [(d, s, [value_of(step, [v]) for v in stored]) for d, s, stored in images]
    cells = []
    for start, end in found:
        near = [image for image in images if start - 8 < image[0] < end]
        pixels, total, weight, known = [], Fraction(0), 0, 0
        for i, w in enumerate(weights):
            own = im.month(('one', start, end), [(d, stored[i], s) for d, s, stored in near],
                           by, 'total', least, WHOLE, 1)
            n, covered, value = own['n'], own['days'], None
            if own['reason'] == 0:
                exact = Fraction(own['value'], WHOLE)
                if what == 'mean':
                    exact /= covered if by == 'days' else 8 * n
                value = im.scaled(exact, a, b)
                total, weight, known = total + w * exact, weight + w, known + 1
            pixels.append([value, own['reason'], n, covered])
        cell = im.scaled(total / weight, cell_a, cell_b) if known else None
        cells.append([cell, 0 if known else 1, known, weight, pixels])
    return {'windows': [list(window) for window in found], 'cells': cells}


QUESTIONS = {'figures from images': figures, 'months from images': months}


def answer(question):
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except im.Refused as why:
        return {'refused': str(why)}
