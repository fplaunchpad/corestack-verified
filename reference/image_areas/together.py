"""Sections 2 and 3 of the rule put together: a plain program for section 3b of
experiments/coverage/images/rule_3.md.

`answer` takes a question as a dictionary, which README.md describes, and gives its answer as
one. Section 3b uses the rules of sections 2 and 3 unchanged, so the figures are those of
image_areas.py. What is written here is the order of the refusals, which map belongs to which
image, and the area in another unit.
"""
from fractions import Fraction

import image_areas as ia
from image_areas import MILLION, MOST_PIXELS, VALUE, Refused, any_outside, bad_list, nearest, outside, refuse_if


def series_with_maps(weights, maps, groups, images, names, lo, hi, least, a, b, unit_a, unit_b):
    """`maps` are lists of classes with an entry for each pixel. `names` has the number of a map,
    from 1, for each image. The answer has for each map its `open` and [m, S, share, S'] for each
    group, and for each image and each group [mean, reason, k, K, known share]."""
    n = len(weights)
    if any(len(entries) != n for entries in [*maps, *images]) or len(names) != len(images):
        raise ValueError('lists of different length')
    lists = [g for g in groups if g != 'all']
    if any(isinstance(g, str) for g in lists):
        raise ValueError("a group is 'all' or a list of classes")
    refuse_if(n > MOST_PIXELS or outside(len(groups), 1, 300) or len(images) > 1_000 or n * len(images) > 10**9
              or outside(len(maps), 1, 1_000) or n * len(maps) > 10**9 or any(bad_list(g) for g in lists), 'Size')
    refuse_if(any_outside(weights, 1, 10**12), 'Weight')
    refuse_if(any(any_outside(classes, 0, 255) for classes in [*maps, *lists]), 'Class')
    refuse_if(outside(lo, -VALUE, VALUE) or outside(hi, -VALUE, VALUE) or lo > hi, 'Limits')
    refuse_if(any(any_outside(values, -VALUE, VALUE) for values in images), 'Value')
    refuse_if(outside(least, 0, MILLION), 'Least')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**12), 'Scale')
    refuse_if(any_outside(names, 1, len(maps)), 'Map')
    refuse_if(outside(unit_a, 1, 10**9) or outside(unit_b, 1, 10**12), 'Unit')

    about_maps, figures = [], [None] * len(images)
    for number, classes in enumerate(maps, 1):
        its = [t for t, name in enumerate(names) if name == number]
        got = ia.groups_of_pixels(weights, classes, groups, [images[t] for t in its], lo, hi, least, a, b)
        about_maps.append({'open': got['open'],
                           'groups': [[m, S, part, nearest(Fraction(S * unit_a, unit_b))] for m, S, part in got['groups']]})
        for place, t in enumerate(its):
            figures[t] = [of_group[place] for of_group in got['figures']]
    return {'n': n, 'W': sum(weights), 'maps': about_maps, 'figures': figures}


def groups_of_rings(px, py, h, kx, ky, inner, step, R, wanted, pixels, weights, groups, images, lo, hi, least, a, b):
    """`pixels` are (x, y, class, height). The answer is that of `groups_of_pixels`."""
    if len(pixels) != len(weights):
        raise ValueError('two numbers of pixels')
    codes = ia.rings(px, py, h, kx, ky, inner, step, R, wanted, pixels)['codes']
    return ia.groups_of_pixels(weights, codes, groups, images, lo, hi, least, a, b)


QUESTIONS = {'maps': series_with_maps, 'ring_groups': groups_of_rings}


def answer(question):
    """As `answer` of image_areas.py, for the two questions of section 3b."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}
