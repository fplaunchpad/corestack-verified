"""Two figures of outlines, from the words of experiments/coverage/chains/rule_3.md, sections 1, 2, 3 and 8.

answer(question) takes a dict and gives {'answer': ...} or {'refused': 'Argument', 'Size', 'Range' or 'Centre'}. README.md has the forms.
The steps that rule_3.md takes from the same sections as rule_2.md are those of reference/shape_chains/shape_chains.py.
"""
import os
import sys
from fractions import Fraction
from math import isqrt

sys.path.insert(1, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shape_chains'))
from shape_chains import NANO, PI, THINGS, Refused, all_edges, ground_area, length_of, moments, nearest, need, need_corners, need_position, scaled, things

STORED = 10**14
# pi is between these two whole numbers over 10^90
LEAST_PI = int(PI.scaleb(90))
MOST_PI = LEAST_PI + 1


def side(east, north, axis):
    """The side from two differences, place less centre, of which only the sign counts."""
    if axis == 'centre' and (east == 0 or north == 0):
        return 0
    column = 0 if east == 0 else 1 if east > 0 else -1
    row = 0 if north == 0 else 1 if north > 0 else -1
    return {(0, 0): 0, (0, 1): 1, (1, 1): 2, (1, 0): 3, (1, -1): 4, (0, -1): 5, (-1, -1): 6, (-1, 0): 7, (-1, 1): 8}[column, row]


def sides(q):
    axis, watersheds, places = q['axis'], q['watersheds'], q['places']
    need('Argument', axis in ('centre', 'single'))
    need('Size', 1 <= len(watersheds) <= 1_000_000)
    need('Size', len(places) <= 1_000_000)
    need('Size', things(watersheds) <= THINGS)
    need_corners(watersheds)
    for place in places:
        if place is not None:
            need_position(place)
    a, x, y = moments([part for outline in watersheds for part in outline])
    found = []
    for place in places:
        if a <= 0:
            found.append([None, 5])
        elif place is None:
            found.append([None, 4])
        else:
            found.append([side(3 * a * place[0] - x, 3 * a * place[1] - y, axis), 0])
    return {'sides': found, 'centre': [nearest(Fraction(v, 3 * a * NANO)) for v in (x, y)] if a > 0 else None}


def hundredths(perimeter, area):
    """The largest k from 1 on with (2k - 1)² · pi · area · 10^6 <= 100 · perimeter², or 0. The perimeter is in thousandths of a mm, the area above 0."""
    roots = {isqrt(100 * perimeter**2 * 10**90 // (pi * area * 10**6)) for pi in (LEAST_PI, MOST_PI)}
    if len(roots) != 1:
        raise ArithmeticError('90 places of pi do not decide')
    return (roots.pop() + 1) // 2


def compactness(q):
    outline, stored = q['outline'], q['stored']
    need('Argument', q['area'] in ('stored', 'drawn'))
    need('Size', things([outline]) <= THINGS)
    need_corners([outline])
    need('Range', stored is None or 0 <= stored <= STORED)
    centre, kx, ky = scaled(outline)
    perimeter = sum(length_of(p, r, kx, ky) for p, r in all_edges(outline))
    area = stored if q['area'] == 'stored' else nearest(ground_area(outline))
    figure = [None, 4] if area is None else [None, 5] if area == 0 else [hundredths(perimeter, area), 0]
    return {'compactness': figure, 'perimeter': nearest(Fraction(perimeter, 1_000)), 'area': area, 'centre': centre, 'kx': kx, 'ky': ky}


SECTIONS = {'sides': sides, 'compactness': compactness}


def answer(q):
    try:
        return {'answer': SECTIONS[q['question']](q)}
    except Refused as refused:
        return {'refused': str(refused)}
