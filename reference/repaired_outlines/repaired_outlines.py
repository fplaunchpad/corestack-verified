"""The edges of repaired outlines, from the words of experiments/coverage/chains/rule_3.md, sections 1, 6 and 8.

answer(question) takes a dict and gives {'answer': ...} or {'refused': 'Argument', 'Size' or 'Range'}. README.md has the forms.
"""
import os
import sys
from fractions import Fraction

sys.path.insert(1, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shape_chains'))
from shape_chains import THINGS, Refused, edges_of, need, need_corners, things


def direction_of(ring):
    return 1 if sum(ax * by - bx * ay for (ax, ay), (bx, by) in edges_of(ring)) > 0 else -1


def turns_beside(ring, x, y, ahead):
    """The edges that go up less those that go down, of those that count for a point very near to x, y.

    The point is x, y moved by nothing worth naming to the west or east (-1, 1) or to the south or north (-2, 2).
    """
    turns = 0
    for (ax, ay), (bx, by) in edges_of(ring):
        north_a, north_b = (ay >= y, by >= y) if ahead == -2 else (ay > y, by > y)
        if north_a == north_b:
            continue
        at = (bx - ax) * (y - ay) - (x - ax) * (by - ay)
        at = at if by > ay else -at
        if at > 0 or at == 0 and ahead == -1:
            turns += 1 if north_b else -1
    return turns


def is_in(outline, fill, turns):
    """Whether a point is in the repaired shape, from its turns for each ring of each part."""
    if fill == 'odd':
        return any(sum(its) % 2 for its in turns)
    if fill == 'round':
        return any(its and its[0] != 0 and not any(its[1:]) for its in turns)
    return sum((1 if n == 0 else -1) * direction * t for part, its in zip(outline, turns) for n, (direction, t) in enumerate(zip(part, its))) >= 1


def pieces_of(edges):
    """The edges cut where others meet them. Each piece once, from its lower to its higher end."""
    pieces = set()
    boxes = [(min(a[0], b[0]), min(a[1], b[1]), max(a[0], b[0]), max(a[1], b[1])) for a, b in edges]
    for (a, b), one in zip(edges, boxes):
        ux, uy = b[0] - a[0], b[1] - a[1]
        cuts = {Fraction(0), Fraction(1)}
        for (c, d), other in zip(edges, boxes):
            if other[0] > one[2] or other[2] < one[0] or other[1] > one[3] or other[3] < one[1]:
                continue
            s, t = ux * (c[1] - a[1]) - uy * (c[0] - a[0]), ux * (d[1] - a[1]) - uy * (d[0] - a[0])
            if s == t == 0:
                cuts |= {Fraction((x - a[0]) * ux + (y - a[1]) * uy, ux * ux + uy * uy) for x, y in (c, d)}
            elif s * t <= 0:
                k = Fraction(s, s - t)
                x, y = c[0] + k * (d[0] - c[0]), c[1] + k * (d[1] - c[1])
                cuts.add(Fraction(x - a[0]) / ux if ux else Fraction(y - a[1]) / uy)
        cuts = sorted(k for k in cuts if 0 <= k <= 1)
        ends = [(a[0] + k * ux, a[1] + k * uy) for k in cuts]
        pieces |= {(min(pair, key=low), max(pair, key=low)) for pair in zip(ends, ends[1:])}
    return pieces


def low(corner):
    """By the latitude, then the longitude."""
    return corner[1], corner[0]


def repaired(outline, fill):
    """The edges, each a pair of corners, a corner a pair of fractions."""
    border = []
    directions = [[direction_of(ring) for ring in part] for part in outline]
    for a, b in pieces_of([(tuple(a), tuple(b)) for part in outline for ring in part for a, b in edges_of(ring) if a != b]):
        x, y = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
        # b is north of a, or level with it and to the east
        ways = (-1, 1) if b[1] > a[1] else (2, -2)
        left, right = (is_in(directions, fill, [[turns_beside(ring, x, y, way) for ring in part] for part in outline]) for way in ways)
        if left != right:
            border.append((a, b) if left else (b, a))
    begins, ends = {}, {}
    for a, b in border:
        begins.setdefault(a, []).append(b)
        ends.setdefault(b, []).append(a)

    def straight(p):
        if len(begins[p]) != 1 or len(ends[p]) != 1:
            return False
        (a,), (b,) = ends[p], begins[p]
        return (p[0] - a[0]) * (b[1] - p[1]) == (p[1] - a[1]) * (b[0] - p[0])

    found = []
    for a, b in border:
        if straight(a):
            continue
        while straight(b):
            b = begins[b][0]
        found.append((a, b))
    return sorted(found, key=lambda edge: (low(edge[0]), low(edge[1])))


def written(corner):
    return [[v.numerator, v.denominator] for v in corner]


def all_repaired(q):
    fill, outlines = q['fill'], q['outlines']
    need('Argument', fill in ('odd', 'round', 'side'))
    there = [outline for outline in outlines if outline is not None]
    need('Size', len(outlines) <= 1_000_000)
    need('Size', things(there) <= THINGS)
    need_corners(there)
    lines = []
    for outline in outlines:
        edges = [] if outline is None else repaired(outline, fill)
        lines.append([1 if outline is None else 0 if edges else 2, [[written(a), written(b)] for a, b in edges]])
    return {'outlines': lines, 'remain': [n for n, (reason, _) in enumerate(lines, 1) if reason == 0]}


def answer(q):
    try:
        return {'answer': {'repaired': all_repaired}[q['question']](q)}
    except Refused as refused:
        return {'refused': str(refused)}
