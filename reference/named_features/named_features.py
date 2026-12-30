"""Waters, forests and places that are named, from the words of experiments/coverage/chains/rule_3.md, sections 1, 4 and 8.

answer(question) takes a dict and gives {'answer': ...} or {'refused': 'Argument', 'Size' or 'Range'}. README.md has the forms.
What a point in an outline and an area are is in reference/shape_chains/shape_chains.py.
"""
import os
import sys
from fractions import Fraction

sys.path.insert(1, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shape_chains'))
from shape_chains import THINGS, Refused, all_edges, ground_area, inside, nearest, need, need_corners, need_number, need_position, share_of, things

MILLION = 1_000_000


def turn(o, a, b):
    """Above 0 when o, a, b go against the clock."""
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull(points):
    """The corners of the smallest convex shape, against the clock."""
    points = sorted(set(points))
    halves = []
    for its in (points, points[::-1]):
        half = []
        for p in its:
            while len(half) > 1 and turn(half[-2], half[-1], p) <= 0:
                half.pop()
            half.append(p)
        halves += half[:-1]
    return halves


def disc(margin, corners):
    """D of the rule."""
    m, n, points = margin, corners, []
    for j in range(n):
        x, y = nearest(Fraction(m * (n * n - j * j), n * n + j * j)), nearest(Fraction(2 * m * n * j, n * n + j * j))
        for _ in range(4):
            points.append((x, y))
            x, y = -y, x
    return hull(points)


def widened(outline, margin, corners):
    """One convex shape for each edge."""
    d = disc(margin, corners)
    ends = {(tuple(min(edge)), tuple(max(edge))) for edge in all_edges(outline)}
    return [hull([(x + v, y + w) for x, y in edge for v, w in d]) for edge in sorted(ends)]


def in_convex(x, y, shape):
    """In it or on its border."""
    return all(turn(a, b, (x, y)) >= 0 for a, b in zip(shape, shape[1:] + shape[:1]))


def in_wide(x, y, outline, shapes):
    return inside(x, y, outline) or any(in_convex(x, y, shape) for shape in shapes)


def runs_through(p, q, shape):
    """Whether a piece of the edge with a length above 0 is in the convex shape or on its border."""
    low, high = Fraction(0), Fraction(1)
    for a, b in zip(shape, shape[1:] + shape[:1]):
        s, t = turn(a, b, p), turn(a, b, q)
        if s < 0 and t < 0 or s == t < 0:
            return False
        if s < 0:
            low = max(low, Fraction(s, s - t))
        elif t < 0:
            high = min(high, Fraction(s, s - t))
    return low < high


def box(corners):
    xs, ys = zip(*corners)
    return min(xs), min(ys), max(xs), max(ys)


def apart(a, b):
    return a[2] <= b[0] or b[2] <= a[0] or a[3] <= b[1] or b[3] <= a[1]


def shared(polygon, outline, shapes):
    """The area of the points that are in the polygon and in the wide outline. Shapes beside the polygon are left out."""
    corners = [corner for part in polygon for ring in part for corner in ring]
    if not corners:
        return Fraction(0)
    around = box(corners)
    near = [[[list(corner) for corner in shape]] for shape in shapes if not apart(around, box(shape))]
    return ground_area(polygon, outline + near)


def named(q):
    margin, order, least, top, unit = (q[name] for name in ('margin', 'order', 'least', 'top', 'unit'))
    outline, polygons, lines, places = (q[name] for name in ('outline', 'polygons', 'lines', 'places'))
    need_number(margin, 0, 10**13)
    need_number(q['round'], 1, 64)
    need('Argument', order in ('area', 'list'))
    need_number(least, 1, 10**17)
    need_number(top, 0, MILLION)
    need_number(unit, 1, 10**9)
    need('Size', all(len(its) <= MILLION for its in (polygons, lines, places)))
    need('Size', things([outline, *polygons]) + sum(1 + len(part) for parts in lines for part in parts) <= THINGS)
    need_corners([outline, *polygons, *([parts] for parts in lines)])
    for place in places:
        if place is not None:
            need_position(place)
    shapes = widened(outline, margin, q['round']) if margin else []
    for shape in shapes:
        for corner in shape:
            need_position(corner)
    areas = [shared(polygon, outline, shapes) for polygon in polygons]
    large = [i for i, area in enumerate(areas) if area >= least]
    if order == 'area':
        large.sort(key=lambda i: -areas[i])
    chosen = large[:top]
    cut = order == 'area' and 0 < top < len(large) and areas[large[top]] == areas[large[top - 1]]
    through = [any(p != r and (share_of(p, r, outline) > 0 or any(runs_through(p, r, shape) for shape in shapes)) for part in parts for p, r in zip(part, part[1:])) for parts in lines]
    return {'chosen': [[i + 1, nearest(areas[i]), nearest(areas[i] / unit)] for i in chosen], 'large': len(large), 'cut': int(cut), 'areas': [nearest(area) for area in areas],
            'lines': [int(v) for v in through], 'places': [None if place is None else int(in_wide(*place, outline, shapes)) for place in places]}


def answer(q):
    try:
        return {'answer': {'named': named}[q['question']](q)}
    except Refused as refused:
        return {'refused': str(refused)}
