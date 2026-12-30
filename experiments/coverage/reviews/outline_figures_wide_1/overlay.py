#!/usr/bin/env python3
"""Section 4 of experiments/coverage/chains/rule_3.md, written from its words alone and by another method than the program: no strips of latitude are cut out of the shapes.
All sides of the polygon, of the outline and of the pieces of the margin are cut at each other. A piece of a side counts when just one of its two flanks is in both shapes,
and the area is the sum of the integrals of x dy along these pieces (Green), with the factor K of their latitude. All numbers are exact.

answer(question) gives ('refused', name) or a dictionary. A question is a dictionary with margin, round, order ('area' or 'list'), least, top, unit, outline, polygons, lines, places."""
import functools
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import floor

getcontext().prec = 60
DEGREE = 10 ** 15; STRIP = 10 ** 13


def nearest(v): return floor(F(v) + F(1, 2))


# ---- the area of a cell of a strip
def arctangent_of_part(n):
    total, power, k = Decimal(0), Decimal(1) / n, 0
    while power > Decimal(10) ** -58: total += (-power if k % 2 else power) / (2 * k + 1); power /= n * n; k += 1
    return total


PI = 4 * (4 * arctangent_of_part(5) - arctangent_of_part(239))
FLAT = 1 / Decimal('298.257223563'); SQUARE = FLAT * (2 - FLAT); ECC = SQUARE.sqrt()


def sine(x):
    total, term, k = Decimal(0), x, 1
    while abs(term) > Decimal(10) ** -58: total += term; term *= -x * x / ((k + 1) * (k + 2)); k += 2
    return total


def zone(t):
    e = ECC * t; total, power, k = Decimal(0), e, 1
    while abs(power) > Decimal(10) ** -58: total += power / k; power *= e * e; k += 2
    return (t / (1 - SQUARE * t * t) + total / ECC) / 2


@functools.lru_cache(None)
def cell(j):
    s, n = (sine(Decimal(k) / 100 * PI / 180) for k in (j, j + 1))
    v = 10 ** 4 * PI / 180000 * Decimal(6378137) ** 2 * (1 - SQUARE) * (zone(n) - zone(s))
    return int((v + Decimal('0.5')).to_integral_value(rounding='ROUND_FLOOR'))


# ---- the margin
def hull(points):
    points = sorted(set(points))
    if len(points) < 3: return points
    def chain(row):
        out = []
        for p in row:
            while len(out) > 1 and (out[-1][0] - out[-2][0]) * (p[1] - out[-2][1]) - (out[-1][1] - out[-2][1]) * (p[0] - out[-2][0]) <= 0: out.pop()
            out.append(p)
        return out[:-1]
    return chain(points) + chain(points[::-1])


def disc(m, n):
    out = []
    for j in range(n):
        x, y = nearest(F(m * (n * n - j * j), n * n + j * j)), nearest(F(2 * m * n * j, n * n + j * j))
        for _ in range(4): out.append((x, y)); x, y = -y, x
    return hull(out)


def edges(ring): return [(p, ring[(i + 1) % len(ring)]) for i, p in enumerate(ring)]


def pieces(outline, m, n):
    if m == 0: return []
    d = disc(m, n)
    return sorted({tuple(hull([(c[0] + x, c[1] + y) for c in e for x, y in d])) for part in outline for ring in part for e in edges(ring)})


# ---- points. One has the form (x, y, q): the point (x / q, y / q)
def odd(row, x, y, q, flank):
    """Is the point in an odd number of the rings with these edges? flank 0: the point itself, 1 and -1: just east and just west of it."""
    count = 0
    for (ax, ay), (bx, by) in row:
        if (ay * q > y) != (by * q > y):
            side = (bx - ax) * (y - ay * q) - (x - ax * q) * (by - ay)
            if by < ay: side = -side
            count += side > 0 or side == 0 and flank < 0
    return count % 2 == 1


def closed_in(piece, x, y, q):
    return all((b[0] - a[0]) * (y - a[1] * q) - (b[1] - a[1]) * (x - a[0] * q) >= 0 for a, b in edges(piece))


class Shape:
    """The parts of an outline, each with its edges and the box around them, and the pieces of the margin."""
    def __init__(self, outline, margin=()):
        self.parts = [row for part in outline if (row := [e for ring in part for e in edges(ring)])]
        self.margin = list(margin); self.all = self.parts + [edges(p) for p in margin]
        self.boxes = [box(row) for row in self.all]
        self.edges = [(e, box([e])) for row in self.all for e in row]

    def flank(self, x, y, q, side):
        return any(w * q <= x <= e * q and s * q <= y <= n * q and odd(row, x, y, q, side) for row, (w, s, e, n) in zip(self.all, self.boxes))

    def holds(self, x, y, q):
        k = len(self.parts)
        return any(odd(row, x, y, q, 0) for row in self.parts) or any(w * q <= x <= e * q and s * q <= y <= n * q and closed_in(p, x, y, q) for p, (w, s, e, n) in zip(self.margin, self.boxes[k:]))


def box(row):
    xs, ys = [p[0] for e in row for p in e], [p[1] for e in row for p in e]
    return min(xs), min(ys), max(xs), max(ys)


def meet(a, b): return a[0] <= b[2] and b[0] <= a[2] and a[1] <= b[3] and b[1] <= a[3]


def cuts(first, others, strips):
    """The shares of the way along the edge `first` at which it meets another edge, or a border of a strip."""
    (ax, ay), (bx, by) = first; rx, ry = bx - ax, by - ay; at = {F(0), F(1)}; mine = box([first])
    for (c, d), around in others:
        if not meet(mine, around): continue
        sx, sy, ux, uy = d[0] - c[0], d[1] - c[1], c[0] - ax, c[1] - ay; below = rx * sy - ry * sx
        if below:
            t, u = ux * sy - uy * sx, ux * ry - uy * rx
            if below < 0: t, u, below = -t, -u, -below
            if 0 <= t <= below and 0 <= u <= below: at.add(F(t, below))
        elif ux * ry == uy * rx:
            for px, py in (c, d):
                t = F(px - ax, rx) if rx else F(py - ay, ry)
                if 0 <= t <= 1: at.add(t)
    if strips and ry: at.update(F(k * STRIP - ay, ry) for k in range(min(ay, by) // STRIP + 1, (max(ay, by) - 1) // STRIP + 1))
    return sorted(at)


def shared_area(polygon, wide):
    """The area of the points in both, in cm2."""
    if not polygon.edges: return F(0)
    around = (min(b[0] for b in polygon.boxes), min(b[1] for b in polygon.boxes), max(b[2] for b in polygon.boxes), max(b[3] for b in polygon.boxes))
    here = polygon.edges + [e for e in wide.edges if meet(e[1], around)]; seen = set(); total = F(0)
    for e, _ in dict.fromkeys(here):
        (ax, ay), (bx, by) = e
        if ay == by: continue
        at = cuts(e, here, True)
        for s, t in zip(at, at[1:]):
            m = (s + t) / 2; q = m.denominator; x, y = ax * q + (bx - ax) * m.numerator, ay * q + (by - ay) * m.numerator
            east, west = (polygon.flank(x, y, q, k) and wide.flank(x, y, q, k) for k in (1, -1))
            if east == west: continue
            key = F(x, q), F(y, q)
            if key in seen: continue
            seen.add(key); total += (key[0] if west else -key[0]) * abs((t - s) * (by - ay)) * cell(y // (q * STRIP))
    return total * 100000 / DEGREE ** 2


def line_inside(line, wide):
    for part in line:
        for a, b in zip(part, part[1:]):
            if a == b: continue
            at = cuts((a, b), wide.edges, False)
            for s, t in zip(at, at[1:]):
                m = (s + t) / 2; q = m.denominator
                if wide.holds(a[0] * q + (b[0] - a[0]) * m.numerator, a[1] * q + (b[1] - a[1]) * m.numerator, q): return 1
    return 0


# ---- the question
def refusal(q):
    whole = lambda v, low, high: type(v) is int and low <= v <= high
    if not (whole(q['margin'], 0, 10 ** 13) and whole(q['round'], 1, 64) and q['order'] in ('area', 'list') and whole(q['least'], 1, 10 ** 17)
            and whole(q['top'], 0, 10 ** 6) and whole(q['unit'], 1, 10 ** 9)): return 'Argument'
    if any(len(q[k]) > 10 ** 6 for k in ('polygons', 'lines', 'places')): return 'Size'
    outlines = [q['outline'], *q['polygons']]
    if sum(1 + sum(1 + len(r) for r in p) for o in outlines for p in o) + sum(1 + len(p) for line in q['lines'] for p in line) > 10 ** 8: return 'Size'
    fits = lambda p, m=0: abs(p[0]) + m <= 180 * DEGREE and abs(p[1]) + m <= 60 * DEGREE
    if not (all(fits(c, q['margin']) for p in q['outline'] for r in p for c in r) and all(fits(c) for o in q['polygons'] for p in o for r in p for c in r)
            and all(fits(c) for line in q['lines'] for p in line for c in p) and all(p is None or fits(p) for p in q['places'])): return 'Range'


def answer(q):
    why = refusal(q)
    if why: return 'refused', why
    wide = Shape(q['outline'], pieces(q['outline'], q['margin'], q['round']))
    areas = [shared_area(Shape(p), wide) for p in q['polygons']]
    large = [i for i, a in enumerate(areas) if a >= q['least']]; order = q['order'] == 'area'
    row = sorted(large, key=lambda i: -areas[i]) if order else large
    top = q['top']; chosen = row[:top]
    return dict(chosen=[(i + 1, nearest(areas[i]), nearest(areas[i] / q['unit'])) for i in chosen], large=len(large),
                cut=int(order and 0 < top < len(row) and areas[row[top]] == areas[row[top - 1]]), areas=[nearest(a) for a in areas],
                lines=[line_inside(line, wide) for line in q['lines']], places=[None if p is None else int(wide.holds(*p, 1)) for p in q['places']])


# ---- the examples of the rule
if __name__ == '__main__':
    d = lambda v: nearest(F(str(v)) * DEGREE)
    def rect(w, s, e, n): return [[(d(w), d(s)), (d(e), d(s)), (d(e), d(n)), (d(w), d(n))]]
    def ask(**more):
        q = dict(margin=0, round=16, order='area', least=10 ** 8, top=5, unit=10 ** 7, outline=[rect(78, 13.5, 78.01, 13.51)], polygons=[], lines=[], places=[]); q.update(more); return answer(q)
    K = 1197746466; W = 5 * 10 ** 12; polygons = [[rect(78.009, 13.5, 78.011, 13.51)], [rect(78.01, 13.51, 78.02, 13.52)], [rect(78.0042, 13.5, 78.0052, 13.51)]]
    assert cell(1350) == K and [cell(j) for j in (0, -1, 1300, 2860, 3699, 5999)] == [1230907202, 1230907202, 1200148557, 1083988314, 987894388, 621773913]
    a = ask(polygons=polygons); assert a['chosen'] == [(1, K, 120), (3, K, 120)] and a['large'] == 2 and a['areas'] == [K, 0, K] and not a['cut'], a
    a = ask(polygons=polygons, top=1); assert a['chosen'] == [(1, K, 120)] and a['cut'] == 1
    a = ask(polygons=polygons, top=1, order='list'); assert a['chosen'] == [(1, K, 120)] and a['cut'] == 0
    a = ask(polygons=polygons, margin=W); assert a['areas'] == [2 * K, 2347431776, K] and [c[0] for c in a['chosen']] == [1, 2, 3], a
    assert ask(polygons=polygons, margin=W, round=1)['areas'][1] == 1497121891
    a = ask(outline=[rect(78, 13.5, 78.01, 13.51), rect(78.03, 13.5, 78.04, 13.51)], polygons=[[rect(78.004, 13.5, 78.036, 13.51)]]); assert a['areas'] == [12 * K]
    w = 83490123192; tall = lambda w: [[[(d(78), d(13.5)), (d(78) + w, d(13.5)), (d(78) + w, d(13.51)), (d(78), d(13.51))]]]
    a = ask(polygons=[tall(w), tall(w + 1)]); assert a['areas'] == [10 ** 8] * 2 and [c[0] for c in a['chosen']] == [2], a
    places = [(d(78), d(13.505)), (d(78.01), d(13.505)), (d(78.015), d(13.505)), (d(78.015) + 1, d(13.505)), (d(78.0135), d(13.5135)), None]
    assert [ask(places=places, **k)['places'] for k in ({}, dict(margin=W), dict(margin=W, round=1))] == [[1, 0, 0, 0, 0, None], [1, 1, 1, 0, 1, None], [1, 1, 1, 0, 0, None]]
    p = lambda x, y: (d(x), d(y)); lines = [[[p(77.99, 13.505), p(78.02, 13.505)]], [[p(78.01, 13.5), p(78.01, 13.51)]], [[p(78.012, 13.5), p(78.012, 13.51)], [p(78, 13)]], [[p(78.015, 13.505), p(78.02, 13.505)]]]
    assert ask(lines=lines)['lines'] == [1, 0, 0, 0] and ask(lines=lines, margin=W)['lines'] == [1, 1, 1, 0]
    assert ask(outline=[], margin=W) == dict(chosen=[], large=0, cut=0, areas=[], lines=[], places=[])
    assert set(disc(5000, 2)) == {(5000, 0), (3000, 4000), (0, 5000), (-4000, 3000), (-5000, 0), (-3000, -4000), (0, -5000), (4000, -3000)}
    top = [rect(10, 59, 11, 60)]; assert ask(outline=top, margin=1) == ('refused', 'Range') and ask(outline=top)['large'] == 0 and ask(margin=10 ** 13 + 1) == ask(least=0) == ('refused', 'Argument')
    print('the examples of section 4 hold')
