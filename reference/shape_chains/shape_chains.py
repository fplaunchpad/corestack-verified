"""Figures of reports from shapes, five chains of steps, from the words of experiments/coverage/chains/rule_2.md.

answer(question) takes a dict and gives {'answer': ...} or {'refused': 'Argument', 'Size', 'Range' or 'Centre'}. README.md has the forms.
Positions are whole units of 10^-15 degree. Numbers are int or Fraction, but for the constants of the ellipsoid, which are worked out
with 70 digits and rounded to whole numbers as the rules say.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import floor, isqrt

DEGREE = 10**15
NANO = 10**6
AREA = 10**17
STRIP = DEGREE // 100
THINGS = 100_000_000


class Refused(Exception):
    pass


def nearest(v):
    return floor(v + Fraction(1, 2))


# ------------------------------------------------ the ellipsoid

PI = Decimal('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798')
METRES = Decimal(6378137)
with localcontext() as context:
    context.prec = 70
    FLAT = 1 / Decimal('298.257223563')
    E2 = FLAT * (2 - FLAT)
    E = E2.sqrt()


def with_70_digits(function):
    @lru_cache(None)
    def inner(n):
        with localcontext() as context:
            context.prec = 70
            return function(n)
    return inner


def whole(v):
    return int((v + Decimal('0.5')).to_integral_value(rounding='ROUND_FLOOR'))


def sine(x):
    term, total, n = x, x, 1
    while abs(term) > Decimal(10)**-68:
        term *= -x * x / ((n + 1) * (n + 2))
        total, n = total + term, n + 2
    return total


@with_70_digits
def z_of(n):
    """z(sin) at the latitude of n / 100 degree."""
    t = sine(PI * n / 18_000)
    u = E * t
    return (t / (1 - u * u) + ((1 + u) / (1 - u)).ln() / 2 / E) / 2


@with_70_digits
def cell_area(j):
    """K of the strip from j / 100 to (j + 1) / 100 degree."""
    return whole(10_000 * PI / 180_000 * METRES * METRES * (1 - E2) * (z_of(j + 1) - z_of(j)))


@with_70_digits
def scales_at(latitude):
    """kx and ky at a latitude in 10^-9 degree."""
    s = sine(PI * latitude / (180 * 10**9))
    w = 1 - E2 * s * s
    one = PI / 180 * METRES * 1_000
    return whole(one * ((1 - s * s) / w).sqrt()), whole(one * (1 - E2) / (w * w.sqrt()))


# ------------------------------------------------ outlines

def edges_of(ring):
    return list(zip(ring, ring[1:] + ring[:1]))


def all_edges(outline):
    return [edge for part in outline for ring in part for edge in edges_of(ring)]


def in_ring(x, y, ring):
    count = 0
    for (ax, ay), (bx, by) in edges_of(ring):
        if (ay > y) != (by > y):
            passes = (bx - ax) * (y - ay) - (x - ax) * (by - ay)
            count += passes > 0 if by > ay else passes < 0
    return count % 2 == 1


def inside(x, y, outline):
    return any(sum(in_ring(x, y, ring) for ring in part) % 2 == 1 for part in outline)


def on_edge(x, y, outline):
    for (ax, ay), (bx, by) in all_edges(outline):
        if (bx - ax) * (y - ay) == (by - ay) * (x - ax) and min(ax, bx) <= x <= max(ax, bx) and min(ay, by) <= y <= max(ay, by):
            return True
    return False


def crossings(edges):
    """The latitudes at which two edges cross or one ends on another."""
    found = set()
    for n, ((ax, ay), (bx, by)) in enumerate(edges):
        ux, uy = bx - ax, by - ay
        for (cx, cy), (dx, dy) in edges[:n]:
            vx, vy = dx - cx, dy - cy
            turn = ux * vy - uy * vx
            if turn == 0:
                continue
            s, t = (cx - ax) * vy - (cy - ay) * vx, (cx - ax) * uy - (cy - ay) * ux
            if turn < 0:
                turn, s, t = -turn, -s, -t
            if 0 <= s <= turn and 0 <= t <= turn:
                found.add(ay + Fraction(s * uy, turn))
    return found


def measure(outlines, weight=None):
    """The area, in square units, of the points in all the outlines. With `weight` strip j of 1/100 degree counts weight(j) times.

    Between two latitudes with a corner, a crossing or the side of a strip, the area is the width in the middle times the height.
    """
    lines = [(ax, ay, bx, by, i, (i, j)) for i, outline in enumerate(outlines) for j, part in enumerate(outline) for ring in part for (ax, ay), (bx, by) in edges_of(ring) if ay != by]
    if not lines:
        return Fraction(0)
    levels = {y for line in lines for y in (line[1], line[3])} | crossings([(line[:2], line[2:4]) for line in lines])
    if weight:
        levels |= {j * STRIP for j in range(min(levels) // STRIP + 1, max(levels) // STRIP + 1)}
    levels = sorted(levels)
    area = Fraction(0)
    for south, north in zip(levels, levels[1:]):
        middle = Fraction(south + north) / 2
        over, under = middle.numerator, middle.denominator
        events = sorted(((Fraction(ax * (by - ay) * under + (over - ay * under) * (bx - ax), (by - ay) * under), i, part)
                         for ax, ay, bx, by, i, part in lines if (ay * under < over) != (by * under < over)), key=lambda event: event[0])
        odd, holds, width, last = {}, [0] * len(outlines), Fraction(0), None
        for x, i, part in events:
            if all(holds):
                width += x - last
            odd[part] = not odd.get(part, False)
            holds[i] += 1 if odd[part] else -1
            last = x
        if width:
            area += width * (north - south) * (weight(floor(middle / STRIP)) if weight else 1)
    return area


def ground_area(*outlines):
    """Overlaps section 3, in cm²."""
    return measure(outlines, cell_area) / 10**25


def moments(outline):
    """A, X and Y of zones section 4."""
    sums = [0, 0, 0]
    for part in outline:
        for n, ring in enumerate(part):
            a = x = y = 0
            for (px, py), (qx, qy) in edges_of(ring):
                t = px * qy - qx * py
                a, x, y = a + t, x + (px + qx) * t, y + (py + qy) * t
            if a == 0:
                continue
            sign = (-1 if a < 0 else 1) * (1 if n == 0 else -1)
            sums = [old + sign * new for old, new in zip(sums, (a, x, y))]
    return sums


def centre_of(outline):
    """In 10^-9 degree, or None."""
    a, x, y = moments(outline)
    return [nearest(Fraction(x, 3 * a * NANO)), nearest(Fraction(y, 3 * a * NANO))] if a > 0 else None


def scaled(outline):
    """The centre, kx and ky."""
    centre = centre_of(outline)
    need('Centre', centre is not None and abs(centre[0]) <= 180 * 10**9 and abs(centre[1]) <= 60 * 10**9)
    for i in (0, 1):
        its = [corner[i] for part in outline for ring in part for corner in ring]
        need('Centre', max(its) - min(its) <= 2 * DEGREE)
    return centre, *scales_at(centre[1])


# ------------------------------------------------ what is refused

def need(name, holds):
    if not holds:
        raise Refused(name)


def need_number(v, low, high):
    need('Argument', low <= v <= high)


def things(outlines):
    """Parts, rings and corners."""
    return sum(1 + sum(1 + len(ring) for ring in part) for outline in outlines for part in outline)


def need_position(position):
    x, y = position
    need('Range', -180 * DEGREE <= x <= 180 * DEGREE and -60 * DEGREE <= y <= 60 * DEGREE)


def need_corners(outlines):
    for outline in outlines:
        for part in outline:
            for ring in part:
                for corner in ring:
                    need_position(corner)


def need_text(text):
    need('Size', text is None or len(text) <= 1_000)


# ------------------------------------------------ section 2

def watersheds(q):
    source, least, outlines, stored = q['source'], q['least'], q['outlines'], q['stored']
    need('Argument', source in ('column', 'each', 'drawn'))
    need_number(least, 0, AREA)
    there = [outline for outline in outlines if outline is not None]
    need('Size', len(outlines) <= 1_000_000)
    need('Size', len(stored) == len(outlines))
    need('Size', things(there) <= THINGS)
    need_corners(there)
    need('Range', all(v is None or 0 <= v <= AREA for v in stored))
    drawn = [None if outline is None else ground_area(outline) for outline in outlines]
    any_stored = any(d is not None and d > 0 and s is not None for d, s in zip(drawn, stored))
    lines, remain = [], []
    for number, (d, s) in enumerate(zip(drawn, stored), 1):
        if not d:
            lines.append([1 if d is None else 2, None])
            continue
        if source == 'drawn':
            area = d
        elif source == 'each':
            area = d if s is None else s
        else:
            area = s if any_stored else d
        reason = 3 if area is None else 4 if area <= least else 0
        lines.append([reason, None if area is None else nearest(area)])
        if reason == 0:
            remain.append(number)
    return {'remain': remain, 'watersheds': lines}


# ------------------------------------------------ sections 3 and 4

def regions_of(lines):
    """All lines with one number are one region, at the place of the first."""
    regions = {}
    for number, outline in lines:
        regions.setdefault(number, []).extend(outline)
    return regions


def place(position, regions, pick):
    """Places section 4: state and number."""
    if position is None:
        return [3, 0]
    x, y = position
    if pick == 'largest':
        found = [number for number, outline in regions.items() if inside(x, y, outline)]
        return [1, min(found)] if found else [2, 0]
    for number, outline in regions.items():
        if inside(x, y, outline) or on_edge(x, y, outline):
            return [1, number]
    return [2, 0]


def need_regions(lines):
    need_corners([outline for _, outline in lines])
    need('Range', all(1 <= number <= 10**9 for number, _ in lines))


def settlements(q):
    pick, among, lines = q['pick'], q['among'], q['watersheds']
    need('Argument', pick in ('largest', 'first'))
    need('Argument', among in ('chosen', 'all'))
    need('Size', all(len(each) <= 10_000_000 for each in (lines, q['settlements'], q['wells'])))
    need('Size', things([outline for _, outline in lines]) <= THINGS)
    need_regions(lines)
    for position in q['settlements'] + q['wells']:
        if position is not None:
            need_position(position)
    regions = regions_of(lines)
    states = [place(position, regions, pick) for position in q['settlements']]
    chosen = {number for state, number in states if state == 1}
    choice = {number: outline for number, outline in regions.items() if among == 'all' or number in chosen}
    wells = [place(position, choice, pick) for position in q['wells']]
    together = [part for number in chosen for part in regions[number]]
    return {'settlements': states, 'chosen': [[number, centre_of(regions[number])] for number in sorted(chosen)], 'centre': centre_of(together), 'wells': wells}


def cleaned(text):
    small = ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else ' ' if c in '-_\t\n\r' else c for c in text)
    return ' '.join(piece for piece in small.split(' ') if piece)


MONTHS = ('jan', 'feb', 'mar', 'apr', 'may', 'jun', 'jul', 'aug', 'sep', 'oct', 'nov', 'dec')
KINDS = ('swc landscape level impact', 'agri impact hh, community', 'plantation', 'irrigation site level impact', 'irrigation site level non rwh', 'household livelihood', 'others hh, community')


def digits(text, *lengths):
    return len(text) in lengths and all('0' <= c <= '9' for c in text)


def year_of(stamp):
    """The year, or None when it is missing, whatever the reason."""
    if stamp is None:
        return None
    head = stamp.strip(' ').split(' ')[0]
    for sign in '-/':
        pieces = head.split('T')[0].split(sign)
        if len(pieces) == 3 and digits(pieces[0], 4) and digits(pieces[1], 1, 2) and digits(pieces[2], 1, 2):
            return year_if_date(*map(int, pieces))
    pieces = head.split('-')
    if len(pieces) != 3 or not digits(pieces[0], 1, 2) or not digits(pieces[2], 2, 4):
        return None
    day, month, year = pieces
    name = ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in month)
    if name in MONTHS:
        month = MONTHS.index(name) + 1
    elif not digits(month, 1, 2):
        return None
    return year_if_date(int(year) + (2_000 if len(year) == 2 else 0), int(month), int(day))


def year_if_date(year, month, day):
    leap = year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)
    if not 1_900 <= year <= 2_200 or not 1 <= month <= 12:
        return None
    return year if 1 <= day <= (31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[month - 1] else None


def works(q):
    first, last, unknown = q['first'], q['last'], q['unknown']
    need_number(first, 1_900, 2_200)
    need_number(last, 1_900, 2_200)
    need('Argument', first <= last)
    need('Argument', last < first + 100)
    need('Argument', unknown in (0, 1, 2))
    need('Argument', q['shared'] in (0, 1))
    need_number(q['least'], 0, 1_000_000)
    lines = q['regions']
    need('Size', len(lines) <= 10_000_000 and len(q['works']) <= 1_000_000)
    need('Size', things([outline for _, outline in lines]) <= THINGS)
    for _, stamp, kind in q['works']:
        need_text(stamp)
        need_text(kind)
    need_regions(lines)
    for position, _, _ in q['works']:
        if position is not None:
            need_position(position)
    regions = regions_of(lines)
    counts = {number: [[0] * 8 for _ in range(last - first + 1)] for number in sorted(regions)}
    undated = other = left_out = outside = counted = nowhere = 0
    for position, stamp, kind in q['works']:
        its = [] if position is None else sorted(number for number, outline in regions.items() if inside(*position, outline))
        its = its if q['shared'] else its[:1]
        nowhere += position is None
        year = year_of(stamp)
        kind = '' if kind is None else cleaned(kind)
        kind = KINDS.index(kind) + 1 if kind in KINDS else 0
        if year is None:
            undated += 1
        elif not first <= year <= last:
            other += 1
        elif kind == 0 and unknown == 2:
            left_out += 1
        elif not its:
            outside += 1
        else:
            counted += 1
            for number in its:
                counts[number][year - first][7 if kind == 0 and unknown == 1 else kind] += 1
    table = []
    for number, years in counts.items():
        total = sum(map(sum, years))
        table.append([number, years, total, int(total < q['least'])])
    return {'regions': table, 'works': [undated, other, left_out, outside, counted], 'nowhere': nowhere}


# ------------------------------------------------ section 5

def near_edge(x, y, edges, kx, ky, margin):
    """Whether the point is at most `margin` mm from an edge on the ground."""
    limit = (margin * DEGREE)**2
    for (ax, ay), (bx, by) in edges:
        ux, uy, px, py = (bx - ax) * kx, (by - ay) * ky, (x - ax) * kx, (y - ay) * ky
        size = ux * ux + uy * uy
        s = min(Fraction(1), max(Fraction(0), Fraction(ux * px + uy * py) / size)) if size else 0
        if (px - s * ux)**2 + (py - s * uy)**2 <= limit:
            return True
    return False


def strictly_within(edge, west, south, east, north):
    """Whether the edge has a point strictly within the square."""
    (ax, ay), (bx, by) = edge
    low, high = Fraction(-1), Fraction(2)
    for a, b, least, most in ((ax, bx, west, east), (ay, by, south, north)):
        if a == b:
            if not least < a < most:
                return False
            continue
        s, t = Fraction(least - a, b - a), Fraction(most - a, b - a)
        low, high = max(low, min(s, t)), min(high, max(s, t))
    return low < high and low < 1 and high > 0


def largest(grid, outline, kx, ky, margin, take):
    """Shapes section 4, for one map: the figure, the pixels taken, and those of them with a value."""
    edges, taken = all_edges(outline), []
    x0, y0, dx, dy = (grid[name] for name in ('x0', 'y0', 'dx', 'dy'))
    for r, row in enumerate(grid['rows']):
        for c, value in enumerate(row):
            west, north = x0 + c * dx, y0 - r * dy
            x, y = west + Fraction(dx, 2), north - Fraction(dy, 2)
            if inside(x, y, outline):
                taken.append(value)
            elif take == 'centre':
                if margin > 0 and near_edge(x, y, edges, kx, ky, margin):
                    taken.append(value)
            elif any(strictly_within(edge, west, north - dy, west + dx, north) for edge in edges):
                taken.append(value)
    values = [value for value in taken if value is not None]
    return [max(values) if values else None, len(taken), len(values)]


def body(q):
    need_number(q['grow'], 0, 1_000_000)
    need_number(q['small'], 0, AREA)
    need('Argument', q['take'] in ('centre', 'touched'))
    outline, maps = q['outline'], (q['order'], q['catchment'])
    need('Size', things([outline]) <= THINGS)
    need('Size', sum(len(row) for grid in maps for row in grid['rows']) <= 10**9)
    need('Size', all(len(row) == len(grid['rows'][0]) for grid in maps for row in grid['rows']))
    need_corners([outline])
    for grid in maps:
        need_position((grid['x0'], grid['y0']))
        need('Range', 1 <= grid['dx'] <= DEGREE and 1 <= grid['dy'] <= DEGREE)
        need('Range', all(value is None or -DEGREE <= value <= DEGREE for row in grid['rows'] for value in row))
    centre, kx, ky = scaled(outline)
    area = measure([outline]) * kx * ky / (100 * DEGREE**2)
    margin = q['grow'] if area < q['small'] else 0
    order, catchment = (largest(grid, outline, kx, ky, margin, q['take']) for grid in maps)
    return {'order': order, 'catchment': catchment, 'area': nearest(area), 'margin': margin, 'centre': centre, 'kx': kx, 'ky': ky}


# ------------------------------------------------ section 6

def length_of(p, q, kx, ky):
    """Of a whole edge, in thousandths of a mm, a whole number."""
    square = (((q[0] - p[0]) * kx)**2 + ((q[1] - p[1]) * ky)**2) * 4 * 10**6 // DEGREE**2
    return (isqrt(square) + 1) // 2


def share_of(p, q, outline):
    """The part of the edge that is in the outline."""
    (ax, ay), (bx, by) = p, q
    ux, uy = bx - ax, by - ay
    if ux == uy == 0:
        return Fraction(0)
    cuts = {Fraction(0), Fraction(1)}
    for (cx, cy), (dx, dy) in all_edges(outline):
        vx, vy = dx - cx, dy - cy
        turn = ux * vy - uy * vx
        if turn:
            cuts.add(Fraction((cx - ax) * vy - (cy - ay) * vx, turn))
        elif (cx - ax) * uy == (cy - ay) * ux:
            cuts |= {Fraction((x - ax) * ux + (y - ay) * uy, ux * ux + uy * uy) for x, y in ((cx, cy), (dx, dy))}
    cuts = sorted(s for s in cuts if 0 <= s <= 1)
    share = Fraction(0)
    for s, t in zip(cuts, cuts[1:]):
        middle = (s + t) / 2
        if inside(ax + middle * ux, ay + middle * uy, outline):
            share += t - s
    return share


def name_key(text):
    text = '' if text is None else cleaned(text)
    return (1, '') if text in ('', 'na', 'n/a', 'no data') else (0, text)


def rivers(q):
    outline, lines, polygons = q['outline'], q['lines'], q['polygons']
    need('Size', len(lines) <= 1_000_000 and len(polygons) <= 1_000_000)
    need('Size', things([outline] + [shape for _, shape in polygons]) + sum(1 + len(part) for _, parts in lines for part in parts) <= THINGS)
    for name, _ in lines + polygons:
        need_text(name)
    need_corners([outline] + [shape for _, shape in polygons] + [[parts] for _, parts in lines])
    centre, kx, ky = scaled(outline)
    groups = {}
    for number, (name, parts) in enumerate(lines, 1):
        length = sum((share_of(p, q, outline) * length_of(p, q, kx, ky) for part in parts for p, q in zip(part, part[1:])), Fraction(0))
        groups.setdefault(name_key(name), []).append((number, length))
    found = [[groups[key][0][0], nearest(sum(length for _, length in groups[key]) / 1_000)] for key in sorted(groups)]
    return {'rivers': found, 'polygons': [nearest(ground_area(outline, shape)) for _, shape in polygons], 'centre': centre, 'kx': kx, 'ky': ky}


SECTIONS = {'watersheds': watersheds, 'settlements': settlements, 'works': works, 'body': body, 'rivers': rivers}


def answer(q):
    try:
        return {'answer': SECTIONS[q['question']](q)}
    except Refused as refused:
        return {'refused': str(refused)}
