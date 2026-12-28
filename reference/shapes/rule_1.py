"""Shapes of water bodies, and what is joined to them: a plain program for
experiments/coverage/shapes/rule_1.md, with a function for each section.

Whole numbers are int, quotients are Fraction, and nothing is ever a float. A missing value is
None. A list that is absent as a whole is ABSENT. An outline is a list of parts, a part a list of
rings, a ring a list of corners (x, y).

Every function that can refuse raises Refused with the reason of the words. What the words call
"no input" (a number that is not whole, a mark without a name, a missing value where none is
named, lists that do not fit each other) is a ValueError.

The limits of size are arguments with names in `most_`, with the values of the words as defaults.
"""
from collections import Counter
from fractions import Fraction
from math import floor

ABSENT = 'absent'
seen = Counter()          # how often each branch was reached, for made_up.py
heard = None              # a set, when a test asks for all reasons that hold and not only the first


def note(name, reached=True):
    if reached:
        seen[name] += 1


class Refused(Exception):
    """The input is refused. `reason` is the word of the list, `place` the number that some
    reasons have, else None."""

    def __init__(self, reason, place=None):
        super().__init__(reason if place is None else f'{reason} {place}')
        self.reason, self.place = reason, place


def refuse_first(*reasons):
    """reasons: (word, function without arguments). The first whose function gives something true
    is the answer. A function that gives a whole number names a place with it."""
    if heard is not None:
        heard.update(word for word, holds in reasons if holds())
    for word, holds in reasons:
        found = holds()
        if found:
            raise Refused(word, None if found is True else found)


def one_of(value, *allowed):
    if value not in allowed:
        raise ValueError(f'{value!r} is not one of {allowed}')


# ---------------------------------------------------------------- section 1

DEGREE = 10**15           # units in a degree
MOST_X = 180 * DEGREE
MOST_Y = 60 * DEGREE
MOST_SCALE = 120_000_000
MOST_AREA = 10**17
MOST_THINGS = 100_000_000


def nearest(v, where):
    """The largest whole number that is at most v + 1/2."""
    v = Fraction(v)
    note(where, v.denominator == 2)
    return floor(v + Fraction(1, 2))


def outside(v, low, high):
    if type(v) is not int:
        raise ValueError(f'{v!r} is no whole number')
    return not low <= v <= high


def known_and_outside(v, low, high):
    return v is not None and outside(v, low, high)


def is_far_out(point):
    x, y = point
    return outside(x, -MOST_X, MOST_X) or outside(y, -MOST_Y, MOST_Y)


def corners_of(outline):
    return [corner for part in outline for ring in part for corner in ring]


def has_far_corner(outlines):
    return any(is_far_out(corner) for outline in outlines for corner in corners_of(outline))


def things(outline):
    """An outline, its parts, its rings and its corners, each counted as one."""
    return 1 + sum(1 + sum(1 + len(ring) for ring in part) for part in outline)


def edges_of(ring):
    """Each corner with the next one, and the last with the first."""
    return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]


def all_edges(outline):
    return [edge for part in outline for ring in part for edge in edges_of(ring)]


def counts(edge, point):
    """Whether an edge counts for a point: one end strictly north of the point and one not, and
    the edge strictly east of the point at its latitude."""
    ((x1, y1), (x2, y2)), (x, y) = edge, point
    if (y1 > y) == (y2 > y):
        return False
    return x1 + Fraction((y - y1) * (x2 - x1), y2 - y1) > x


def is_in_ring(point, ring):
    return sum(counts(edge, point) for edge in edges_of(ring)) % 2 == 1


def is_in(point, outline):
    return any(sum(is_in_ring(point, ring) for ring in part) % 2 == 1 for part in outline)


def turn(a, b, c):
    """Above 0 when a, b, c turn to the left, below 0 to the right, 0 when they are in line."""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def is_on(point, edge):
    (x, y), ((x1, y1), (x2, y2)) = point, edge
    return (turn(edge[0], edge[1], point) == 0
            and min(x1, x2) <= x <= max(x1, x2) and min(y1, y2) <= y <= max(y1, y2))


def belongs(point, outline):
    return is_in(point, outline) or any(is_on(point, edge) for edge in all_edges(outline))


def cross_inside(e, f):
    """Whether two edges cross at one point that is no end of either."""
    return (turn(*e, f[0]) * turn(*e, f[1]) < 0) and (turn(*f, e[0]) * turn(*f, e[1]) < 0)


def have_common_point(e, f):
    return (cross_inside(e, f) or any(is_on(end, f) for end in e) or any(is_on(end, e) for end in f))


def is_within(point, edge, kx, ky, mm):
    """Whether the point is at most mm from the nearest point of the edge, on the ground."""
    def step(p, q):                       # in 10^-15 mm
        return (q[0] - p[0]) * kx, (q[1] - p[1]) * ky
    a, b = edge
    (ex, ey), (px, py) = step(a, b), step(a, point)
    square = ex * ex + ey * ey
    along = Fraction(ex * px + ey * py) / square if square else 0
    along = max(0, min(1, along))         # the nearest point is a + along * (b - a)
    dx, dy = px - along * ex, py - along * ey
    return dx * dx + dy * dy <= (mm * DEGREE)**2


# ---------------------------------------------------------------- areas of what edges enclose

def x_at(edge, y):
    (x1, y1), (x2, y2) = edge
    return x1 + Fraction((y - y1) * (x2 - x1)) / (y2 - y1)


def crossing_height(e, f):
    """The latitude at which two edges that are not level cross, or None."""
    if not cross_inside(e, f):
        return None
    (p, q) = e
    a, b = turn(*f, p), turn(*f, q)
    return p[1] + Fraction(a * (q[1] - p[1]), a - b)


def pieces(rings):
    """Cuts the plane into pieces, so that no edge of any ring runs through a piece.

    The strips lie between neighbours among the latitudes of all corners and all crossings. In a
    strip no two edges cross, so from east to west they have one order, and between two that
    follow each other lies one piece. Gives (area, south, north, west edge, east edge, turns), with
    the area in square units and, for each ring, the turns of the points of the piece. A ring has
    an odd number of edges that count exactly when its turns are odd. What lies beyond all edges
    is in no ring and is left out."""
    edges = [(number, edge) for number, ring in enumerate(rings) for edge in edges_of(ring)
             if edge[0][1] != edge[1][1]]
    heights = {y for _, edge in edges for _, y in edge}
    for i, (_, e) in enumerate(edges):
        for _, f in edges[i + 1:]:
            y = crossing_height(e, f)
            if y is not None:
                heights.add(y)
    heights = sorted(heights)
    for south, north in zip(heights, heights[1:]):
        middle = Fraction(south + north) / 2
        there = [(x_at(edge, middle), number, edge) for number, edge in edges
                 if min(edge[0][1], edge[1][1]) <= south and north <= max(edge[0][1], edge[1][1])]
        there.sort(key=lambda t: -t[0])
        turns = [0] * len(rings)
        for (east_x, number, east), (west_x, _, west) in zip(there, there[1:]):
            turns[number] += 1 if east[1][1] > east[0][1] else -1
            if west_x < east_x:
                yield (north - south) * (east_x - west_x), south, north, west, east, list(turns)


def odd_in(shape_turns):
    """The way of section 1. shape_turns: for each part the turns of each of its rings."""
    return any(sum(t % 2 for t in part) % 2 == 1 for part in shape_turns)


def by_part(outline, turns):
    """Puts the turns of all rings, one after the other, into lists by part."""
    turns = iter(turns)
    return [[next(turns) for _ in part] for part in outline]


# ---------------------------------------------------------------- section 2

FILLS = 'odd', 'round', 'side'


def turns_of(ring, point):
    return sum((1 if q[1] > p[1] else -1) for p, q in edges_of(ring) if counts((p, q), point))


def direction(ring):
    total = sum(p[0] * q[1] - q[0] * p[1] for p, q in edges_of(ring))
    return 1 if total > 0 else -1


def ways_in(turns, directions):
    """For each of the three ways, whether a point is in. Both arguments have a list for each
    part, with a number for each of its rings."""
    once_round = any(part and part[0] != 0 and all(t == 0 for t in part[1:]) for part in turns)
    total = 0
    for part, ways in zip(turns, directions):
        for place, (t, d) in enumerate(zip(part, ways)):
            total += d * t if place == 0 else -d * t
    return {'odd': odd_in(turns), 'round': once_round, 'side': total >= 1}


def repaired(outline, kx, ky, points, fill, most_things=MOST_THINGS):
    """Section 2. Which points the repaired shape has, its area, and what the way changes."""
    one_of(fill, *FILLS)
    refuse_first(
        ('Long', lambda: things(outline) + len(points) > most_things),
        ('Scale', lambda: outside(kx, 1, MOST_SCALE) or outside(ky, 1, MOST_SCALE)),
        ('Corner', lambda: has_far_corner([outline])),
        ('Point', lambda: any(is_far_out(p) for p in points)))
    directions = [[direction(ring) for ring in part] for part in outline]
    answers = [ways_in([[turns_of(ring, p) for ring in part] for part in outline], directions)[fill]
               for p in points]
    area = lost = added = 0
    same = True
    for size, *_, turns in pieces([ring for part in outline for ring in part]):
        ways = ways_in(by_part(outline, turns), directions)
        area += size * ways[fill]
        lost += size * (ways['odd'] and not ways[fill])
        added += size * (ways[fill] and not ways['odd'])
        if len(set(ways.values())) > 1:
            same = False
        note('1.2 `odd` only', ways == {'odd': True, 'round': False, 'side': False})
        note('1.2 `round` only', ways == {'odd': False, 'round': True, 'side': False})
        note('1.2 `side` only', ways == {'odd': False, 'round': False, 'side': True})
        note('1.2 not `odd`', ways == {'odd': False, 'round': True, 'side': True})
        note('1.2 not `round`', ways == {'odd': True, 'round': False, 'side': True})
        note('1.2 not `side`', ways == {'odd': True, 'round': True, 'side': False})

    def cm2(square_units):
        return nearest(Fraction(square_units) * kx * ky / (100 * DEGREE**2), '1.2 a half of a cm2')
    note('1.2 not `same`, with less than half a cm2 lost or added', (lost or added) and cm2(lost) == cm2(added) == 0)
    return {'in': answers, 'area': cm2(area), 'lost': cm2(lost), 'added': cm2(added), 'same': same}


# ---------------------------------------------------------------- section 3

def remaining(shapes, source, least, most_shapes=1_000_000):
    """Section 3. shapes: (drawn, stored)."""
    one_of(source, 'column', 'each', 'drawn')
    refuse_first(
        ('Long', lambda: len(shapes) > most_shapes),
        ('Least', lambda: outside(least, 0, MOST_AREA)),
        ('Area', lambda: any(known_and_outside(v, 0, MOST_AREA) for shape in shapes for v in shape)))
    has_column = any(drawn is not None and drawn != 0 and stored is not None
                     for drawn, stored in shapes)
    note('1.3 the only stored areas are of shapes that are out by 1 or 2',
         not has_column and any(drawn and stored is None for drawn, stored in shapes)
         and any(stored is not None for _, stored in shapes))
    reasons, areas = [], []
    for drawn, stored in shapes:
        area = None
        if drawn is None:
            reason = 1
        elif drawn == 0:
            reason = 2
        else:
            if source == 'drawn':
                area = drawn
            elif source == 'each':
                area = drawn if stored is None else stored
            else:
                area = stored if has_column else drawn
            if area is None:
                reason = 3
            elif area <= least:
                reason = 4
                note('1.3 an area of exactly `least`', area == least)
            else:
                reason = 0
                note('1.3 an area of `least` and 1 cm2', area == least + 1)
        reasons.append(reason)
        areas.append(area)
    return {'remain': [i for i, reason in enumerate(reasons, 1) if reason == 0],
            'reasons': reasons, 'areas': areas}


# ---------------------------------------------------------------- section 4

def runs_within(edge, west, south, east, north):
    """Whether a point of the edge lies strictly within a rectangle.

    A point of the edge is a + s * (b - a) with s from 0 to 1. For each of the two directions the
    values of s with the point strictly between the sides are all, none, or those strictly between
    two numbers."""
    (x1, y1), (x2, y2) = edge
    begin, end = [], []
    for a, b, low, high in ((x1, x2, west, east), (y1, y2, south, north)):
        if a == b:
            if not low < a < high:
                return False
        else:
            ends = sorted((Fraction(low - a) / (b - a), Fraction(high - a) / (b - a)))
            begin.append(ends[0])
            end.append(ends[1])
    if not begin:                         # one point, and it is within
        return True
    return max(begin) < min(end) and max(begin) < 1 and min(end) > 0


def largest_at(outline, kx, ky, area, grow, small, take, maps,
               most_things=MOST_THINGS, most_pixels=10**9):
    """Section 4. maps: two of (x0, y0, dx, dy, rows). Gives for each (figure, pixels, known)."""
    one_of(take, 'centre', 'touched')
    if len(maps) != 2:
        raise ValueError('there are two maps')
    refuse_first(
        ('Long', lambda: things(outline) > most_things
         or sum(len(row) for m in maps for row in m[4]) > most_pixels),
        ('Scale', lambda: outside(kx, 1, MOST_SCALE) or outside(ky, 1, MOST_SCALE)),
        ('Area', lambda: outside(area, 0, MOST_AREA)),
        ('Corner', lambda: has_far_corner([outline])),
        ('Margin', lambda: outside(grow, 0, 1_000_000) or outside(small, 0, MOST_AREA)),
        ('Grid', lambda: any(is_far_out((x0, y0)) or outside(dx, 1, DEGREE) or outside(dy, 1, DEGREE)
                             for x0, y0, dx, dy, _ in maps)),
        ('Map', lambda: any(len({len(row) for row in m[4]}) > 1 for m in maps)),
        ('Value', lambda: any(known_and_outside(v, -10**15, 10**15) for m in maps for row in m[4] for v in row)))
    margin = grow if area < small else 0
    edges = all_edges(outline)

    def takes(west, south, east, north):
        centre = Fraction(west + east, 2), Fraction(south + north, 2)
        inside = is_in(centre, outline)
        if take == 'centre':
            near = margin > 0 and any(is_within(centre, edge, kx, ky, margin) for edge in edges)
            note('1.4 a centre in the outline', inside)
            note('1.4 a centre by the margin only', near and not inside)
            note('1.4 a centre at exactly the margin', near and not inside and
                 not any(is_within(centre, edge, kx, ky, margin - Fraction(1, 10**6)) for edge in edges))
            return inside or near
        runs = any(runs_within(edge, west, south, east, north) for edge in edges)
        note('1.4 touched, and the centre is not in', runs and not inside)
        note('1.4 the centre is in, and no edge runs within', inside and not runs)
        note('1.4 touched at the side or a corner only', not runs and not inside and
             any(have_common_point(edge, side) for edge in edges
                 for side in edges_of([(west, south), (east, south), (east, north), (west, north)])))
        return runs or inside

    answers = []
    for x0, y0, dx, dy, rows in maps:
        taken = [v for r, row in enumerate(rows) for c, v in enumerate(row)
                 if takes(x0 + c * dx, y0 - (r + 1) * dy, x0 + (c + 1) * dx, y0 - r * dy)]
        known = [v for v in taken if v is not None]
        note('1.4 pixels, but none with a value', taken and not known)
        answers.append((max(known) if known else None, len(taken), len(known)))
    return answers


# ---------------------------------------------------------------- section 5

def touch(one, other):
    """An edge of one has a point in common with an edge of the other, or a corner of one belongs
    to the other. The words say that this is the same as a point that belongs to both."""
    edges, others = all_edges(one), all_edges(other)
    if any(have_common_point(e, f) for e in edges for f in others):
        return True
    return (any(belongs(corner, other) for corner in corners_of(one))
            or any(belongs(corner, one) for corner in corners_of(other)))


def share_area(one, other):
    rings = [ring for outline in (one, other) for part in outline for ring in part]
    return any(odd_in(parts[:len(one)]) and odd_in(parts[len(one):])
               for *_, turns in pieces(rings) for parts in [by_part(list(one) + list(other), turns)])


def do_meet(one, other, meet):
    if meet == 'touch':
        return touch(one, other)
    return share_area(one, other)


SHORT = {8: '\\b', 9: '\\t', 10: '\\n', 12: '\\f', 13: '\\r', ord('"'): '\\"', ord('\\'): '\\\\'}


def quoted(name):
    def written(character):
        number = ord(character)
        if number in SHORT:
            return SHORT[number]
        return f'\\u{number:04x}' if number < 32 else character
    return '"' + ''.join(written(c) for c in name) + '"'


def identifiers(bodies, watersheds, villages, meet, most_things=MOST_THINGS, most_characters=10_000):
    """Section 5. watersheds: (text, outline). villages: (name or None, outline), or ABSENT.
    Gives for each body its eight figures by name; the last five are None without villages."""
    one_of(meet, 'touch', 'area')
    named = list(watersheds) + ([] if villages == ABSENT else list(villages))
    outlines = list(bodies) + [outline for _, outline in named]
    refuse_first(
        ('Long', lambda: sum(things(o) for o in outlines) > most_things
         or any(text is not None and len(text) > most_characters for text, _ in named)),
        ('Corner', lambda: has_far_corner(outlines)),
        ('Number', lambda: any(text is None for text, _ in watersheds)))
    answers = []
    for i, body in enumerate(bodies):
        texts = [text for text, outline in watersheds if do_meet(body, outline, meet)]
        answer = {'identifier': '_'.join(texts) + '_' + str(i), 'watersheds': len(texts),
                  'villages': None, 'without a name': None, 'names': None, 'text': None, 'list': None}
        if villages != ABSENT:
            met = [name for name, outline in villages if do_meet(body, outline, meet)]
            names = sorted({name for name in met if name is not None},
                           key=lambda name: [ord(c) for c in name])
            note('1.5 one name twice', len(names) < sum(name is not None for name in met))
            note('1.5 an empty name', '' in names)
            answer.update({'villages': len(met), 'without a name': sum(name is None for name in met),
                           'names': len(names), 'text': ', '.join(names) if names else None,
                           'list': '[' + ','.join(quoted(name) for name in names) + ']'})
        answers.append(answer)
    return answers


# ---------------------------------------------------------------- section 6

LEFT_OUT = 'uid'


def is_near(outline, x, y, kx, ky, reach):
    return belongs((x, y), outline) or any(is_within((x, y), edge, kx, ky, reach)
                                           for edge in all_edges(outline))


def census(body_columns, bodies, census_columns, points, reach, noarea, keep,
           most_points=1_000_000, most_things=MOST_THINGS, most_columns=1_000):
    """Section 6. bodies: (outline, size, values). points: (x, y, kx, ky, size, values)."""
    one_of(noarea, 'zero', 'only')
    one_of(keep, 'closest', 'first')
    sizes = [size for _, size, _ in bodies] + [p[4] for p in points if p[4] is not None]
    refuse_first(
        ('Long', lambda: len(points) > most_points or sum(things(b[0]) for b in bodies) > most_things
         or max(len(body_columns), len(census_columns)) > most_columns),
        ('Reach', lambda: outside(reach, 0, 10_000_000)),
        ('Scale', lambda: any(outside(k, 1, MOST_SCALE) for p in points for k in p[2:4])),
        ('Corner', lambda: has_far_corner([b[0] for b in bodies])),
        ('Point', lambda: any(is_far_out(p[:2]) for p in points)),
        ('Area', lambda: any(outside(size, 0, 10**13) for size in sizes)),
        ('Names', lambda: any(len(set(names)) < len(names) for names in (body_columns, census_columns))),
        ('Fields', lambda: any(len(b[2]) != len(body_columns) for b in bodies)
         or any(len(p[5]) != len(census_columns) for p in points)))

    def difference(point, body):
        """With a missing size the difference to 0."""
        return abs((point[4] or 0) - body[1])

    chosen = []                           # for each point the number of its body, or 0
    for p in points:
        near = [i for i, body in enumerate(bodies, 1) if is_near(body[0], *p[:4], reach)]
        note('1.6 no body near', not near)
        if p[4] is None and noarea == 'only':
            chosen.append(near[0] if len(near) == 1 else 0)
            note('1.6 no size and several near, with `only`', len(near) > 1)
        else:
            chosen.append(min(near, key=lambda i: (difference(p, bodies[i - 1]), i), default=0))
            smallest = [i for i in near if difference(p, bodies[i - 1]) == min(difference(p, bodies[k - 1]) for k in near)]
            note('1.6 two bodies with the same difference', len(smallest) == 2)
            note('1.6 three or more bodies with the same difference', len(smallest) > 2)

    kept = []                             # for each body the number of its point, or 0
    for number, body in enumerate(bodies, 1):
        mine = [n for n, i in enumerate(chosen, 1) if i == number]

        def order(n):
            p = points[n - 1]
            if keep == 'first':
                return 0, 0, n
            if p[4] is None and noarea == 'only':
                return 1, 0, n
            return 0, difference(p, body), n
        kept.append(min(mine, key=order, default=0))
        best = [n for n in mine if order(n)[:2] == min(order(m)[:2] for m in mine)]
        note('1.6 two points with the same difference', keep == 'closest' and len(best) == 2)
        note('1.6 three or more points with the same difference', keep == 'closest' and len(best) > 2)
        note('1.6 a point that is not kept', len(mine) > 1)

    new = [name for name in census_columns if name != LEFT_OUT and name not in body_columns]
    columns = list(body_columns) + new
    note('1.6 both tables have `uid`', LEFT_OUT in body_columns and LEFT_OUT in census_columns)
    values = []
    for body, n in zip(bodies, kept):
        own = dict(zip(body_columns, body[2]))
        theirs = dict(zip(census_columns, points[n - 1][5])) if n else {}
        theirs.pop(LEFT_OUT, None)
        note('1.6 a missing value of the point beside one of the body',
             any(theirs.get(name, '') is None and own.get(name) is not None for name in columns))
        values.append([own.get(name) if theirs.get(name) is None else theirs[name] for name in columns])
    return {'chosen': chosen, 'kept': kept, 'columns': columns, 'values': values}


# ---------------------------------------------------------------- section 7

def merged(bodies, ponds, meet, join, most_things=MOST_THINGS):
    """Section 7. Gives the lines, each (bodies, ponds, outline), and the ponds in several lines."""
    one_of(meet, 'touch', 'area')
    one_of(join, 'groups', 'each')
    refuse_first(
        ('Long', lambda: sum(things(o) for o in [*bodies, *ponds]) > most_things),
        ('Corner', lambda: has_far_corner([*bodies, *ponds])))
    met = {b: [p for p, pond in enumerate(ponds, 1) if do_meet(body, pond, meet)]
           for b, body in enumerate(bodies, 1)}
    lines = []
    if join == 'each':
        lines = [([b], met[b]) for b in met]
    else:
        placed = set()
        for first in met:
            if first in placed:
                continue
            group, tied = {first}, set()
            while True:                   # until nothing more is tied to the group
                more_ponds = {p for b in group for p in met[b]}
                more = {b for b in met if more_ponds & set(met[b])} | group
                if more == group and more_ponds == tied:
                    break
                group, tied = more, more_ponds
            placed |= group
            lines.append((sorted(group), sorted(tied)))
            note('1.7 a chain of three bodies or more', len(group) > 2)
    in_a_line = {p for _, tied in lines for p in tied}
    lines += [([], [p]) for p in range(1, len(ponds) + 1) if p not in in_a_line]
    times = Counter(p for _, tied in lines for p in tied)
    return {'lines': [(some, tied, [part for b in some for part in bodies[b - 1]]
                       + [part for p in tied for part in ponds[p - 1]]) for some, tied in lines],
            'several': sorted(p for p in times if times[p] > 1)}
