"""What a water body or a point lies near: a plain program for
experiments/coverage/zones/rule_2.md, one function for each section.

Positions are fractions of a degree and every comparison is exact. kx, ky and the sums of
a ring come from ../zones/zones.py. An outline is [part, ...], a part [ring, ...], a ring
[(x, y), ...]. A line is [part, ...], a part [(x, y), ...]. Missing numbers are -1, and
missing texts and absent lists are None.
"""
import sys
from collections import Counter
from fractions import Fraction
from math import floor, isqrt
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parent.parent / 'zones'))
from zones import TINY, margin, nearest, ring_sums, scales_exact  # noqa: E402

HALF = Fraction(1, 2)
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name):
    seen[name] += 1


class Refused(Exception):
    """The input is refused; the text says why."""


def refuse_unless(ok, why):
    if not ok:
        raise Refused(why)


def answer_or_refusal(function):
    """Gives {'refused': why} in place of an exception."""
    def run(*args, **named):
        try:
            return function(*args, **named)
        except Refused as e:
            note('refused')
            return {'refused': str(e)}
    run.__doc__ = function.__doc__
    return run


# ---------------------------------------------------------------- section 1

def root(q):
    """The nearest whole number to the root of q: (2d - 1)^2 <= 4q < (2d + 1)^2."""
    d = (isqrt(floor(4 * q)) + 1) // 2
    assert 4 * q < (2 * d + 1) ** 2 and (d == 0 or (2 * d - 1) ** 2 <= 4 * q)
    if d > 0 and (2 * d - 1) ** 2 == 4 * q:
        note('root: exactly a half')
    return d


def check_limit(D):
    refuse_unless(isinstance(D, int) and 0 <= D <= 10_000, 'limit out of range')


def in_range(p):
    return -180 <= p[0] <= 180 and -60 <= p[1] <= 60


# ---------------------------------------------------------------- section 2, shapes

def check_outline(outline, widest=2):
    """A body or a watershed. For a river given as an outline `widest` is None."""
    refuse_unless(len(outline) > 0, 'no part')
    refuse_unless(all(len(ring) >= 3 for part in outline for ring in part),
                  'a ring with fewer than 3 corners')
    refuse_unless(all(len(part) > 0 for part in outline), 'a part without a ring')
    corners = corners_of(outline)
    refuse_unless(all(in_range(p) for p in corners), 'a corner out of range')
    if widest is not None:
        for i in (0, 1):
            along = [p[i] for p in corners]
            refuse_unless(max(along) - min(along) <= widest, 'more than 2 degrees across')


def check_line(line):
    refuse_unless(len(line) > 0, 'a line without a part')
    refuse_unless(all(len(part) > 0 for part in line), 'a part of a line without a corner')
    refuse_unless(all(in_range(p) for part in line for p in part), 'a corner out of range')


def corners_of(outline):
    return [p for part in outline for ring in part for p in ring]


def ring_edges(ring):
    return list(zip(ring, ring[1:] + ring[:1]))


def outline_edges(outline):
    return [e for part in outline for ring in part for e in ring_edges(ring)]


def line_edges(line):
    """A part of one corner is an edge from this corner to itself."""
    return [e for part in line for e in (zip(part, part[1:]) if len(part) > 1
                                         else [(part[0], part[0])])]


def on_edge(p, edge):
    (x1, y1), (x2, y2) = edge
    return ((x2 - x1) * (p[1] - y1) == (y2 - y1) * (p[0] - x1)
            and min(x1, x2) <= p[0] <= max(x1, x2) and min(y1, y2) <= p[1] <= max(y1, y2))


def in_ring(p, ring):
    """The ray to the east, without a rule for points on the ring."""
    crossings = 0
    for (x1, y1), (x2, y2) in ring_edges(ring):
        if (y1 > p[1]) != (y2 > p[1]):
            x = x1 + (p[1] - y1) * (x2 - x1) / (y2 - y1)
            if x > p[0]:
                crossings += 1
    return crossings % 2 == 1


def in_part_by_rays(p, part):
    return sum(in_ring(p, ring) for ring in part) % 2 == 1


def in_outline(p, outline):
    """The border belongs to the shape."""
    for part in outline:
        if any(on_edge(p, e) for ring in part for e in ring_edges(ring)):
            note('in outline: on the border')
            return True
        if in_part_by_rays(p, part):
            note('in outline: inside')
            return True
        if in_ring(p, part[0]):
            note('in outline: in a hole of a part')
    return False


# ---------------------------------------------------------------- section 2, distances

def flat_map(latitude):
    """(kx, ky, sure)"""
    exact = scales_exact(latitude)
    return (*[nearest(k) for k in exact], all(margin(k) > TINY for k in exact))


def centre_of(outline):
    A = X = Y = Fraction(0)
    for part in outline:
        for i, ring in enumerate(part):
            a, x, y = ring_sums(ring)         # a ring with A = 0 adds nothing
            sign = 1 if i == 0 else -1
            A, X, Y = A + sign * a, X + sign * x, Y + sign * y
    refuse_unless(A > 0, 'no area')
    c = tuple(Fraction(nearest(v / (3 * A) * 10**9), 10**9) for v in (X, Y))
    refuse_unless(in_range(c), 'a corner out of range')
    return c


def point_edge(p, edge, kx, ky):
    """Squared distance from a point to an edge, in square millimetres."""
    (x1, y1), (x2, y2) = edge
    ax, ay = (x2 - x1) * kx, (y2 - y1) * ky
    bx, by = (p[0] - x1) * kx, (p[1] - y1) * ky
    length2 = ax * ax + ay * ay
    t = 0 if length2 == 0 else min(max((ax * bx + ay * by) / Fraction(length2), 0), 1)
    dx, dy = bx - t * ax, by - t * ay
    return dx * dx + dy * dy


def side(a, b, p):
    v = (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])
    return (v > 0) - (v < 0)


def edge_edge(e, f, kx, ky):
    """Squared distance between two edges. It is 0 when they cross. If they do not cross
    it is reached at one of the four ends."""
    (a, b), (c, d) = e, f
    if side(a, b, c) * side(a, b, d) < 0 and side(c, d, a) * side(c, d, b) < 0:
        note('distance: edges cross')
        return Fraction(0)
    return min(point_edge(a, f, kx, ky), point_edge(b, f, kx, ky),
               point_edge(c, e, kx, ky), point_edge(d, e, kx, ky))


def distance2(outline, kind, other, kx, ky):
    """Squared distance between an outline and another shape, `kind` line or outline."""
    if kind == 'line':
        corners, edges = [p for part in other for p in part], line_edges(other)
    else:
        corners, edges = corners_of(other), outline_edges(other)
    if any(in_outline(p, outline) for p in corners):
        note('distance: a corner of the other in the outline')
        return Fraction(0)
    if kind == 'outline' and any(in_outline(p, other) for p in corners_of(outline)):
        note('distance: a corner of the outline in the other')
        return Fraction(0)
    return min(edge_edge(e, f, kx, ky) for e in outline_edges(outline) for f in edges)


def point_distance2(p, outline, kx, ky):
    if in_outline(p, outline):
        return Fraction(0)
    return min(point_edge(p, e, kx, ky) for e in outline_edges(outline))


# ---------------------------------------------------------------- section 3

@answer_or_refusal
def on_drainage(body, lines):
    """Does the body touch a line?"""
    check_outline(body)
    for line in lines:
        check_line(line)
    # touching does not depend on the scales
    touches = any(distance2(body, 'line', line, 1, 1) == 0 for line in lines)
    if touches:
        note('section 3: touches')
    else:
        note('section 3: does not touch')
    return touches


@answer_or_refusal
def body_line_distance(body, line):
    """The distance in mm, for examples 3 and 5."""
    check_outline(body)
    check_line(line)
    kx, ky, _ = flat_map(centre_of(body)[1])
    return root(distance2(body, 'line', line, kx, ky))


# ---------------------------------------------------------------- section 4

FIELDS = {'river': ('name', 'number', 'code'), 'canal': ('name', 'code', 'project')}
NAMED = {'river': ('name', 'number'), 'canal': ('name', 'code')}


def match(kind, features, body, kx, ky, D, pick, unnamed):
    """(place in the list, squared distance) of the matching feature, or None."""
    near = []
    for i, feature in enumerate(features):
        if unnamed == 'skip' and all(feature.get(f) is None for f in NAMED[kind]):
            note('section 4: without a name, left out')
            continue
        d2 = distance2(body, feature['kind'], feature['shape'], kx, ky)
        if d2 == (1000 * D) ** 2:
            note('section 4: exactly at the limit')
        if d2 <= (1000 * D) ** 2:
            near.append((i, d2))
    if not near:
        return None
    if pick == 'first':
        note('section 4: the first')
        return near[0]
    smallest = min(d2 for _, d2 in near)
    equal = [(i, d2) for i, d2 in near if d2 == smallest]
    if len(equal) > 1:
        note('section 4: equally near')
    note('section 4: the nearest')
    return equal[0]


@answer_or_refusal
def river_or_canal(body, rivers, canals, D=500, partial='plain', pick='nearest',
                   unnamed='accept'):
    """Each feature is {'kind': 'line' or 'outline', 'shape': ..., and its fields}. The
    answer has the place of the match in its list, its fields and its distance in mm."""
    refuse_unless(partial in ('plain', 'unknown') and pick in ('nearest', 'first')
                  and unnamed in ('accept', 'skip'), 'an argument')
    check_limit(D)
    check_outline(body)
    for feature in (rivers or []) + (canals or []):
        if feature['kind'] == 'line':
            check_line(feature['shape'])
        else:
            check_outline(feature['shape'], widest=None)
    kx, ky, sure = flat_map(centre_of(body)[1])
    out = {'type': None, 'match': None, 'fields': None, 'distance': -1,
           'rivers there': rivers is not None, 'canals there': canals is not None,
           'sure': sure}
    if rivers is None and canals is None:
        note('section 4: both absent')
        return {**out, 'type': 'unknown'}
    if rivers is None and partial == 'unknown':
        note('section 4: rivers absent, unknown')
        return {**out, 'type': 'unknown'}
    for kind, features in (('river', rivers), ('canal', canals)):
        if features is None:
            if kind == 'canal' and partial == 'unknown':
                note('section 4: canals absent, unknown')
                return {**out, 'type': 'unknown'}
            continue
        found = match(kind, features, body, kx, ky, D, pick, unnamed)
        if found:
            if kind == 'river':
                note('section 4: river')
            else:
                note('section 4: canal')
            i, d2 = found
            return {**out, 'type': kind, 'match': i, 'distance': root(d2),
                    'fields': {f: features[i].get(f) for f in FIELDS[kind]}}
    note('section 4: individual')
    return {**out, 'type': 'individual'}


# ---------------------------------------------------------------- section 5

def pixel_at(p, grid):
    """(row, column) of the pixel that holds p: its west and north side belong to it."""
    x0, y0, dx, dy = grid
    return floor((y0 - p[1]) / dy), floor((p[0] - x0) / dx)


def pixel_centre(row, column, grid):
    x0, y0, dx, dy = grid
    return x0 + (column + HALF) * dx, y0 - (row + HALF) * dy


def check_grid(grid):
    refuse_unless(grid[2] > 0 and grid[3] > 0, 'dx or dy not above 0')


def value_at(row, column, layer):
    """A number of the map, -1 when it is missing."""
    values = layer['values']
    if not (0 <= row < len(values) and 0 <= column < len(values[row])):
        note('section 5: outside the map')
        return -1
    v = values[row][column]
    if v == layer['nodata']:
        note('section 5: no data')
        return -1
    return v


def largest(values):
    return max((v for v in values if v != -1), default=-1)


def squares(pixels, grid):
    """The outline of a set of pixels, with a part for each pixel."""
    x0, y0, dx, dy = grid
    return [[[(x0 + c * dx, y0 - r * dy), (x0 + (c + 1) * dx, y0 - r * dy),
              (x0 + (c + 1) * dx, y0 - (r + 1) * dy), (x0 + c * dx, y0 - (r + 1) * dy)]]
            for r, c in pixels]


@answer_or_refusal
def order_and_catchment(order_map, catchment_map, pick='fine', pixels=None, grid=None,
                        outline=None, one_pixel=9):
    """A map is {'grid': (x0, y0, dx, dy), 'values': rows, 'nodata': number or None}.
    The body is `pixels` [(row, column), ...] of `grid`, or `outline`. `fine` needs the
    pixels. `coarse` takes the outline, or the squares of the pixels."""
    refuse_unless(pick in ('fine', 'coarse'), 'an argument')
    for g in [order_map['grid'], catchment_map['grid']] + ([grid] if grid else []):
        check_grid(g)
    if pick == 'fine':
        refuse_unless(pixels is not None, '`fine` needs the pixels of the body')
        check_outline(squares(pixels, grid))
    else:
        if outline is None:
            outline = squares(pixels, grid)
        check_outline(outline)
    result = []
    for layer in (order_map, catchment_map):
        if pick == 'fine':
            found = [value_at(*pixel_at(pixel_centre(r, c, grid), layer['grid']), layer)
                     for r, c in pixels]
        else:
            found = [value_at(r, c, layer) for r in range(len(layer['values']))
                     for c in range(len(layer['values'][r]))
                     if any(in_part_by_rays(pixel_centre(r, c, layer['grid']), part)
                            for part in outline)]
            if not found:
                note('section 5: coarse, no centre in the outline')
        result.append(largest(found))
    n, catchment = result
    if n == -1 or catchment == -1 or n < 1:
        note('section 5: fits not given')
        fits = None
    else:
        fits = one_pixel * 2 ** (n - 1) <= catchment
        if fits:
            note('section 5: fits')
        else:
            note('section 5: does not fit')
    return {'order': n, 'catchment': catchment, 'fits': fits}


# ---------------------------------------------------------------- section 6

def check_shares(years, k, kr, krz):
    refuse_unless(len(years) == len(k) == len(kr) == len(krz),
                  'lists of shares of different length')
    refuse_unless(all(isinstance(v, int) and -1 <= v <= 10_000 for v in k + kr + krz),
                  'a share out of range')


def best_of(years, values):
    """The earliest year with the largest value, if this is above 0."""
    top = max(values, default=0)
    if top <= 0:
        return None
    if values.count(top) > 1:
        note('section 6: equal years')
    return years[values.index(top)], top


def best_year_plain(years, k, kr, krz, score):
    """(year, score) or None"""
    if score == 'lead':
        for values in (krz, kr, k):
            best = best_of(years, values)
            if best:
                note('section 6: lead')
                return best
    else:
        # a year with a missing share gets -1, which is never above 0
        sums = [-1 if -1 in v else sum(v) for v in zip(k, kr, krz)]
        best = best_of(years, sums)
        if best:
            note('section 6: sum')
            return best
    note('section 6: no best year')
    return None


@answer_or_refusal
def best_year(years, k, kr, krz, score='sum'):
    refuse_unless(score in ('lead', 'sum'), 'an argument')
    check_shares(years, k, kr, krz)
    return best_year_plain(years, k, kr, krz, score)


@answer_or_refusal
def year_of_layer(bodies, score='sum', layer='votes'):
    """bodies: [[years, k, kr, krz], ...]. One year, or None."""
    refuse_unless(score in ('lead', 'sum') and layer in ('top', 'votes'), 'an argument')
    for b in bodies:
        check_shares(*b)
    best = [best_year_plain(*b, score) for b in bodies]
    best = [b for b in best if b is not None]
    if not best:
        note('section 6: layer without a year')
        return None
    if layer == 'top':
        top = max(s for _, s in best)
        years = [y for y, s in best if s == top]
        if len(set(years)) > 1:
            note('section 6: top, equal scores of different years')
        return years[0]
    votes = Counter(y for y, _ in best)
    most = [y for y in votes if votes[y] == max(votes.values())]
    if len(most) > 1:
        note('section 6: votes, equal')
    return min(most)


# ---------------------------------------------------------------- section 7

@answer_or_refusal
def farthest_corner(body, parts='all'):
    refuse_unless(parts in ('all', 'first'), 'an argument')
    check_outline(body)
    c = centre_of(body)
    kx, ky, sure = flat_map(c[1])
    corners = [p for part in (body if parts == 'all' else body[:1]) for p in part[0]]
    d2 = [((p[0] - c[0]) * kx) ** 2 + ((p[1] - c[1]) * ky) ** 2 for p in corners]
    if len({p for p, d in zip(corners, d2) if d == max(d2)}) > 1:
        note('section 7: equally far')
    note('section 7: a corner')
    i = d2.index(max(d2))
    return {'corner': corners[i], 'distance': root(d2[i]), 'sure': sure}


# ---------------------------------------------------------------- section 8

@answer_or_refusal
def nearest_water(point, maps, grid, D=1500, need=2):
    refuse_unless(in_range(point), 'a point out of range')
    check_limit(D)
    refuse_unless(len(maps) > 0, 'no map')
    refuse_unless(len({tuple(len(row) for row in m) for m in maps}) == 1
                  and len({len(row) for row in maps[0]}) <= 1, 'maps of different size')
    check_grid(grid)
    refuse_unless(isinstance(need, int) and 1 <= need <= len(maps), '`need` out of range')
    rows, columns = len(maps[0]), len(maps[0][0]) if maps[0] else 0
    x0, y0, dx, dy = grid
    kx, ky, sure = flat_map(point[1])

    def on_map(x, y):
        return x0 <= x <= x0 + columns * dx and y0 - rows * dy <= y <= y0

    def water(r, c):
        return sum(m[r][c] in (2, 3, 4) for m in maps) >= need

    x, y = point
    east, north = Fraction(1000 * D, kx), Fraction(1000 * D, ky)
    reaches = all(on_map(*p) for p in ((x - east, y), (x + east, y), (x, y + north), (x, y - north)))
    if reaches:
        note('section 8: reaches')
    out = {'reaches': reaches, 'sure': sure}
    r, c = pixel_at(point, grid)
    if not (0 <= r < rows and 0 <= c < columns):
        note('section 8: the point is on no pixel')
    elif water(r, c):
        note('section 8: here')
        return {**out, 'answer': 'here', 'position': point, 'distance': 0}
    best, equal = None, False
    for r in range(rows):
        for c in range(columns):
            if water(r, c):
                p = pixel_centre(r, c, grid)
                d2 = ((p[0] - x) * kx) ** 2 + ((p[1] - y) * ky) ** 2
                if d2 == (1000 * D) ** 2:
                    note('section 8: exactly at the limit')
                if d2 > (1000 * D) ** 2:
                    note('section 8: water beyond the limit')
                elif best is None or d2 < best[0]:
                    best, equal = (d2, p), False
                elif d2 == best[0]:
                    equal = True
    if best is None:
        note('section 8: none')
        return {**out, 'answer': 'none', 'position': None, 'distance': -1}
    if equal:
        note('section 8: equally near')
    note('section 8: near')
    return {**out, 'answer': 'near', 'position': best[1], 'distance': root(best[0])}


# ---------------------------------------------------------------- section 9

@answer_or_refusal
def watersheds_near(point, watersheds, D=1500):
    """The places in the list of those that are near, with their distance in mm, and the
    places of those that are refused, with the reason."""
    refuse_unless(in_range(point), 'a point out of range')
    check_limit(D)
    kx, ky, sure = flat_map(point[1])
    near, refused = [], []
    for i, w in enumerate(watersheds):
        try:
            check_outline(w)
        except Refused as e:
            note('section 9: a watershed refused')
            refused.append([i, str(e)])
            continue
        d2 = point_distance2(point, w, kx, ky)
        if d2 == (1000 * D) ** 2:
            note('section 9: exactly at the limit')
        if d2 <= (1000 * D) ** 2:
            note('section 9: near')
            near.append([i, root(d2)])
        else:
            note('section 9: too far')
    return {'near': near, 'refused watersheds': refused, 'sure': sure}
