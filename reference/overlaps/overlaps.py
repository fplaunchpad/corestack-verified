"""The area that two shapes share, and what is made of it: a plain program for
experiments/coverage/overlaps/rule.md, one function for each section.

Every number is an exact fraction until it is given out. A ring is [(x, y), ...], a part
[ring, ...] with the outer ring first, a shape [part, ...]. A layer is
[(shape, key), ...]. What is not known is None.

Each answer has the rounded results of the rule, and under `exact` the fractions behind
them. Areas are in square centimetres.
"""
import struct
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor, isfinite

HALF = Fraction(1, 2)
MILLION = 1_000_000
TEN_THOUSAND = 10_000
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name):
    seen[name] += 1


class Refused(Exception):
    """`level` is 'run' when the whole run is refused and 'shape' when it is only W."""

    def __init__(self, level, why):
        super().__init__(why)
        self.level, self.why = level, why


def refuse_unless(ok, level, why):
    if not ok:
        raise Refused(level, why)


# ---------------------------------------------------------------- section 1

def nearest(v):
    """The nearest whole number, a half up."""
    v = Fraction(v)
    if v - floor(v) == HALF:
        note('nearest: exactly a half')
    return floor(v + HALF)


def exact(v):
    """The fraction of a number in a file or in 64 bits. None if it is not a number."""
    if isinstance(v, bool) or v is None:
        return None
    if isinstance(v, float):
        return Fraction(repr(v)) if isfinite(v) else None
    try:
        return Fraction(v)
    except (ValueError, TypeError, ZeroDivisionError):
        return None


def exact_32(v):
    """The fraction of a number stored in 32 bits: the shortest decimal text that gives
    it back, and the nearest one of that length."""
    if not isfinite(v):
        return None
    q = Fraction(v)
    if q == 0:
        return q
    bits = struct.pack('f', v)
    top = 1 + int(f'{abs(v):.17e}'.split('e')[1])
    for digits in range(1, 12):
        unit = Fraction(10) ** (top - digits)
        fits = [c for c in (floor(q / unit) * unit, ceil(q / unit) * unit)
                if struct.pack('f', float(c)) == bits]
        if fits:
            return min(fits, key=lambda c: abs(c - q))
    raise AssertionError('no decimal text gives the number back')


# ---------------------------------------------------------------- section 2

def edges_of(ring):
    """Each corner with the next one, and the last with the first."""
    return list(zip(ring, ring[1:] + ring[:1]))


def in_ring(p, ring):
    """A ray to the east crosses an odd number of edges. A corner at the height of the
    ray counts as south of it, as for a ray that points slightly further north."""
    crossed = 0
    for (x1, y1), (x2, y2) in edges_of(ring):
        if (y1 > p[1]) != (y2 > p[1]):
            if x1 + (p[1] - y1) * (x2 - x1) / (y2 - y1) > p[0]:
                crossed += 1
    if crossed and crossed % 2 == 0:
        note('point: the ray crosses a ring an even number of times')
    return crossed % 2 == 1


def in_part(p, part):
    inside = [in_ring(p, ring) for ring in part]
    odd = sum(inside) % 2 == 1
    if any(inside):
        if odd and not inside[0]:
            note('point: in a hole that sticks out, so in the part')
        elif odd and sum(inside) > 1:
            note('point: in two holes, so in the part')
        elif not odd:
            note('point: in a hole, so not in the part')
    return odd


def in_shape(p, shape):
    parts = sum(in_part(p, part) for part in shape)
    if parts > 1:
        note('point: in two parts of a shape')
    return parts > 0


# ---------------------------------------------------------------- section 3, K_j

F_EARTH = 1 / Fraction('298.257223563')
E2 = F_EARTH * (2 - F_EARTH)
A2 = Fraction(6378137) ** 2
FINE = 10**45


def down(v):
    return Fraction(floor(v * FINE), FINE)


def up(v):
    return Fraction(ceil(v * FINE), FINE)


def alternating(term_of, count):
    """Bounds of a sum of terms that fall in size and change sign: any two sums that
    follow each other lie on the two sides of it."""
    total = Fraction(0)
    for k in range(count):
        before, total = total, total + (-1) ** k * term_of(k)
    return min(before, total), max(before, total)


def pi_bounds():
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    a = alternating(lambda k: Fraction(1, (2 * k + 1) * 5 ** (2 * k + 1)), 36)
    b = alternating(lambda k: Fraction(1, (2 * k + 1) * 239 ** (2 * k + 1)), 12)
    return down(16 * a[0] - 4 * b[1]), up(16 * a[1] - 4 * b[0])


PI = pi_bounds()


def sine_bounds(degrees):
    """For 0 to 90 degrees, where the sine grows. The terms of its series fall from the
    first on for angles up to 2."""
    def one(x):
        terms = [x]
        for k in range(1, 22):
            terms.append(terms[-1] * x * x / ((2 * k) * (2 * k + 1)))
        return alternating(terms.__getitem__, len(terms))
    low, high = down(PI[0] * degrees / 180), up(PI[1] * degrees / 180)
    return down(max(one(low)[0], Fraction(0))), up(one(high)[1])


def z_bounds(t_low, t_high):
    """z(t) grows with t. artanh(e t) / e is t + e^2 t^3 / 3 + e^4 t^5 / 5 + ..., so no
    root is needed. The terms from the 26th on are below a geometric series."""
    def one(t):
        q = E2 * t * t
        total, power = Fraction(0), t
        for k in range(25):
            total += power / (2 * k + 1)
            power = up(power * q)
        return t / (1 - q), total, power / (1 - q)
    first, total, _ = one(t_low)
    # `power` is rounded up at most 25 times, by less than 1 / FINE each time
    low = down((first + total) / 2 - Fraction(25, FINE))
    first, total, rest = one(t_high)
    return low, up((first + total + rest) / 2)


@lru_cache(maxsize=None)
def strip_bounds(j):
    """Bounds of the area of the cell of strip j before it is rounded, in cm2."""
    if j < 0:
        return strip_bounds(-1 - j)          # the strip as far from the equator
    s = z_bounds(*sine_bounds(Fraction(j, 100)))
    n = z_bounds(*sine_bounds(Fraction(j + 1, 100)))
    scale = Fraction(TEN_THOUSAND, 180_000) * A2 * (1 - E2)
    return scale * PI[0] * (n[0] - s[1]), scale * PI[1] * (n[1] - s[0])


@lru_cache(maxsize=None)
def K(j):
    low, high = strip_bounds(j)
    assert low <= high and floor(low + HALF) == floor(high + HALF), 'K is not sure'
    return floor(low + HALF)


# ---------------------------------------------------------------- section 3, areas

def slanted(shape):
    """The edges that are not level, the south end first, and the ring of each."""
    return [((*min(e, key=lambda p: p[1]), *max(e, key=lambda p: p[1])), (i, k))
            for i, part in enumerate(shape) for k, ring in enumerate(part)
            for e in edges_of(ring) if e[0][1] != e[1][1]]


def x_at(edge, y):
    x1, y1, x2, y2 = edge
    return x1 + (y - y1) * (x2 - x1) / (y2 - y1)


def crossing_height(e, f):
    """The latitude at which two edges cross, inside both of them, or None."""
    low, high = max(e[1], f[1]), min(e[3], f[3])
    if low >= high:
        return None
    at_low, at_high = x_at(e, low) - x_at(f, low), x_at(e, high) - x_at(f, high)
    if at_low * at_high >= 0:                # they meet at an end, are one line, or do not meet
        return None
    return low + (high - low) * at_low / (at_low - at_high)


def by_strip(first, second=None):
    """{j: square degrees} of the points in `first`, or in both shapes, for each strip.

    The plane is cut level at every corner and every crossing. Between two cuts the edges
    stand side by side, and between two neighbours is a trapezoid that is in a shape as a
    whole or not at all. One point of it decides."""
    shapes = [first] if second is None else [first, second]
    edges = [(e, (s, *ring)) for s, shape in enumerate(shapes) for e, ring in slanted(shape)]
    ends = [[y for e, r in edges if r[0] == s for y in (e[1], e[3])] for s in range(len(shapes))]
    if not all(ends):
        return {}
    bottom, top = max(min(ys) for ys in ends), min(max(ys) for ys in ends)
    cuts = {y for ys in ends for y in ys if bottom <= y <= top}
    for i, (e, r) in enumerate(edges):
        for f, q in edges[:i]:
            y = crossing_height(e, f)
            if y is not None:
                note('edges: a ring crosses itself' if r == q else 'edges: two rings cross')
                cuts.add(y)
    out = {}
    cuts = sorted(y for y in cuts if bottom <= y <= top)
    for south, north in zip(cuts, cuts[1:]):
        middle = (south + north) / 2
        here = sorted(((x_at(e, middle), e, r) for e, r in edges if e[1] <= south and north <= e[3]),
                      key=lambda h: h[0])
        for (x1, west, r), (x2, east, q) in zip(here, here[1:]):
            if x1 == x2:
                note('edges: one line in two shapes' if r[0] != q[0] else 'edges: one line twice in a shape')
                continue
            if not all(in_shape(((x1 + x2) / 2, middle), shape) for shape in shapes):
                continue
            j = floor(south * 100)
            if south * 100 == j:
                note('strips: starts at a border')
            while Fraction(j, 100) < north:
                low, high = max(south, Fraction(j, 100)), min(north, Fraction(j + 1, 100))
                y = (low + high) / 2
                out[j] = out.get(j, 0) + (high - low) * (x_at(east, y) - x_at(west, y))
                if high < north:
                    note('strips: cut by a border')
                j += 1
    return out


def area(first, second=None, surface='steps'):
    """The area of a shape, or the shared area of two. With `degrees` every K_j is 1."""
    return sum((100_000 * (K(j) if surface == 'steps' else 1) * a
                for j, a in by_strip(first, second).items()), Fraction(0))


# ---------------------------------------------------------------- section 14, checks

def check_argument(value, allowed):
    refuse_unless(value in allowed, 'run', 'an argument that the rule does not know')


def check_limit(v):
    v = exact(v)
    refuse_unless(v is not None and 0 <= v <= 1, 'run', 'least, enough or known not from 0 to 1')
    return v


def exact_shape(shape):
    return [[[(exact(x), exact(y)) for x, y in ring] for ring in part] for part in shape]


def corners_within(shape, north):
    return all(x is not None and y is not None and abs(x) <= 180 and abs(y) <= north
               for part in shape for ring in part for x, y in ring)


def is_whole(v, low, high):
    return isinstance(v, int) and not isinstance(v, bool) and low <= v <= high


def check_layer(layer):
    layer = [(exact_shape(shape), key) for shape, key in layer]
    refuse_unless(all(corners_within(shape, 90) for shape, _ in layer), 'run',
                  'a corner of the layer that is not a number or out of range')
    refuse_unless(all(is_whole(key, 0, 10**9) for _, key in layer), 'run', 'a key out of range')
    return layer


def check_grid(grid, maps):
    """The number of rows and columns. A map is a list of rows."""
    refuse_unless(len(maps) > 0, 'run', 'no map')
    x0, y0, dx, dy = grid = [exact(v) for v in grid]
    refuse_unless(None not in grid and dx > 0 and dy > 0, 'run', 'dx or dy not above 0')
    rows = len(maps[0])
    columns = len(maps[0][0]) if rows else 0
    refuse_unless(rows > 0 and columns > 0, 'run', 'no pixel')
    refuse_unless(all(len(m) == rows and all(len(row) == columns for row in m) for m in maps),
                  'run', 'maps on different grids')
    refuse_unless(-180 <= x0 and x0 + columns * dx <= 180 and y0 <= 60 and y0 - rows * dy >= -60,
                  'run', 'a grid out of range')
    return grid, rows, columns


def check_W(W, surface):
    """W in fractions and its area. Called after all checks of the run."""
    W = exact_shape(W)
    refuse_unless(corners_within(W, 60), 'shape', 'a corner out of range')
    A = area(W, surface=surface)
    refuse_unless(A > 0, 'shape', 'no area')
    return W, A


def for_each(shapes, function, *args, **named):
    """One answer for each shape. A refusal of the run stands in place of all of them."""
    answers = []
    for W in shapes:
        try:
            answers.append(function(W, *args, **named))
        except Refused as e:
            note(f'refused: {e.level}')
            if e.level == 'run':
                return {'refused': 'run', 'why': e.why}
            answers.append({'refused': 'shape', 'why': e.why})
    return answers


# ---------------------------------------------------------------- section 5

def share(part, whole):
    return nearest(part / whole * MILLION)


def given_area(v, surface):
    return nearest(v) if surface == 'steps' else None


def measure(W, layer, surface):
    """The shared area of each key that is met, C and D. The region of a key is the shape
    made of all parts of its polygons."""
    regions = {}
    for shape, key in layer:
        if key == 0:
            note('layer: a polygon without a key')
        else:
            regions.setdefault(key, []).extend(shape)
    met = {}
    for key in sorted(regions):
        v = area(W, regions[key], surface)
        if v > 0:
            met[key] = v
        else:
            note('layer: a key that is not met')
    C = area(W, [part for shape in regions.values() for part in shape], surface)
    D = sum(met.values(), Fraction(0)) - C
    note('layer: regions overlap in W' if D > 0 else 'layer: no overlap in W')
    return met, C, D


def shares_of_layer(W, layer, surface='steps'):
    """Section 5: the area, each key that is met, the open share and the double share."""
    check_argument(surface, ('steps', 'degrees'))
    layer = check_layer(layer)
    W, A = check_W(W, surface)
    met, C, D = measure(W, layer, surface)
    if any(v < HALF for v in met.values()) and surface == 'steps':
        note('layer: a key is met with area 0 after rounding')
    return {'area': given_area(A, surface),
            'keys': [{'key': k, 'area': given_area(v, surface), 'share': share(v, A)}
                     for k, v in met.items()],
            'open': share(A - C, A), 'double': share(D, A),
            'exact': {'A': A, 'I': list(met.values()), 'C': C, 'D': D}}


# ---------------------------------------------------------------- section 6

def in_order(met):
    return sorted(met, key=lambda k: (-met[k], k))


def first_of(met, A, enough, surface):
    """The largest of the areas, or None if there is none."""
    if not met:
        note('largest: none')
        return None
    k = in_order(met)[0]
    tie = sum(v == met[k] for v in met.values()) > 1
    if tie:
        note('largest: a tie')
    if met[k] / A == enough:
        note('largest: share exactly `enough`')
    ok = met[k] / A >= enough
    note('largest: enough' if ok else 'largest: not enough')
    return {'key': k, 'area': given_area(met[k], surface), 'share': share(met[k], A),
            'tie': tie, 'enough': ok, 'exact': met[k] / A}


def largest(W, layer, enough=0, surface='steps'):
    check_argument(surface, ('steps', 'degrees'))
    enough, layer = check_limit(enough), check_layer(layer)
    W, A = check_W(W, surface)
    return {'largest': first_of(measure(W, layer, surface)[0], A, enough, surface)}


def listed(W, layer, least, surface='steps'):
    """The keys in order whose share is at least `least`."""
    check_argument(surface, ('steps', 'degrees'))
    least, layer = check_limit(least), check_layer(layer)
    W, A = check_W(W, surface)
    met = measure(W, layer, surface)[0]
    if any(v / A == least for v in met.values()):
        note('list: share exactly `least`')
    out = [k for k in in_order(met) if met[k] / A >= least]
    note('list: a key left out' if len(out) < len(met) else 'list: all keys')
    if not out:
        note('list: empty')
    return {'list': [{'key': k, 'area': given_area(met[k], surface), 'share': share(met[k], A)}
                     for k in out], 'exact': [met[k] / A for k in out]}


# ---------------------------------------------------------------- section 7

def specific_yield(W, polygons, known=HALF, surface='steps'):
    """`polygons` is [(shape, yield or None), ...], the yields in ten-thousandths. The
    results are in millionths."""
    check_argument(surface, ('steps', 'degrees'))
    known = check_limit(known)
    layer = check_layer([(shape, i) for i, (shape, _) in enumerate(polygons, 1)])
    yields = {i: y for i, (_, y) in enumerate(polygons, 1) if y is not None}
    refuse_unless(all(is_whole(y, 0, TEN_THOUSAND) for y in yields.values()), 'run',
                  'a yield out of range')
    W, A = check_W(W, surface)
    met, C, D = measure(W, [(shape, i) for shape, i in layer if i in yields], surface)
    total = sum((v * Fraction(yields[i], TEN_THOUSAND) for i, v in met.items()), Fraction(0))
    if any(yields[i] == 0 for i in met):
        note('yield: a yield of 0')
    if C / A == known:
        note('yield: known share exactly `known`')
    if C == 0:
        note('yield: nothing is known')
    part = total / sum(met.values()) if C > 0 and C / A >= known else None
    note('yield: known part not known' if part is None else 'yield: known part given')
    return {'whole': share(total, A), 'known share': share(C, A),
            'known part': None if part is None else nearest(part * MILLION), 'double': share(D, A),
            'exact': {'whole': total / A, 'known share': C / A, 'known part': part, 'double': D / A}}


# ---------------------------------------------------------------- section 8

def rocks(W, layer, alluvium, by='rock', surface='steps'):
    check_argument(surface, ('steps', 'degrees'))
    check_argument(by, ('rock', 'polygon'))
    layer = check_layer(layer)
    refuse_unless(is_whole(alluvium, 1, 10**9), 'run', 'a key out of range')
    W, A = check_W(W, surface)
    met, C, D = measure(W, layer, surface)
    if by == 'rock':
        top = first_of(met, A, 0, surface)
        rock = top and top['key']
    else:                      # each polygon with a rock is a key by its position
        single = {i: area(W, shape, surface) for i, (shape, key) in enumerate(layer, 1) if key != 0}
        top = first_of({i: v for i, v in single.items() if v > 0}, A, 0, surface)
        rock = top and layer[top['key'] - 1][1]
        if top and rock != in_order(met)[0]:
            note('rocks: the largest polygon is not of the largest rock')
    kind = 'No Data' if rock is None else 'Alluvium' if rock == alluvium else 'Hard-Rock'
    note(f'rocks: {kind}')
    if rock is not None and A - C > max(met.values()):
        note('rocks: more open than any rock')
    return {'rocks': [{'key': k, 'area': given_area(v, surface), 'share': share(v, A)}
                      for k, v in met.items()],
            'none': share(A - C, A), 'double': share(D, A), 'dominant': rock,
            'tie': bool(top and top['tie']), 'class': kind,
            'exact': {'shares': [v / A for v in met.values()], 'none': (A - C) / A, 'double': D / A}}


# ---------------------------------------------------------------- section 9

def extraction_stage(W, polygons, enough=0, surface='steps'):
    """`polygons` is [(shape, class or None, other attributes), ...]."""
    check_argument(surface, ('steps', 'degrees'))
    enough = check_limit(enough)
    layer = check_layer([(p[0], i) for i, p in enumerate(polygons, 1)])
    W, A = check_W(W, surface)
    top = first_of(measure(W, layer, surface)[0], A, enough, surface)
    if top is None or not top['enough']:
        return {'class': 'No Data', 'polygon': None, 'attributes': None, 'area': None,
                'share': None, 'tie': bool(top and top['tie'])}
    _, name, attributes = polygons[top['key'] - 1]
    if name is None or not name.strip():
        note('extraction: the largest has no class')
        name = 'No Data'
    else:
        note('extraction: class given')
    return {'class': name, 'polygon': top['key'], 'attributes': attributes, 'area': top['area'],
            'share': top['share'], 'tie': top['tie'], 'exact': top['exact']}


# ---------------------------------------------------------------- section 10

def as_one_shape(shapes):
    """All watersheds of a tehsil as one shape with many parts."""
    return [part for shape in shapes for part in shape]


def zones_of_tehsil(watersheds, layer, least=Fraction(1, 1000), surface='steps'):
    """An empty list means: in no zone."""
    return listed(as_one_shape(watersheds), layer, least, surface)


def zone_of_area(W, layer, surface='steps'):
    """None means: in no zone."""
    return largest(W, layer, 0, surface)


# ---------------------------------------------------------------- sections 11 and 12

def pixel(grid, r, c):
    x0, y0, dx, dy = grid
    west, east, south, north = x0 + c * dx, x0 + (c + 1) * dx, y0 - (r + 1) * dy, y0 - r * dy
    return [[[(west, south), (east, south), (east, north), (west, north)]]]


def shared_pixels(W, grid, rows, columns, surface):
    """{(row, column): shared area} of the pixels that the farm meets."""
    xs, ys = zip(*(p for part in W for ring in part for p in ring))
    out = {}
    for r in range(rows):
        for c in range(columns):
            box = pixel(grid, r, c)
            (west, south), _, (east, north), _ = box[0][0]
            if east <= min(xs) or west >= max(xs) or north <= min(ys) or south >= max(ys):
                continue
            v = area(W, box, surface)
            if v > 0:
                out[r, c] = v
    note('pixels: the farm meets the grid' if out else 'pixels: the farm is outside the grid')
    return out


def farm_mean(W, grid, values, enough=0, surface='steps'):
    """`values` is one band, a list of rows. None and negative numbers are missing."""
    check_argument(surface, ('steps', 'degrees'))
    enough = check_limit(enough)
    grid, rows, columns = check_grid(grid, [values])
    values = [[exact(v) for v in row] for row in values]
    W, A = check_W(W, surface)
    counts, total = Fraction(0), Fraction(0)
    for (r, c), v in shared_pixels(W, grid, rows, columns, surface).items():
        value = values[r][c]
        if value is None:
            note('mean: a pixel without a value')
        elif value < 0:
            note('mean: a negative value')
        else:
            note('mean: a value of 0' if value == 0 else 'mean: a value above 0')
            counts, total = counts + v, total + v * value
    if counts == 0:
        note('mean: no pixel counts')
    elif counts / A == enough:
        note('mean: known share exactly `enough`')
    mean = total / counts if counts > 0 and counts / A >= enough else None
    if mean is None and counts > 0:
        note('mean: not enough')
    return {'known share': share(counts, A), 'mean': None if mean is None else nearest(mean * TEN_THOUSAND),
            'exact': {'known share': counts / A, 'mean': mean}}


TIMES = {8: 1, 9: 1, 10: 2, 11: 3}


def farm_intensity(W, grid, maps, gap='known', enough=0, surface='steps'):
    """One answer for each map, in their order. All maps decide on E."""
    check_argument(surface, ('steps', 'degrees'))
    check_argument(gap, ('known', 'zero'))
    enough = check_limit(enough)
    grid, rows, columns = check_grid(grid, maps)
    W, A = check_W(W, surface)
    shared = shared_pixels(W, grid, rows, columns, surface)
    return {'years': [one_year(shared, maps, t, A, gap, enough) for t in range(len(maps))]}


def one_year(shared, maps, t, A, gap, enough):
    def code(p, year):
        return maps[year][p[0]][p[1]]
    known = {p for p in shared if code(p, t) in range(1, 14)}
    known_share = sum((shared[p] for p in known), Fraction(0)) / A
    if known_share == 0 or known_share < enough:
        note('intensity: nothing known' if known_share == 0 else 'intensity: not enough')
        return {'known share': nearest(known_share * MILLION), 'E share': None, 'intensity': None,
                'exact': {'known share': known_share, 'E share': None, 'intensity': None}}
    if known_share == enough:
        note('intensity: known share exactly `enough`')
    used = known if gap == 'known' else set(shared)
    if used != known:
        note('intensity: zero, a pixel without a code is used')
    crops = {p for p in used if any(code(p, year) in TIMES for year in range(len(maps)))}
    if any(code(p, t) not in TIMES for p in crops):
        note('intensity: a pixel is cropped only in another year')
    E = sum((shared[p] for p in crops), Fraction(0))
    note('intensity: E is above 0' if E else 'intensity: E is 0')
    total = sum((shared[p] * TIMES.get(code(p, t), 0) for p in crops), Fraction(0))
    value = total / E if E else Fraction(0)
    return {'known share': nearest(known_share * MILLION), 'E share': share(E, A),
            'intensity': nearest(value * TEN_THOUSAND),
            'exact': {'known share': known_share, 'E share': E / A, 'intensity': value}}


# ---------------------------------------------------------------- section 13

def villages_of(W, layer, surface='steps'):
    """Section 5, and the areas in whole square metres without the pairs of 0 m2."""
    out = shares_of_layer(W, layer, surface)
    if surface == 'degrees':
        return {**out, 'area m2': None, 'pairs m2': None}
    pairs = [[k['key'], nearest(v / TEN_THOUSAND)] for k, v in zip(out['keys'], out['exact']['I'])]
    if any(m == 0 for _, m in pairs):
        note('villages: a pair of 0 m2 left out')
    return {**out, 'area m2': nearest(out['exact']['A'] / TEN_THOUSAND),
            'pairs m2': [p for p in pairs if p[1] > 0]}
