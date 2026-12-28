"""Positions and shapes: a plain program for experiments/coverage/places/rule_1.md, with a
function for each section.

Whole numbers are int, quotients are Fraction, and nothing is ever a float.

- `M`, the mark for a missing value, is None.
- A position is a tuple (x, y) in units of 10^-15 degree. An outline is a list of parts, a part
  a list of rings, a ring a list of positions.
- A refusal is the exception Refused with the reason of the words.
- `limits` lowers a limit of *Size* that no real list can reach, for a test:
  {'lines': 3}, {'shapes': 20}. LIMITS has the values of the words.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import count, pairwise
from math import floor

M = None
LIMITS = {'lines': 10_000_000, 'shapes': 100_000_000, 'heights': 10**9}
MOST_CHARACTERS = 1_000
MOST_GROUPS = 1_000
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name, reached=True):
    if reached:
        seen[name] += 1


class Refused(Exception):
    """The input is refused. The text is the reason."""


def refuse_unless(ok, reason):
    if not ok:
        raise Refused(reason)


# ---------------------------------------------------------------- section 1

DEGREE = 10**15
MOST_X = 180 * DEGREE
MOST_Y = 60 * DEGREE
MILLION = 1_000_000


def nearest(v):
    return floor(v + Fraction(1, 2))


def clean(text):
    small = ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else ' ' if c in '-_\t\n\r' else c for c in text)
    return ' '.join(word for word in small.split(' ') if word)


def is_blank(text):
    return text is M or clean(text) == ''


# ---------------------------------------------------------------- section 2

def edges_of_ring(ring):
    return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]


def edges_of_part(part):
    return [edge for ring in part for edge in edges_of_ring(ring)]


def edges_of(outline):
    return [edge for part in outline for edge in edges_of_part(part)]


def corners_of(outline):
    return [corner for part in outline for ring in part for corner in ring]


def longitude_at(edge, y):
    """Where the straight line of an edge that is not level has the latitude y."""
    (x1, y1), (x2, y2) = edge
    return x1 + Fraction((y - y1) * (x2 - x1), y2 - y1)


def crosses(edge, y):
    """Exactly one of the two ends is strictly north of y."""
    return (edge[0][1] > y) != (edge[1][1] > y)


def is_in_ring(point, ring):
    x, y = point
    return sum(crosses(e, y) and longitude_at(e, y) > x for e in edges_of_ring(ring)) % 2 == 1


def is_in_part(point, part):
    return sum(is_in_ring(point, ring) for ring in part) % 2 == 1


def is_in(point, outline):
    return any(is_in_part(point, part) for part in outline)


def side(a, b, p):
    """Above 0 when p is to the left of the way from a to b, 0 on its line."""
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def is_on_edge(p, edge):
    a, b = edge
    return (side(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def edges_meet(e, f):
    if any(is_on_edge(p, f) for p in e) or any(is_on_edge(p, e) for p in f):
        return True
    return side(*e, f[0]) * side(*e, f[1]) < 0 and side(*f, e[0]) * side(*f, e[1]) < 0


def point_touches(point, outline):
    return is_in(point, outline) or any(is_on_edge(point, e) for e in edges_of(outline))


def outlines_touch(a, b):
    return (any(edges_meet(e, f) for e in edges_of(a) for f in edges_of(b))
            or any(is_in(p, b) for p in corners_of(a)) or any(is_in(p, a) for p in corners_of(b)))


def shared_area(*outlines):
    """The area of the points that are in each of the outlines, in square units.

    The land is cut into level strips at the latitude of every corner and of every crossing of two
    edges. Inside a strip no edge begins, ends or meets another. So the shared land there is
    made of pieces with straight sides, and its area is the height of the strip times the shared
    width in the middle of it.
    """
    edges = [(edge, (i, j)) for i, outline in enumerate(outlines) for j, part in enumerate(outline)
             for edge in edges_of_part(part) if edge[0][1] != edge[1][1]]
    levels = {corner[1] for edge, _ in edges for corner in edge}
    for i, (e, _) in enumerate(edges):
        for f, _ in edges[:i]:
            low = max(min(e[0][1], e[1][1]), min(f[0][1], f[1][1]))
            high = min(max(e[0][1], e[1][1]), max(f[0][1], f[1][1]))
            if low < high:
                gap_low, gap_high = (longitude_at(e, y) - longitude_at(f, y) for y in (low, high))
                if gap_low * gap_high < 0:
                    levels.add(low + (high - low) * gap_low / (gap_low - gap_high))
    total = 0
    for low, high in pairwise(sorted(levels)):
        middle = Fraction(low + high) / 2
        places = sorted((longitude_at(edge, middle), where) for edge, where in edges if crosses(edge, middle))
        inside = [set() for _ in outlines]        # the parts of each outline that we are in
        width = 0
        for (x, (i, j)), (x_next, _) in pairwise(places):
            inside[i] ^= {j}
            if all(inside):
                width += x_next - x
        total += (high - low) * width
    return total


def regions_of(lines):
    """number -> outline, in the order of the first lines. All lines with one number are one."""
    regions = {}
    for number, outline in lines:
        note('one number in two lines', number in regions)
        regions[number] = regions.get(number, []) + list(outline)
    return regions


# ---------------------------------------------------------------- section 10

def limit(limits, name):
    return (limits or {}).get(name, LIMITS[name])


def check_lines(limits, *lists):
    refuse_unless(all(len(lines) <= limit(limits, 'lines') for lines in lists), 'Size')


def check_shapes(limits, outlines):
    """The parts, the rings and the corners of all outlines are added up."""
    size = sum(len(outline) + sum(len(part) + sum(map(len, part)) for part in outline) for outline in outlines)
    refuse_unless(size <= limit(limits, 'shapes'), 'Size')


def check_texts(texts):
    refuse_unless(all(t is M or len(t) <= MOST_CHARACTERS for t in texts), 'Size')


def check_positions(positions):
    refuse_unless(all(p is M or (abs(p[0]) <= MOST_X and abs(p[1]) <= MOST_Y) for p in positions), 'Range')


def check_corners(outlines):
    check_positions(p for outline in outlines for p in corners_of(outline))


def check_range(numbers, low, high):
    refuse_unless(all(low <= n <= high for n in numbers), 'Range')


# ---------------------------------------------------------------- section 3

def watersheds_of_tehsil(tehsils, asked, watersheds, meet, least, limits=None):
    """tehsils: (state, district, tehsil, outline). asked: three texts. watersheds: (number, outline)."""
    refuse_unless(meet in ('share', 'touch') and 0 <= least <= MILLION, 'Argument')
    refuse_unless(not any(is_blank(t) for t in asked), 'Argument')
    outlines = [line[3] for line in tehsils] + [line[1] for line in watersheds]
    check_lines(limits, tehsils, watersheds)
    check_shapes(limits, outlines)
    check_texts([*asked, *(t for line in tehsils for t in line[:3])])
    check_corners(outlines)
    check_range((number for number, _ in watersheds), 1, 10**9)

    wanted = [clean(t) for t in asked]
    found = [line for line in tehsils
             if not any(is_blank(t) for t in line[:3]) and [clean(t) for t in line[:3]] == wanted]
    tehsil = [part for line in found for part in line[3]]
    note('tehsil: found in two lines', len(found) > 1)
    without_area, chosen = 0, []
    for number, outline in sorted(regions_of(watersheds).items()):
        s, a = shared_area(outline, tehsil), shared_area(outline)
        without_area += a == 0
        if meet == 'share':
            is_chosen = s > 0 and MILLION * s >= least * a
            note('tehsil: a share of exactly the least', a > 0 and s > 0 and MILLION * s == least * a)
            note('tehsil: a share just below the least', 0 < least * a - MILLION * s <= a)
        else:
            is_chosen = outlines_touch(outline, tehsil)
            note('tehsil: touches without a share', is_chosen and a > 0 and s == 0)
            note('tehsil: touches and has no area', is_chosen and a == 0)
        if is_chosen:
            share = M if a == 0 else nearest(MILLION * s / a)
            note('tehsil: a share that ends in a half', a > 0 and (MILLION * s / a) % 1 == Fraction(1, 2))
            note('tehsil: a share above 0 that is given as 0', s > 0 and share == 0)
            chosen.append((number, share))
    return {'found': len(found), 'blank': sum(any(is_blank(t) for t in line[:3]) for line in tehsils),
            'without_area': without_area, 'chosen': chosen}


# ---------------------------------------------------------------- section 4

def is_position(feature):
    return len(feature) == 2 and type(feature[0]) is int


def watershed_of_features(watersheds, features, pick, limits=None):
    """watersheds: (number, outline). features: each a position, an outline or M.
    Gives (state, number, share, others) for each feature."""
    refuse_unless(pick in ('largest', 'first'), 'Argument')
    positions = [f for f in features if f is not M and is_position(f)]
    outlines = [f for f in features if f is not M and not is_position(f)]
    check_lines(limits, watersheds, features)
    check_shapes(limits, [line[1] for line in watersheds] + outlines)
    check_corners([line[1] for line in watersheds] + outlines)
    check_positions(positions)
    check_range((number for number, _ in watersheds), 1, 10**9)

    regions = regions_of(watersheds)
    return [watershed_of_feature(regions, feature, pick) for feature in features]


def watershed_of_feature(regions, feature, pick):
    if feature is M or (not is_position(feature) and not corners_of(feature)):
        return 3, 0, M, 0
    if is_position(feature):
        # The land that a watershed has of a position is all of it or nothing.
        whole = 1
        shared = {number: int(is_in(feature, outline)) for number, outline in regions.items()}
        touched = [number for number, outline in regions.items() if point_touches(feature, outline)]
    else:
        whole = shared_area(feature)
        shared = {number: shared_area(feature, outline) for number, outline in regions.items()}
        touched = [number for number, outline in regions.items() if outlines_touch(feature, outline)]
    holders = [number for number in regions if shared[number] > 0]
    if pick == 'largest':
        order = sorted(holders, key=lambda number: (-shared[number], number))
        note('feature: two with the largest area', len(order) > 1 and shared[order[0]] == shared[order[1]])
    else:
        order = touched
        note('feature: the first one only touches it', bool(order) and shared[order[0]] == 0 and whole > 0)
        note('feature: the first one is not the largest',
             bool(order) and shared[order[0]] < max(shared.values()))
    if not order:
        note('feature: touched, and in none', bool(touched))
        return 2, 0, M, 0
    number = order[0]
    share = M if whole == 0 else nearest(Fraction(MILLION * shared[number]) / whole)
    note('feature: a share that ends in a half', whole > 0 and (Fraction(MILLION * shared[number]) / whole) % 1 == Fraction(1, 2))
    note('feature: an outline without area', whole == 0)
    return 1, number, share, sum(other != number for other in holders)


# ---------------------------------------------------------------- section 5

def works_in_area(area, works, limits=None):
    """area: a list of outlines. works: positions or M."""
    check_lines(limits, area, works)
    check_shapes(limits, area)
    check_corners(area)
    check_positions(works)

    states = [M if work is M else int(any(is_in(work, outline) for outline in area)) for work in works]
    note('works: in two outlines', any(w is not M and sum(is_in(w, o) for o in area) > 1 for w in works))
    note('works: on a side and out', any(s == 0 and any(point_touches(w, o) for o in area)
                                         for w, s in zip(works, states)))
    return {'works': states, 'in': states.count(1), 'out': states.count(0), 'missing': states.count(M)}


# ---------------------------------------------------------------- section 6

NO_NUMBER = 0


def facilities_in_villages(villages, facilities, limits=None):
    """villages: (number or M, outline). facilities: (number, position or M, name or M).
    A pair is (number of the facility, number of the village, 1 when the title is the name)."""
    outlines = [outline for _, outline in villages]
    check_lines(limits, villages, facilities)
    check_shapes(limits, outlines)
    check_texts(name for _, _, name in facilities)
    check_corners(outlines)
    check_range((number for number, _ in villages if number is not M), -10**9, 10**9)
    check_range((number for number, _, _ in facilities), 1, 10**12)
    check_positions(position for _, position, _ in facilities)

    regions = regions_of((NO_NUMBER if number is M or number < 1 else number, outline)
                         for number, outline in villages)
    unnumbered = regions.pop(NO_NUMBER, [])
    met, pairs = set(), []
    inside = in_two = repeats = without_place = 0
    for number, position, name in facilities:
        if number in met:
            repeats += 1
            continue
        met.add(number)
        if position is M:
            without_place += 1
            continue
        holders = sorted(village for village, outline in regions.items() if is_in(position, outline))
        note('facilities: in a village and in land without a number', bool(holders) and is_in(position, unnumbered))
        if not holders and is_in(position, unnumbered):
            note('facilities: only in land without a number')
            pairs.append((number, NO_NUMBER, int(not is_blank(name))))
            inside += 1
        note('facilities: in no village at all', not holders and not is_in(position, unnumbered))
        pairs += [(number, village, int(not is_blank(name))) for village in holders]
        inside += bool(holders)
        in_two += len(holders) > 1
    return {'pairs': pairs, 'inside': inside, 'in_two': in_two, 'repeats': repeats, 'without_place': without_place}


# ---------------------------------------------------------------- section 7

def pieces_of_part(part):
    """(west end, east end, level) of each piece, from the west. None when the part has no level."""
    latitudes = [y for ring in part for _, y in ring]
    if not latitudes:
        note('point: a part without a corner')
        return []
    middle = Fraction(min(latitudes) + max(latitudes), 2)
    north = [y for y in latitudes if y > middle]
    if not north:
        note('point: a level part')
        return []
    note('point: a corner at the middle latitude', middle in latitudes)
    level = Fraction(max(y for y in latitudes if y <= middle) + min(north), 2)
    places = sorted(longitude_at(edge, level) for edge in edges_of_part(part) if crosses(edge, level))
    return [(west, east, level) for west, east in zip(places[::2], places[1::2])]


def point_of_village(outline, limits=None):
    check_shapes(limits, [outline])
    check_corners([outline])

    best, widest = M, 0
    for part in outline:
        for west, east, level in pieces_of_part(part):
            note('point: two widest pieces', best is not M and east - west == widest)
            if east - west > widest:
                widest = east - west
                best = nearest((west + east) / 2), nearest(level)
                note('point: x ends in a half', (west + east) / 2 % 1 == Fraction(1, 2))
                note('point: y ends in a half', level % 1 == Fraction(1, 2))
    note('point: a level, and no width', best is M and any(pieces_of_part(p) for p in outline))
    return best


# ---------------------------------------------------------------- section 8

Q = Fraction(63_710_088, 10)
FARTHEST = 20_015_114
MORE_DIGITS = 20          # digits after the point at first, and how many more each time


@lru_cache(maxsize=None)
def arctangent_of_one_over(n, digits):
    """Bounds of arctan(1/n), n > 1. The terms of 1/n - 1/(3 n^3) + 1/(5 n^5) - ... fall, and their
    signs alternate, so the value lies between any two sums that follow each other."""
    total = Fraction(0)
    for i in count():
        before = total
        total += Fraction((-1)**i, (2 * i + 1) * n**(2 * i + 1))
        if abs(total - before) < Fraction(1, 10**digits):
            return min(total, before), max(total, before)


@lru_cache(maxsize=None)
def pi_bounds(digits):
    """pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    low_5, high_5 = arctangent_of_one_over(5, digits)
    low_239, high_239 = arctangent_of_one_over(239, digits)
    scale = 10**digits
    return (Fraction(floor((16 * low_5 - 4 * high_239) * scale), scale),
            Fraction(floor((16 * high_5 - 4 * low_239) * scale) + 1, scale))


def cosine_of_exact(angle, digits):
    """Bounds of the cosine of a fraction from 0 to 3.2, in radians.

    1 - a^2/2! + a^4/4! - ... has alternating signs. From a^2/2! on the terms fall, since
    a^2 < 3 * 4. So a sum that ends after a minus is at most the cosine, and one that ends after a
    plus is at least the cosine. Each term is kept as two whole numbers of 10^-digits, one too
    small and one too large.
    """
    one = 10**digits
    square_low = floor(angle * angle * one)
    square_high = square_low + 1
    term_low = term_high = sum_low = sum_high = one
    for k in count(2, 2):
        term_low = term_low * square_low // (one * (k - 1) * k)
        term_high = -(-term_high * square_high // (one * (k - 1) * k))
        if k % 4 == 2:
            sum_low, sum_high = sum_low - term_high, sum_high - term_low
            at_least = sum_low
        else:
            sum_low, sum_high = sum_low + term_low, sum_high + term_high
            if term_high <= 1:
                return max(Fraction(at_least, one), Fraction(-1)), min(Fraction(sum_high, one), Fraction(1))


@lru_cache(maxsize=1 << 15)
def cosine_of_units(angle, digits):
    """Bounds of the cosine of a whole number of units of 10^-15 degree, 0 to 180 degrees.
    The cosine falls between 0 and pi, so the larger bound of the angle gives the lower one."""
    if angle > 90 * DEGREE:
        low, high = cosine_of_units(180 * DEGREE - angle, digits)
        return -high, -low
    if angle in (0, 90 * DEGREE):
        return (Fraction(1), Fraction(1)) if angle == 0 else (Fraction(0), Fraction(0))
    pi_low, pi_high = pi_bounds(digits)
    return (cosine_of_exact(angle * pi_high / (180 * DEGREE), digits)[0],
            cosine_of_exact(angle * pi_low / (180 * DEGREE), digits)[1])


@lru_cache(maxsize=1 << 15)
def cosine_of_limit(d, digits):
    """Bounds of the cosine of the angle that is d + 1/2 metres long."""
    return cosine_of_exact(Fraction(2 * d + 1) / (2 * Q), digits)


def twice_h(p, q, digits):
    """Bounds of 2 h. Every factor is at least 0."""
    (x1, y1), (x2, y2) = p, q
    east = abs(x1 - x2)
    north_low, north_high = cosine_of_units(abs(y1 - y2), digits)
    east_low, east_high = cosine_of_units(min(east, 360 * DEGREE - east), digits)
    (c1_low, c1_high), (c2_low, c2_high) = (cosine_of_units(abs(y), digits) for y in (y1, y2))
    return ((1 - north_high) + c1_low * c2_low * (1 - east_high),
            (1 - north_low) + c1_high * c2_high * (1 - east_low))


@lru_cache(maxsize=1 << 15)
def distance(p, q):
    """The distance in whole metres, nearest.

    It is the smallest d with 2 h < 1 - cos((2 d + 1) / (2 Q)). h is an algebraic number, as it is
    made of cosines of a rational number of degrees, and the cosine of a fraction other than 0
    is not algebraic (Lindemann). So the two are never equal, and enough digits always decide.
    """
    for digits in count(MORE_DIGITS, MORE_DIGITS):
        low, high = twice_h(p, q, digits)
        first, last = 0, FARTHEST             # the smallest d that the bounds do not exclude
        while first < last:
            d = (first + last) // 2
            if low < 1 - cosine_of_limit(d, digits)[0]:
                last = d
            else:
                first = d + 1
        if first == FARTHEST or high < 1 - cosine_of_limit(first, digits)[1]:
            note('nearest: the largest distance', first == FARTHEST)
            return first
        note('nearest: more digits are needed')


def nearest_facilities(places, K, facilities, limits=None):
    """places: positions or M. facilities: (class, position or M).
    Gives for each place a list with (state, line, distance, tie) for each class from 1 on."""
    refuse_unless(1 <= K <= 1_000, 'Argument')
    check_lines(limits, places, facilities)
    check_positions(places)
    check_positions(position for _, position in facilities)
    check_range((c for c, _ in facilities), 1, K)

    of_class = {c: [] for c in range(1, K + 1)}
    for line, (c, position) in enumerate(facilities, 1):
        if position is not M:
            of_class[c].append((line, position))
    return [[nearest_of_class(place, of_class[c]) for c in range(1, K + 1)] for place in places]


def nearest_of_class(place, candidates):
    if place is M:
        note('nearest: no place and no facility', not candidates)
        return 3, 0, M, 0
    if not candidates:
        return 2, 0, M, 0
    distances = [(distance(place, position), line) for line, position in candidates]
    smallest, line = min(distances)
    same = [candidates[i][1] for i, (d, _) in enumerate(distances) if d == smallest]
    note('nearest: equal distances of two positions', len(set(same)) > 1)
    note('nearest: 0 m', smallest == 0)
    return 1, line, smallest, int(len(same) > 1)


# ---------------------------------------------------------------- section 9

def group_distances(K, distances, groups, take, gaps, limits=None):
    """distances: of the classes 1 to K, or M. groups: lists of classes.
    Gives (distance, class, k, n) for each group."""
    refuse_unless(take in ('far', 'near') and gaps in ('strict', 'skip') and 1 <= K <= 1_000, 'Argument')
    refuse_unless(len(groups) <= MOST_GROUPS and len(distances) == K, 'Size')
    refuse_unless(all(len(set(group)) == len(group) for group in groups), 'Size')
    check_range((c for group in groups for c in group), 1, K)
    check_range((d for d in distances if d is not M), 0, FARTHEST)

    answer = []
    for group in groups:
        known = [distances[c - 1] for c in group if distances[c - 1] is not M]
        k, n = len(known), len(group)
        if k == 0 or (gaps == 'strict' and k < n):
            note('group: no class', n == 0)
            note('group: none is known', n > 0 and k == 0)
            note('group: strict, and one is missing', k > 0)
            answer.append((M, 0, k, n))
            continue
        chosen = max(known) if take == 'far' else min(known)
        note('group: skip, and one is missing', k < n)
        note('group: two classes have it', known.count(chosen) > 1)
        answer.append((chosen, next(c for c in group if distances[c - 1] == chosen), k, n))
    return answer
