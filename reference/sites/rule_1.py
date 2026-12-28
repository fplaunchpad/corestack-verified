"""Where to recharge ground water: a plain program for experiments/coverage/sites/rule_1.md,
with a function for each section.

Whole numbers are int, positions and quotients are int or Fraction, and nothing is ever a float.
An outline is [part, ...], a part [ring, ...], a ring [(x, y), ...], in units of 10^-15 degree.
A missing number or text is None. Every function that can refuse raises Refused with the reason
of the words. An input that no reason of the words covers raises ValueError.
"""
from collections import Counter
from fractions import Fraction
from math import ceil, floor, isqrt

DEGREE = 10**15
MOST_CORNERS = 100_000_000
MOST_PIXELS = 10**9
MOST_IN_A_LIST = 1_000_000
LONGEST_TEXT = 10_000
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name, reached=True):
    if reached:
        seen[name] += 1


class Refused(Exception):
    """The input is refused. The text is the reason, `place` the place in the list if the words give one."""

    def __init__(self, reason, place=None):
        super().__init__(reason)
        self.place = place


def refuse_unless(ok, reason, place=None):
    if not ok:
        raise Refused(reason, place)


def caller_error_unless(ok, what):
    """No reason of the words covers this input."""
    if not ok:
        raise ValueError(what)


def one_of(value, *allowed):
    caller_error_unless(value in allowed, f'{value!r} is not one of {allowed}')


def whole(v, low, high):
    return type(v) is int and low <= v <= high


# ---------------------------------------------------------------- section 1

def nearest(v):
    """The largest whole number that is at most v + 1/2."""
    note('nearest: exactly a half', Fraction(v).denominator == 2)
    return floor(v + Fraction(1, 2))


def corner_ok(corner):
    x, y = corner
    return whole(x, -180 * DEGREE, 180 * DEGREE) and whole(y, -60 * DEGREE, 60 * DEGREE)


def corners_of(outline):
    return [corner for part in outline for ring in part for corner in ring]


def edges_of(ring):
    """Each corner with the next, and the last with the first."""
    return list(zip(ring, ring[1:] + ring[:1]))


def size_of_outline(outline):
    """Its parts, rings and corners, counted together."""
    return len(outline) + sum(len(part) for part in outline) + sum(len(ring) for part in outline for ring in part)


def all_edges(outline):
    return [edge for part in outline for ring in part for edge in edges_of(ring)]


def in_ring(x, y, ring):
    count = 0
    for (x1, y1), (x2, y2) in edges_of(ring):
        if (y1 > y) != (y2 > y):
            there = x1 + Fraction((y - y1) * (x2 - x1), y2 - y1)
            count += there > x
    return count % 2 == 1


def in_part(x, y, part):
    return sum(in_ring(x, y, ring) for ring in part) % 2 == 1


def in_outline(x, y, outline):
    return any(in_part(x, y, part) for part in outline)


# ---------------------------------------------------------------- section 2

ORDERS = range(1, 12)


def nearest_root(v):
    """The whole number d >= 0 with (2d - 1)^2 <= 4 v < (2d + 1)^2, for d = 0 the second half only."""
    d = (isqrt(floor(4 * v)) + 1) // 2
    note('streams: a length of exactly a half', d > 0 and (2 * d - 1)**2 == 4 * v)
    return d


def length_of(p, q, kx, ky):
    """In thousandths of a mm."""
    east = Fraction(q[0] - p[0], DEGREE) * kx
    north = Fraction(q[1] - p[1], DEGREE) * ky
    return nearest_root(1_000_000 * (east**2 + north**2))


def share_inside(p, q, outline):
    """The part of the edge from p to q that is in the outline.

    Whether a point of the edge is in can change only where the edge meets an edge of the outline.
    So the edge is cut at all such points, and the middle of each piece speaks for the piece. A cut
    too many does no harm: the lines through the edges are taken, and all corners on the line.
    """
    (px, py), (qx, qy) = p, q
    dx, dy = qx - px, qy - py
    if (dx, dy) == (0, 0):
        note('streams: an edge between two equal corners')
        return Fraction(int(in_outline(px, py, outline)))
    cuts = {Fraction(0), Fraction(1)}
    for (ax, ay), (bx, by) in all_edges(outline):
        ex, ey = bx - ax, by - ay
        slant = dx * ey - dy * ex
        if slant != 0:
            cuts.add(Fraction((ax - px) * ey - (ay - py) * ex, slant))
        elif (ax - px) * dy == (ay - py) * dx:
            note('streams: along an edge of the outline')
            for x, y in ((ax, ay), (bx, by)):
                cuts.add(Fraction(x - px, dx) if dx else Fraction(y - py, dy))
    cuts = sorted(s for s in cuts if 0 <= s <= 1)
    inside = Fraction(0)
    for s, t in zip(cuts, cuts[1:]):
        m = (s + t) / 2
        if in_outline(px + m * dx, py + m * dy, outline):
            inside += t - s
    note('streams: an edge partly in the outline', 0 < inside < 1)
    note('streams: an edge all in the outline', inside == 1)
    note('streams: an edge out of the outline', inside == 0)
    return inside


def weight_of_order(k):
    return Fraction(65 - 5 * k, 385)


def streams(outline, kx, ky, area, lines, times):
    """`lines` is [(order, [part, ...]), ...], where a part is [(x, y), ...]."""
    of_lines = len(lines) + sum(len(parts) for _, parts in lines) + sum(len(part) for _, parts in lines for part in parts)
    refuse_unless(size_of_outline(outline) + of_lines <= MOST_CORNERS, 'Long')
    refuse_unless(whole(kx, 1, 120_000_000) and whole(ky, 1, 120_000_000), 'Scale')
    refuse_unless(whole(area, 0, 10**17), 'Area')
    corners = corners_of(outline) + [corner for _, parts in lines for part in parts for corner in part]
    refuse_unless(all(corner_ok(corner) for corner in corners), 'Corner')
    refuse_unless(times in (1, 100), 'Times')
    refuse_unless(all(whole(order, -1_000_000, 1_000_000) for order, _ in lines), 'Order')
    L = {k: Fraction(0) for k in ORDERS}
    other = Fraction(0)
    for order, parts in lines:
        for part in parts:
            note('streams: a part of a line without an edge', len(part) < 2)
            for p, q in zip(part, part[1:]):
                inside = share_inside(p, q, outline) * length_of(p, q, kx, ky)
                if order in L:
                    L[order] += inside
                else:
                    note('streams: another order')
                    other += inside
    answer = dict(lengths=[nearest(L[k] / 1000) for k in ORDERS], other=nearest(other / 1000))
    if area == 0:
        note('streams: area 0')
        return dict(answer, plain=None, orders=[None] * 11, weighted=None)
    # 10^7: from thousandths of a mm for each cm^2 to millionths of a km for each km^2.
    of_order = [10**7 * times * weight_of_order(k) * L[k] / area for k in ORDERS]
    return dict(answer, plain=nearest(10**7 * sum(L.values()) / area),
                orders=[nearest(v) for v in of_order], weighted=nearest(sum(of_order)))


# ---------------------------------------------------------------- section 3

def edge_enters(p, q, west, south, east, north):
    """Whether the edge from p to q, with its ends, has a point strictly within the square."""
    after, before = Fraction(-1), Fraction(2)     # the point at s is within for after < s < before
    for start, end, low, high in ((p[0], q[0], west, east), (p[1], q[1], south, north)):
        if start == end:
            if not low < start < high:
                return False
        else:
            s, t = sorted((Fraction(low - start, end - start), Fraction(high - start, end - start)))
            after, before = max(after, s), min(before, t)
    return after < before and after < 1 and before > 0


def size_of_map(outlines, side, edge):
    """Rows, columns, west and north, after all reasons to refuse."""
    one_of(edge, 'cut', 'whole')
    refuse_unless(len(outlines) + sum(size_of_outline(outline) for outline, _ in outlines) <= MOST_CORNERS, 'Long')
    refuse_unless(whole(side, 1, DEGREE), 'Side')
    corners = [corner for outline, _ in outlines for corner in corners_of(outline)]
    refuse_unless(all(corner_ok(corner) for corner in corners), 'Corner')
    refuse_unless(all(v is None or whole(v, -10**15, 10**15) for _, v in outlines), 'Value')
    refuse_unless(corners, 'Empty')
    west, east = min(x for x, _ in corners), max(x for x, _ in corners)
    south, north = min(y for _, y in corners), max(y for _, y in corners)
    rounded = floor if edge == 'cut' else ceil
    cols, rows = rounded(Fraction(east - west, side)), rounded(Fraction(north - south, side))
    note('pixels: a whole number of columns', (east - west) % side == 0)
    refuse_unless(rows > 0 and cols > 0, 'Small')
    refuse_unless(rows * cols <= MOST_PIXELS, 'Large')
    return rows, cols, west, north


def takes(outline, west, south, side, take):
    """Whether the outline takes the pixel with this south-west corner."""
    if in_outline(west + Fraction(side, 2), south + Fraction(side, 2), outline):
        return True
    if take == 'centre':
        return False
    entered = any(edge_enters(p, q, west, south, west + side, south + side) for p, q in all_edges(outline))
    note('pixels: touched, and the centre is out', entered)
    return entered


def map_of_numbers(outlines, side, edge, take):
    """`outlines` is [(outline, value), ...]."""
    one_of(take, 'centre', 'touched')
    rows, cols, west, north = size_of_map(outlines, side, edge)
    values = []
    for r in range(rows):
        row = []
        for c in range(cols):
            taken = [v for outline, v in outlines
                     if takes(outline, west + c * side, north - (r + 1) * side, side, take)]
            note('pixels: none takes it', not taken)
            note('pixels: two values take it', len(set(taken)) > 1)
            note('pixels: the last has no value', len(taken) > 1 and taken[-1] is None)
            row.append(taken[-1] if taken else None)
        values.append(row)
    return dict(rows=rows, cols=cols, values=values)


# ---------------------------------------------------------------- section 4

CUTS = ' ,/\\()&*-'
SMALL_WORDS = ('and', 'in', 'of', 'or', 'to', 'with')
CAPITALS = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'


def short_enough(text):
    return text is None or len(text) <= LONGEST_TEXT


def made_small(text):
    return ''.join(chr(ord(c) + 32) if c in CAPITALS else c for c in text)


def words_of(text):
    if text is None:
        return []
    text = made_small(text)
    for c in CUTS:
        text = text.replace(c, ' ')
    return [piece for piece in text.split(' ') if piece]


def hits(text, other, how, skip, once):
    """How many words of a text of the rock are found in a text of an aquifer."""
    words = words_of(text)
    if skip:
        note('rock: a word is skipped', any(w in SMALL_WORDS for w in words))
        words = [w for w in words if w not in SMALL_WORDS]
    if once:
        note('rock: a word comes twice', len(set(words)) < len(words))
        words = list(dict.fromkeys(words))
    if other is None:
        return 0
    if how == 'word':
        return sum(w in words_of(other) for w in words)
    found = sum(w in made_small(other) for w in words)
    note('rock: found inside a longer word', found > sum(w in words_of(other) for w in words))
    return found


def class_of_factor(factor):
    if factor is None:
        return None
    if factor < 1000:
        return 3
    return 2 if factor <= 1500 else 1


def class_of_rock(rock, aquifers, may, how, skip, once):
    """`rock` is (group, name, age), an aquifer (principal, major, age, factor), `may` a list of
    numbers from 1."""
    one_of(how, 'word', 'part')
    one_of(skip, 0, 1)
    one_of(once, 0, 1)
    refuse_unless(len(aquifers) <= MOST_IN_A_LIST and len(may) <= MOST_IN_A_LIST and all(map(short_enough, rock))
                  and all(short_enough(text) for *texts, _ in aquifers for text in texts), 'Long')
    refuse_unless(all(whole(number, -1_000_000, 1_000_000) for number in may), 'May')
    refuse_unless(all(factor is None or whole(factor, 0, 10_000) for *_, factor in aquifers), 'Factor')
    group, name, age = rock
    scores = {}
    for number, (principal, major, its_age, _) in enumerate(aquifers, 1):
        if number not in may:
            note('rock: an aquifer that is not allowed')
            continue
        fit = sum(hits(a, b, how, skip, once) for a, b in
                  ((group, principal), (name, major), (name, principal), (group, major)))
        same_age = hits(age, its_age, how, skip, once)
        note('rock: only the age fits', fit == 0 and same_age > 0)
        note('rock: the age adds to the score', fit > 0 and same_age > 0)
        if fit > 0:
            scores[number] = fit + same_age
    if not scores:
        note('rock: no aquifer is left')
        return dict(number=0, score=0, rock_class=None, open=False)
    best = max(scores.values())
    first = min(number for number in scores if scores[number] == best)
    classes = {number: class_of_factor(aquifers[number - 1][3]) for number in scores if scores[number] == best}
    note('rock: a tie with the same class', len(classes) > 1 and len(set(classes.values())) == 1)
    note('rock: a tie with a missing and another class', len(set(classes.values())) > 1 and None in classes.values())
    return dict(number=first, score=best, rock_class=classes[first],
                open=any(c != classes[first] for c in classes.values()))


# ---------------------------------------------------------------- section 5

def score_of_density(d, lo, hi):
    note('potential: a density on a limit', 1000 * (d - lo) in (334 * (hi - lo), 667 * (hi - lo)))
    if 1000 * (d - lo) <= 334 * (hi - lo):
        return 1
    if 1000 * (d - lo) <= 667 * (hi - lo):
        return 2
    return 3


def potential(pixels, limits):
    """A pixel is (region, density, lineament, rock). `limits` is 'own' or (lo, hi)."""
    refuse_unless(len(pixels) <= MOST_PIXELS, 'Long')
    for region, _, lineament, rock in pixels:
        caller_error_unless(region in (0, 1) and lineament in (0, 1, None) and rock in (1, 2, 3, None), 'a pixel')
    if limits != 'own':
        lo, hi = limits
        refuse_unless(whole(lo, -10**15, 10**15) and whole(hi, -10**15, 10**15), 'Bounds')
        refuse_unless(lo <= hi, 'Limits')
    refuse_unless(all(density is None or whole(density, -10**15, 10**15) for _, density, _, _ in pixels), 'Density')
    if limits == 'own':
        known = [density for region, density, _, _ in pixels if region and density is not None]
        lo, hi = (min(known), max(known)) if known else (None, None)
        note('potential: own limits without a density', not known)
    note('potential: lo = hi', lo is not None and lo == hi)
    answer = []
    for region, density, lineament, rock in pixels:
        if not region:
            note('potential: outside the region')
            answer.append(None)
        elif density is None or lineament is None or rock is None:
            note('potential: missing under a lineament', lineament == 1)
            answer.append(None)
        elif lineament == 1:
            answer.append(1)
        else:
            product = score_of_density(density, lo, hi) * rock
            note(f'potential: product {product}')
            answer.append(1 if product in (1, 2) else 2 if product in (3, 4) else 3)
    return answer


# ---------------------------------------------------------------- section 6

def rise(before, own, after, distance):
    """From heights in cm and a distance in mm: the rise for each length, or missing."""
    if own is None or (before is None and after is None):
        return None
    if before is None:
        return Fraction(10 * (after - own), distance)
    if after is None:
        return Fraction(10 * (own - before), distance)
    return Fraction(10 * (after - before), 2 * distance)


def slope_squares(H, W, heights, east, south):
    """T for each pixel of a map of heights, a list of rows from the north."""
    refuse_unless(whole(H, 1, 40_000) and whole(W, 1, 40_000), 'Size')
    refuse_unless(len(east) == H and len(south) == H, 'Lists')
    refuse_unless(all(whole(v, 1000, 1_000_000) for v in [*east, *south]), 'Ground')
    refuse_unless(len(heights) == H and all(len(row) == W for row in heights), 'Map')
    refuse_unless(all(v is None or whole(v, -100_000, 1_000_000) for row in heights for v in row), 'Height')

    def at(r, c):
        return heights[r][c] if 0 <= r < H and 0 <= c < W else None
    answer = []
    for r, row in enumerate(heights):
        answer.append([])
        for c, own in enumerate(row):
            gx = rise(at(r, c - 1), own, at(r, c + 1), east[r])
            gy = rise(at(r - 1, c), own, at(r + 1, c), south[r])
            note('squares: missing', gx is None or gy is None)
            answer[-1].append(None if gx is None or gy is None else gx**2 + gy**2)
    return answer


def square_ok(T):
    return type(T) in (int, Fraction) and 0 <= T <= 242_000_000 and Fraction(T).denominator <= 16 * 10**24


def clart(pixels, gap, top):
    """A pixel is (region, potential, T). `top` is 'own' or hundredths of a percent."""
    one_of(gap, 'leave', 'fill')
    refuse_unless(len(pixels) <= MOST_PIXELS, 'Long')
    refuse_unless(top == 'own' or whole(top, 0, 1_000_000), 'Top')
    for region, its_potential, _ in pixels:
        caller_error_unless(region in (0, 1) and its_potential in (1, 2, 3, None), 'a pixel')
    refuse_unless(all(T is None or square_ok(T) for _, _, T in pixels), 'Slope')
    if top == 'own':
        Tm = max((T for region, _, T in pixels if region and T is not None), default=0)
    else:
        Tm = Fraction(top, 10_000)**2
    note('clart: Tm = 0', Tm == 0)
    answer = []
    for region, its_potential, T in pixels:
        if not region or its_potential is None or T is None:
            note('clart: missing')
            answer.append(None)
            continue
        if Tm > 0:
            note('clart: at 20%', 25 * T == Tm)
            note('clart: at 25%', 16 * T == Tm)
            note('clart: at 30%', 100 * T == 9 * Tm)
        if 100 * T > 9 * Tm:
            answer.append(5)
        elif Tm > 0 and 16 * T >= Tm:
            answer.append(4)
        elif 25 * T <= Tm:
            answer.append(its_potential)
        elif its_potential == 2 or gap == 'fill':
            note('clart: between 20% and 25%, filled')
            answer.append(its_potential)
        else:
            answer.append(0)
    return answer


# ---------------------------------------------------------------- section 7

YIELDS = {
    '': (), '-': (), 'Not Explored': (),
    'Upto 1%': (100,), 'Upto 1.2%': (120,), 'Upto 1.5%': (150,), 'Up to 1.5%': (150,), 'Upto 2%': (200,),
    'Upto 2.5%': (250,), 'Upto 3%': (300,), 'Upto 3 %': (300,), 'Upto 3.5%': (350,), 'Upto -3.5%': (350,),
    'Upto 4%': (400,), 'Upto 5%': (500,), 'Upto 5-2%': (500,), 'Upto 6%': (600,), 'Upto 8%': (800,),
    '0.08': (800,), 'Upto 9%': (900,), 'Upto 15%': (1500,),
    '1-1.5%': (100, 150), '1-2%': (100, 200), '1-2.5': (100, 250), '1.5-2%': (150, 200), '2-3%': (200, 300),
    '6 - 8%': (600, 800), '6 - 10%': (600, 1000), '6 - 12%': (600, 1200), '6 - 15%': (600, 1500),
    '6 - 16%': (600, 1600), '8 - 10%': (800, 1000), '8 - 12%': (800, 1200), '8 - 15%': (800, 1500),
    '8 - 16%': (800, 1600), '8 - 18%': (800, 1800), '8 - 20%': (800, 2000)}


def yields(texts, take):
    one_of(take, 'top', 'middle')
    refuse_unless(len(texts) <= MOST_IN_A_LIST and all(map(short_enough, texts)), 'Long')
    answer = []
    for place, text in enumerate(texts, 1):
        text = '' if text is None else text.strip(' ')
        refuse_unless(text in YIELDS, 'Text', place)
        numbers = YIELDS[text]
        note(f'yields: {len(numbers)} numbers')
        if not numbers:
            answer.append(None)
        elif take == 'top':
            answer.append(numbers[-1])
        else:
            answer.append(sum(numbers) // len(numbers))
    return answer
