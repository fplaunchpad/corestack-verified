"""Made-up questions for the five chains from shapes, each with an answer from a second way that takes nothing from shape_chains.py.

made_up.py [SEED [COUNT [KIND]]] [--write]. Without KIND, COUNT questions of each of the five kinds. It ends with an error when
the two ways differ or a case of the lists comes too seldom. With --write it prints one line of JSON for each question and its answer.
KIND `large` asks for the largest sizes. The answers of this file need no other file.
"""
import datetime
import json
import math
import random
import re
import sys
from collections import Counter
from decimal import ROUND_HALF_UP, Decimal, localcontext
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from itertools import product

D = 10**15
A17 = 10**17
STRIP = D // 100
SHIFT = 10**45


# ================================================ the second way: the ellipsoid

def exactly(function):
    """With 60 digits, whatever the setting outside."""
    @lru_cache(None)
    def inner(*arguments):
        with localcontext() as context:
            context.prec = 60
            return function(*arguments)
    return inner


@exactly
def constants():
    """pi by the formula of Machin, and e² from the fraction of the flattening."""
    def arc(n):
        return sum((-1)**i * Decimal(1) / ((2 * i + 1) * Decimal(n)**(2 * i + 1)) for i in range(60))
    f = Fraction(1_000_000_000, 298_257_223_563)
    e2 = f * (2 - f)
    return 4 * (4 * arc(5) - arc(239)), Decimal(e2.numerator) / Decimal(e2.denominator)


@exactly
def factorial(n):
    return n * factorial(n - 1) if n else Decimal(1)


def cosine(angle):
    """From a small part of the angle, doubled ten times."""
    part = angle / 1_024
    c = 1 + sum((-1)**i * part**(2 * i) / factorial(2 * i) for i in range(1, 14))
    for _ in range(10):
        c = 2 * c * c - 1
    return c


@exactly
def cell(j):
    """The area of a cell of strip j, by the series of the integral of cos / (1 - e² sin²)² over the latitude."""
    pi, e2 = constants()
    south, north = (cosine(pi / 2 - pi * n / 18_000) for n in (j, j + 1))
    size = sum((n + 1) * e2**n * (north**(2 * n + 1) - south**(2 * n + 1)) / (2 * n + 1) for n in range(24))
    return to_whole(10_000 * Decimal(6_378_137)**2 * (1 - e2) * size * pi / 180_000)


def to_whole(v):
    return int(v.to_integral_value(ROUND_HALF_UP))


@exactly
def exact_scales(latitude, power=15):
    """kx and ky before they are rounded, at a latitude in 10^-power degree."""
    pi, e2 = constants()
    c = cosine(pi * latitude / (180 * Decimal(10)**power))
    root = (1 - e2 + e2 * c * c).sqrt()
    degree = pi * 6_378_137_000 / 180
    return degree * c / root, degree * (1 - e2) / root**3


def scales(latitude):
    return [to_whole(v) for v in exact_scales(latitude, 9)]


# ================================================ the second way: shapes

def half_up(v):
    return (2 * v.numerator + v.denominator) // (2 * v.denominator)


def sides(ring):
    return [(ring[i - 1], ring[i]) for i in range(len(ring))]


def sides_of(outline):
    return [side for part in outline for ring in part for side in sides(ring)]


def quarter(x, y):
    return (0 if x > 0 else 1) if y > 0 else (2 if x <= 0 else 3)


def within(x, y, outline):
    """The point is moved a little to the east and much less to the north, so that it is on no edge. Then the turns of each ring are counted
    by the quarters of the plane that its corners are in."""
    px, py = int(x * SHIFT) + 10**25, int(y * SHIFT) + 10**5

    def turns(ring):
        around = 0
        for (ax, ay), (bx, by) in sides(ring):
            ax, ay, bx, by = ax * SHIFT - px, ay * SHIFT - py, bx * SHIFT - px, by * SHIFT - py
            step = (quarter(bx, by) - quarter(ax, ay)) % 4
            if step == 2 and ax * by - ay * bx < 0:
                step = -2
            around += -1 if step == 3 else step
        return around // 4

    return any(sum(turns(ring) for ring in part) % 2 for part in outline)


def meets_edge(x, y, outline):
    """The point is an end, or both ways to say how far along the edge it is agree."""
    for a, b in sides_of(outline):
        if [x, y] in (list(a), list(b)):
            return True
        ways = {Fraction(v - s, t - s) if s != t else ('on' if v == s else 'off') for v, s, t in ((x, a[0], b[0]), (y, a[1], b[1]))} - {'on'}
        if len(ways) == 1 and 'off' not in ways and 0 < ways.pop() < 1:
            return True
    return False


def met_at(a, b, others):
    """The places, from 0 to 1, at which other edges meet the edge from a to b."""
    found = {Fraction(0), Fraction(1)}
    ux, uy = b[0] - a[0], b[1] - a[1]

    def side(p):
        return ux * (p[1] - a[1]) - uy * (p[0] - a[0])

    for c, d in others:
        if min(c[1], d[1]) > max(a[1], b[1]) or max(c[1], d[1]) < min(a[1], b[1]) or min(c[0], d[0]) > max(a[0], b[0]) or max(c[0], d[0]) < min(a[0], b[0]):
            continue
        s, t = side(c), side(d)
        if s == t == 0:
            found |= {Fraction(p[1] - a[1], uy) for p in (c, d)}
        elif s * t <= 0:
            found.add((c[1] + Fraction(s, s - t) * (d[1] - c[1]) - a[1]) / uy)
    return sorted(v for v in found if 0 <= v <= 1)


def area_by_border(outlines, strips):
    """The area of the points that are in all outlines, from its border alone: the sum of x · dy over its east sides less its west sides."""
    edges = [side for outline in outlines for side in sides_of(outline)]
    pieces = set()
    for a, b in edges:
        if a[1] == b[1]:
            continue
        a, b = (a, b) if a[1] < b[1] else (b, a)
        ends = [(a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1])) for s in met_at(a, b, edges)]
        pieces |= set(zip(ends, ends[1:]))
    area = Fraction(0)
    for (x, y), (u, v) in pieces:
        mx, my = (x + u) / 2, (y + v) / 2
        west = east = True
        for outline in outlines:
            is_west = is_east = False
            for part in outline:
                on = beyond = 0
                for (ax, ay), (bx, by) in (side for ring in part for side in sides(ring)):
                    if min(ay, by) <= my < max(ay, by):
                        gap = ax + (my - ay) * Fraction(bx - ax, by - ay) - mx
                        on, beyond = on + (gap == 0), beyond + (gap > 0)
                is_west, is_east = is_west or (on + beyond) % 2 == 1, is_east or beyond % 2 == 1
            west, east = west and is_west, east and is_east
        if west == east:
            continue
        size = Fraction(0)
        if strips:
            low, j = y, y // STRIP
            while low < v:
                high = min(v, Fraction((j + 1) * STRIP))
                size += (high - low) * (x + (u - x) * ((low + high) / 2 - y) / (v - y)) * cell(int(j))
                low, j = high, j + 1
        else:
            size = (v - y) * mx
        area += size if west else -size
    return area


def ground(*outlines):
    return area_by_border(outlines, True) / 10**25


def fan(outline):
    """A, X, Y over the triangles from the first corner of each ring."""
    all_of = [0, 0, 0]
    for part in outline:
        for n, ring in enumerate(part):
            its = [0, 0, 0]
            for p, q in zip(ring[1:], ring[2:]):
                (ox, oy), (px, py), (qx, qy) = ring[0], p, q
                double = (px - ox) * (qy - oy) - (qx - ox) * (py - oy)
                its = [its[0] + double, its[1] + double * (ox + px + qx), its[2] + double * (oy + py + qy)]
            if its[0]:
                flip = (its[0] < 0) != (n > 0)
                all_of = [v - w if flip else v + w for v, w in zip(all_of, its)]
    return all_of


def exact_centre(outline):
    a, x, y = fan(outline)
    return (Fraction(x, 3 * a), Fraction(y, 3 * a)) if a > 0 else None


def middle(outline):
    c = exact_centre(outline)
    return c and [half_up(v / 10**6) for v in c]


def with_scales(outline):
    """Centre, kx, ky, or None when there are none."""
    c = middle(outline)
    if c is None or not (-180 * 10**9 <= c[0] <= 180 * 10**9 and -60 * 10**9 <= c[1] <= 60 * 10**9):
        return None
    for i in (0, 1):
        its = sorted(corner[i] for part in outline for ring in part for corner in ring)
        if its[-1] - its[0] > 2 * D:
            return None
    return c, *scales(c[1])


# ------------------------------------------------ the five kinds

def expected_watersheds(q):
    drawn = [None if outline is None else ground(outline) for outline in q['outlines']]
    column = q['source'] == 'column' and any(d and s is not None for d, s in zip(drawn, q['stored']))
    lines = []
    for d, s in zip(drawn, q['stored']):
        if not d:
            lines.append([1 if d is None else 2, None])
            continue
        v = d if q['source'] == 'drawn' or s is None and not column else s
        lines.append([3, None] if v is None else [0 if v > q['least'] else 4, half_up(v)])
    return {'remain': [i + 1 for i, line in enumerate(lines) if line[0] == 0], 'watersheds': lines}, {'drawn': drawn}


def joined(lines):
    return {number: [part for other, outline in lines if other == number for part in outline] for number in dict.fromkeys(number for number, _ in lines)}


def where(position, regions, order, touch):
    if position is None:
        return [3, 0]
    return next(([1, number] for number in order if within(*position, regions[number]) or touch and meets_edge(*position, regions[number])), [2, 0])


def expected_settlements(q):
    regions, touch = joined(q['watersheds']), q['pick'] == 'first'
    order = [*regions] if touch else sorted(regions)
    states = [where(p, regions, order, touch) for p in q['settlements']]
    chosen = sorted({number for _, number in states} - {0})
    wells = [where(p, regions, [n for n in order if n in chosen or q['among'] == 'all'], touch) for p in q['wells']]
    return {'settlements': states, 'chosen': [[n, middle(regions[n])] for n in chosen], 'centre': middle([part for n in chosen for part in regions[n]]), 'wells': wells}, {'regions': regions}


MONTHS = 'janfebmaraprmayjunjulaugsepoctnovdec'
FORMS = re.compile(r' *(?:(?P<y>[0-9]{4})(?P<s>[-/])(?P<m>[0-9]{1,2})(?P=s)(?P<d>[0-9]{1,2})(?=[ T]|\Z)|(?P<e>[0-9]{1,2})-(?P<n>[0-9]{1,2}|[A-Za-z]{3})-(?P<z>[0-9]{4}|[0-9]{2})(?= |\Z))')


def date_of(stamp):
    """The year, by one pattern and the calendar of Python."""
    found = FORMS.match(stamp or '')
    if not found:
        return None
    g = found.groupdict()
    year, month, day = (g['y'], g['m'], g['d']) if g['y'] else (g['z'] if len(g['z']) == 4 else '20' + g['z'], g['n'], g['e'])
    if month.isalpha():
        at = MONTHS.find(month.lower())
        if at < 0 or at % 3:
            return None
        month = at // 3 + 1
    try:
        year = datetime.date(int(year), int(month), int(day)).year
    except ValueError:
        return None
    return year if year in range(1_900, 2_201) else None


def tidy(text):
    if text is None:
        return ''
    text = re.sub('[A-Z]', lambda m: 'abcdefghijklmnopqrstuvwxyz'[ord(m.group()) - 65], text)
    return re.sub('^ | $', '', re.sub('[ \\-_\t\n\r]+', ' ', text))


KIND_TEXTS = {'swc landscape level impact': 1, 'agri impact hh, community': 2, 'plantation': 3, 'irrigation site level impact': 4, 'irrigation site level non rwh': 5, 'household livelihood': 6, 'others hh, community': 7}


def expected_works(q):
    regions, tally, states, fates = joined(q['regions']), Counter(), Counter(), []
    for position, stamp, kind in q['works']:
        year, kind = date_of(stamp), KIND_TEXTS.get(tidy(kind), 0)
        its = [] if position is None else [n for n in regions if within(*position, regions[n])]
        fate = 'undated' if year is None else 'other years' if year < q['first'] or year > q['last'] else 'left out' if not kind and q['unknown'] == 2 else 'counted' if its else 'outside'
        states[fate] += 1
        fates.append((fate, year, kind, its))
        if fate == 'counted':
            for n in its if q['shared'] else [min(its)]:
                tally[n, year, kind or 7 * (q['unknown'] == 1)] += 1
    table = []
    for n in sorted(regions):
        total = sum(v for (m, _, _), v in tally.items() if m == n)
        table.append([n, [[tally[n, year, k] for k in range(8)] for year in range(q['first'], q['last'] + 1)], total, 1 if total < q['least'] else 0])
    return {'regions': table, 'works': [states[name] for name in ('undated', 'other years', 'left out', 'outside', 'counted')], 'nowhere': sum(p is None for p, _, _ in q['works'])}, {'fates': fates}


def gap_squared(x, y, edges, kx, ky):
    """The square of the way to the nearest edge, in (mm · 10^15)²: to the ends, and to the foot when it is between them."""
    ways = []
    for a, b in edges:
        ax, ay, bx, by = (a[0] - x) * kx, (a[1] - y) * ky, (b[0] - x) * kx, (b[1] - y) * ky
        ways += [ax * ax + ay * ay, bx * bx + by * by]
        ux, uy = bx - ax, by - ay
        if ax * ux + ay * uy < 0 < bx * ux + by * uy:
            ways.append(Fraction((ax * by - ay * bx)**2) / (ux * ux + uy * uy))
    return min(ways)


def crosses_square(a, b, west, south, east, north):
    """No line lies between them: not one along the axes, nor the edge itself."""
    if max(a[0], b[0]) <= west or min(a[0], b[0]) >= east or max(a[1], b[1]) <= south or min(a[1], b[1]) >= north:
        return False
    turns = [(b[0] - a[0]) * (y - a[1]) - (b[1] - a[1]) * (x - a[0]) for x in (west, east) for y in (south, north)]
    return a == b or min(turns) < 0 < max(turns)


def expected_body(q):
    outline, edges = q['outline'], sides_of(q['outline'])
    centre, kx, ky = with_scales(outline)
    area = area_by_border([outline], False) * kx * ky / 10**32
    margin = q['grow'] if q['small'] > area else 0
    answers, seen = [], []
    for grid in (q['order'], q['catchment']):
        top, count, known = None, 0, 0
        halves = Fraction(grid['dx'], 2), Fraction(grid['dy'], 2)
        for r, row in enumerate(grid['rows']):
            for c, value in enumerate(row):
                x, y = grid['x0'] + (2 * c + 1) * halves[0], grid['y0'] - (2 * r + 1) * halves[1]
                holds, gap = within(x, y, outline), None
                if q['take'] == 'touched':
                    near = any(crosses_square(a, b, x - halves[0], y - halves[1], x + halves[0], y + halves[1]) for a, b in edges)
                else:
                    gap = gap_squared(x, y, edges, kx, ky)
                    near = margin > 0 and gap <= (margin * D)**2
                seen.append((holds, near, gap))
                if holds or near:
                    count += 1
                    if value is not None:
                        known, top = known + 1, value if top is None or value > top else top
        answers.append([top, count, known])
    return {'order': answers[0], 'catchment': answers[1], 'area': half_up(area), 'margin': margin, 'centre': centre, 'kx': kx, 'ky': ky}, {'area': area, 'pixels': seen}


def part_inside(a, b, outline):
    """The edge a little moved to the east and much less to the north: at which places of its line it enters and leaves each part."""
    ux, uy = b[0] - a[0], b[1] - a[1]
    size = ux * ux + uy * uy
    if not size:
        return Fraction(0)

    def side(p):
        exact = ux * (p[1] - a[1]) - uy * (p[0] - a[0])
        return exact, exact > 0 or exact == 0 and (uy > 0 or uy == 0 and ux < 0)

    changes = []
    for n, part in enumerate(outline):
        for c, d in (edge for ring in part for edge in sides(ring)):
            (s, left), (t, also) = side(c), side(d)
            if left != also:
                k = Fraction(s, s - t)
                x, y = c[0] + k * (d[0] - c[0]) - a[0], c[1] + k * (d[1] - c[1]) - a[1]
                changes.append(((x * ux + y * uy) / size, n))
    changes.sort()
    inside, share, last = set(), Fraction(0), None
    for s, n in changes:
        if inside:
            share += max(Fraction(0), min(s, Fraction(1)) - max(last, Fraction(0)))
        inside ^= {n}
        last = s
    return share


@exactly
def rounded_length(dx, dy, kx, ky):
    """In thousandths of a mm."""
    return to_whole(((Decimal(dx) * kx)**2 + (Decimal(dy) * ky)**2).sqrt() / 10**12)


def before(a, b):
    """-1 or 1 for two different names, sign by sign. None is last."""
    if a is None or b is None:
        return 1 if a is None else -1
    i = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), None)
    return (-1 if len(a) < len(b) else 1) if i is None else -1 if ord(a[i]) < ord(b[i]) else 1


def named(text):
    word = tidy(text)
    return None if re.fullmatch('|na|n/a|no data', word) else word


def expected_rivers(q):
    outline = q['outline']
    centre, kx, ky = with_scales(outline)
    names, sums, firsts, lengths = [named(name) for name, _ in q['lines']], Counter(), {}, []
    for n, (name, (_, parts)) in enumerate(zip(names, q['lines']), 1):
        length = sum((part_inside(a, b, outline) * rounded_length(b[0] - a[0], b[1] - a[1], kx, ky) for part in parts for a, b in zip(part, part[1:])), Fraction(0))
        lengths.append(length)
        sums[name] += length
        firsts.setdefault(name, n)
    areas = [ground(outline, shape) for _, shape in q['polygons']]
    return {'rivers': [[firsts[name], half_up(Fraction(sums[name]) / 1_000)] for name in sorted(firsts, key=cmp_to_key(before))], 'polygons': [half_up(v) for v in areas], 'centre': centre, 'kx': kx, 'ky': ky}, {'names': names, 'lengths': lengths, 'areas': areas}


# ================================================ shapes on a small net

def rect(w, s, e, n):
    return [[w, s], [e, s], [e, n], [w, n]]


FIXED = {'an L': [[[[0, 0], [8, 0], [8, 3], [3, 3], [3, 7], [0, 7]]]], 'a hole': [[rect(0, 0, 8, 8), rect(2, 2, 6, 5)]], 'a hole that shares a side': [[rect(0, 0, 8, 6), rect(0, 2, 4, 4)]], 'a hole beyond the side': [[rect(0, 0, 6, 8), rect(4, 2, 8, 4)]],
         'a hole twice': [[rect(0, 0, 8, 8), rect(2, 2, 6, 6), rect(2, 2, 6, 6)]], 'an island in a hole': [[rect(0, 0, 8, 8), rect(1, 1, 7, 7), rect(3, 3, 5, 5)]],
         'a figure of eight with uneven halves': [[[[0, 0], [0, 8], [6, 2], [6, 6]]]], 'two parts apart': [[rect(0, 0, 3, 3)], [rect(5, 4, 8, 8)]],
         'two parts that overlap': [[rect(0, 0, 5, 6)], [rect(3, 2, 8, 8)]], 'two parts with a common side': [[rect(0, 0, 4, 6)], [rect(4, 0, 8, 6)]], 'a part twice': [[rect(1, 1, 6, 5)], [rect(1, 1, 6, 5)]],
         'a ring that goes round twice': [[rect(1, 1, 6, 6) * 2]], 'a track over its start': [[[[0, 0], [8, 0], [8, 8], [2, 8], [2, 2], [6, 2], [6, 6], [0, 6]]]], 'the first corner again at the end': [[rect(1, 0, 7, 5) + [[1, 0]]]],
         'an even eight beside a rectangle': [[[[0, 0], [3, 3], [3, 0], [0, 3]]], [rect(4, 4, 8, 8)]], 'a line beside a rectangle': [[rect(0, 0, 5, 5)], [[[6, 6], [8, 8]]]]}
EMPTY = {'a hole as large as its part': [[rect(1, 1, 5, 5), rect(1, 1, 5, 5)]], 'a figure of eight with even halves': [[[[0, 0], [6, 6], [6, 0], [0, 6]]]], 'a ring of one corner': [[[[3, 3]]]], 'a ring of two corners': [[[[1, 2], [7, 2]]]], 'a ring without a corner': [[[]]],
         'a part without a ring': [[]], 'no part': []}
WITH_CENTRE = ('a rectangle', 'a triangle', 'corners by chance', 'rings that nearly cancel', *FIXED)
SHAPES = (*WITH_CENTRE, *EMPTY)


def shape(r, name, ratio=None):
    """An outline on a net of 0 to 8."""
    if name == 'a rectangle':
        w, s = r.randint(0, 5), r.randint(0, 5)
        return [[rect(w, s, w + r.randint(1, 3), s + r.randint(1, 3))]]
    if name == 'a triangle':
        return [[r.choice([[[0, 0], [6, 1], [2, 7]], [[1, 1], [7, 1], [7, 6]], [[0, 8], [4, 0], [5, 5]]])]]
    if name == 'corners by chance':
        while True:
            its = [[r.randint(0, 8), r.randint(0, 8)] for _ in range(r.choice([4, 5, 6, 7]))]
            if fan([[its]])[0]:
                return [[its]]
    if name == 'rings that nearly cancel':
        its = [rect(0, 0, 4, 4), rect(4, 0, 8 - Fraction(4, ratio or r.choice([10, 1_000, 10**4, 10**5, 10**6])), 4)]
        return [its if r.random() < .5 else [[[y, x] for x, y in ring] for ring in its]]
    if name == MANY_PARTS:
        return many_parts(r)
    return FIXED.get(name, EMPTY.get(name))


MANY_PARTS = 'many parts'
# some places are in two rings of one part or in two parts
OVER = ('a ring that goes round twice', 'a track over its start', 'two parts that overlap', 'two parts that overlap')


def around(r, x, y, wide, high, corners):
    """A ring of so many corners around a point, some nearer than others. The nearest is at half of the way."""
    ways = [(2 * math.pi * i / corners, r.choice([1, 1, r.uniform(.5, 1)])) for i in range(corners)]
    return [[x + Fraction(round(10**6 * wide * far * math.cos(a)), 10**6), y + Fraction(round(10**6 * high * far * math.sin(a)), 10**6)] for a, far in ways]


def many_parts(r, count=None, corners=None):
    """Up to six parts beside each other on the net, with holes in any of them and rings of up to 200 corners."""
    places = r.sample([(i, j) for i in range(3) for j in range(2)], count or r.choice([2, 3, 4, 5, 6, 6]))
    rich = r.randrange(len(places))
    parts = []
    for n, (i, j) in enumerate(places):
        x, y, wide, high = Fraction(4 + 8 * i, 3), 2 + 4 * j, Fraction(4, 3), 2
        if corners or n == rich or r.random() < .3:
            outer = around(r, x, y, wide, high, corners or (r.randint(13, 24) if r.random() < .62 else r.choice([r.randint(25, 200), 200])))
        else:
            outer = [[x - 1, y - high], [x + 1, y - high], [x + 1, y + high - r.choice([0, 1])], [x - 1, y + high]]
        rings = [outer]
        if corners or r.random() < (.75 if n else .4):
            rings.append(r.choice([around(r, x, y, Fraction(1, 2), Fraction(3, 4), corners or r.randint(3, 14)), [[x - Fraction(1, 3), y - 1], [x + Fraction(1, 3), y - 1], [x + Fraction(1, 3), y + 1], [x - Fraction(1, 3), y + 1]]]))
        if len(rings) == 2 and r.random() < .1:
            rings[1:] = [[[x + s * Fraction(1, 4) + a, y + b] for a, b in rect(-Fraction(1, 8), -1, Fraction(1, 8), 1)] for s in (-1, 1)]
        parts.append(rings)
    return parts


def look_outlines(tags, outlines):
    for outline in outlines:
        if outline:
            tags |= {name for name, holds in ((PARTS[0], len(outline) > 2), (PARTS[1], any(len(part) > 1 for part in outline[1:])), (PARTS[2], any(len(ring) > 12 for part in outline for ring in part)), ('six parts', len(outline) == 6), ('a ring of 25 to 200 corners', any(len(ring) > 24 for part in outline for ring in part))) if holds}


PARTS = ['an outline of more than two parts', 'a hole in the second or a later part', 'a ring of more than 12 corners']


def laid(outline, frame):
    """The outline on the ground: a net with the corner x, y, and steps to the east and the north."""
    x, y, u, v = frame
    return [[[[int(x + a * u), int(y + b * v)] for a, b in ring] for ring in part] for part in outline]


def turned(r, outline):
    """Each ring from another corner and perhaps in the other direction."""
    result = []
    for part in outline:
        rings = []
        for ring in part:
            k = r.randrange(len(ring)) if ring else 0
            ring = ring[k:] + ring[:k]
            rings.append(ring[::-1] if r.random() < .5 else ring)
        result.append(rings)
    return result


def moved(outline, a, b):
    return [[[[x + a, y + b] for x, y in ring] for ring in part] for part in outline]


def drawn_shape(r, turn, names=SHAPES, many=.12):
    """The shapes in their order, and a part of `many` of them has many parts."""
    name = MANY_PARTS if r.random() < many else names[turn % len(names)]
    return name, turned(r, shape(r, name))


# ------------------------------------------------ watersheds

def make_watersheds(r, turn):
    source = ('column', 'each', 'drawn')[turn % 3]
    how = r.choice(['plain', 'limit', 'limit', 'limit', 'stored', 'stored', 'none stored', 'lost', 'lost'])
    outlines, names = [], []
    for i in range(r.choice([1, 2, 3, 4]) if turn % 37 else 0):
        name, its = drawn_shape(r, turn // 3 + 5 * i)
        latitude = r.choice([13 * D + D // 2, 13 * D + D // 2 - 3 * 10**12, r.randint(-59 * D, 58 * D), -4 * 10**12, r.randint(8 * D, 36 * D)])
        size = r.choice([10**12, 10**12, r.randint(10**11, 5 * 10**12), r.randint(10**11, 5 * 10**12), r.choice([10**12, 10**13])])
        outlines.append(laid(its, (r.randint(68 * D, 96 * D), latitude, size, r.choice([size, size, r.randint(10**11, 3 * 10**12)]))))
        names.append(name)
        if r.random() < (.5 if how == 'lost' else .12):
            outlines[-1], names[-1] = r.choice([(None, 'no outline'), ([], 'no part')])
    if turn % 50 == 20:
        outlines.append([[rect(60 * D, 2 * D, 155 * D, 12 * D + r.randint(0, 9))]])
        names.append('more than 10^17 cm²')
    areas = [v for v in (ground(outline) for outline in outlines if outline) if v]
    least = r.choice([4 * 10**10, 0, 10**10, A17 if r.random() < .4 else 5 * 10**9])
    if how == 'limit' and areas:
        v = r.choice(areas)
        least = r.choice([half_up(v), v.numerator // v.denominator, v.numerator // v.denominator, half_up(v) + 1, max(0, half_up(v) - 1)])
        least = min(A17, least)
        source = r.choice([source, source, 'drawn'])
    stored = [None if r.random() < (1 if how == 'none stored' else .3) else min(A17, max(0, r.choice([least, least + 1, least - 1, r.randint(0, 10**12), 0, A17]))) for _ in outlines]
    if how == 'limit' and source != 'drawn' and r.random() < .6:
        stored = [None] * len(stored)
    if how == 'lost':
        stored = [r.randint(0, 10**12) if not outline else None for outline in outlines]
    return {'source': source, 'least': least, 'outlines': outlines, 'stored': stored}, set(names)


def look_watersheds(tags, q, found, seen):
    look_outlines(tags, q['outlines'])
    least, source, lines = q['least'], q['source'], found['watersheds']
    tags.add(f'`{source}`')
    counts = [bool(d) and s is not None for d, s in zip(seen['drawn'], q['stored'])]
    for d, s, (reason, area), outline in zip(seen['drawn'], q['stored'], lines, q['outlines']):
        tags.add(f'reason {reason}, `{source}`')
        if not d:
            if s is not None:
                tags.add('a stored area without an outline or without an area')
            continue
        by_drawn = source == 'drawn' or area is not None and s is None
        ys = sorted(corner[1] for part in outline for ring in part for corner in ring)
        first, last = ys[0] // STRIP, -(-ys[-1] // STRIP) - 1
        tags |= {name for name, holds in (('the drawn area is above `least`, and not when it is rounded', by_drawn and area == least and reason == 0), ('the drawn area is below `least` and is rounded to it', by_drawn and area == least and d < least), ('the stored area is `least`', s == least and not by_drawn),
                                          ('the stored area is one above `least`', s == least + 1 and not by_drawn), ('stored and drawn area say different things', s is not None and (s > least) != (d > least)), ('the drawn area is a fraction', d.denominator > 1), ('a stored area of 0', s == 0), ('a stored area of 10^17', s == A17),
                                          ('in one strip', first == last), ('in several strips', first < last), ('south of the equator', ys[-1] <= 0), ('on both sides of the equator', ys[0] < 0 < ys[-1]), ('a side on that of a strip', ys[0] % STRIP == 0 or ys[-1] % STRIP == 0)) if holds}
    if source == 'column' and any(seen['drawn']):
        tags.add('`column`: a stored area counts' if any(counts) else '`column`: only stored areas that do not count' if any(s is not None for s in q['stored']) else '`column`: no stored area')
    tags |= {name for name, holds in (('no watershed', not lines), ('`least` is 0', least == 0), ('`least` is 10^17', least == A17), ('none remains', lines and not found['remain']), ('all remain', lines and len(found['remain']) == len(lines))) if holds}


WATERSHEDS_CASES = [*PARTS, 'six parts', 'a ring of 25 to 200 corners'] + ['more than 10^17 cm²'] + [f'`{s}`' for s in ('column', 'each', 'drawn')] + [f'reason {i}, `{s}`' for s in ('column', 'each', 'drawn') for i in (0, 1, 2, 4)] + ['reason 3, `column`', *SHAPES] + \
    ['no outline', 'a stored area without an outline or without an area', 'the drawn area is above `least`, and not when it is rounded', 'the drawn area is below `least` and is rounded to it', 'the stored area is `least`', 'the stored area is one above `least`', 'stored and drawn area say different things',
     'the drawn area is a fraction', 'a stored area of 0', 'a stored area of 10^17', 'in one strip', 'in several strips', 'south of the equator', 'on both sides of the equator', 'a side on that of a strip', '`column`: a stored area counts', '`column`: only stored areas that do not count',
     '`column`: no stored area', 'no watershed', '`least` is 0', '`least` is 10^17', 'none remains', 'all remain']


# ------------------------------------------------ settlements

def net_of_regions(r, turn, frame):
    """Rectangles side by side, and odd shapes on the same net, perhaps with one number in two lines."""
    lines, names = [], []
    numbers = r.sample([1, 2, 3, 4, 5, 6, 77, 1_000, 10**9], 8)
    how = r.choice(['side by side', 'odd', 'odd', 'both'])
    if how != 'odd':
        cut = r.randint(2, 6)
        tiles = [rect(0, 0, cut, 4), rect(cut, 0, 8, 4), rect(0, 4, cut, 8), rect(cut, 4, 8, 8)]
        lines += [turned(r, [[tile]]) for tile in r.sample(tiles, r.choice([2, 3, 4]))]
    if how != 'side by side':
        for i in range(r.choice([1, 2, 3])):
            name, its = drawn_shape(r, turn + 7 * i, SHAPES if r.random() < .9 else OVER, .25)
            names.append(name)
            lines.append(moved(its, r.choice([0, 0, 4, 8]), r.choice([0, 0, 2])))
    r.shuffle(lines)
    lines = [[numbers[i], laid(its, frame)] for i, its in enumerate(lines)]
    if len(lines) > 1 and r.random() < .3:
        lines[-1][0] = lines[0][0]
    if r.random() < .1:
        lines.append([r.choice(lines)[0], r.choice(lines)[1]])
    return lines, names


def some_position(r, lines, frame):
    """On the net, between its lines, on a corner or a side, or a little beside."""
    x, y, u, v = frame
    edges = [side for _, outline in lines for side in sides_of(outline)]
    way = r.random()
    if way < .3 or not edges:
        return [x + r.randint(-1, 13) * u + u // 2, y + r.randint(-1, 9) * v + v // 2]
    if way < .45:
        return [x + r.randint(0, 9) * u, y + r.randint(0, 8) * v]
    a, b = r.choice(edges)
    if way < .55:
        return [*a]
    p = [(a[0] + b[0]) // 2, (a[1] + b[1]) // 2]
    if way > .7:
        p[r.randrange(2)] += r.choice([-1, 1, -1_000, 1_000, -10**6, 4 * 10**6, -4 * 10**6])
    return p


def some_frame(r):
    u = r.choice([10**12, 10**12, 10**13, 2 * r.randint(10**11, 10**13)])
    half = r.choice([0, 0, 0, 5 * 10**5])
    return r.choice([75 * D, r.randint(68 * D, 96 * D), -10 * D]) + half, r.choice([13 * D, r.randint(8 * D, 36 * D), -2 * 10**12]) + half, u, r.choice([u, 2 * r.randint(10**11, 10**13)])


def make_settlements(r, turn):
    frame = some_frame(r)
    lines, names = net_of_regions(r, turn // 4, frame) if turn % 41 else ([], [])
    far = turn % 25 in (4, 7)
    if far:
        name = r.choice([*EMPTY, 'rings that nearly cancel', 'rings that nearly cancel', 'rings that nearly cancel'][1:])
        lines, names = [[r.randint(1, 9), laid(turned(r, shape(r, name, 10**6)), frame)]] + r.choice([[], lines]), names + [name]

    def some(count):
        return [None if r.random() < .08 else some_position(r, lines, frame) for _ in range(count)]

    homes, wells = some(r.choice([1, 1, 2, 2, 3, 4]) if turn % 9 else 0), some(r.choice([1, 2, 3, 4]) if turn % 11 else 0)
    if turn % 40 in (5, 17, 29):
        x, y, u, v = frame
        tiles = [[4 * i, 4 * j] for i in (0, 1) for j in (0, 1)]
        r.shuffle(tiles)
        lines = [[number, laid([[rect(w, s, w + 4, s + 4)]], frame)] for number, (w, s) in zip(r.sample(range(1, 9), 4), tiles)]
        names = {'four watersheds with common sides'}
        homes = [[x + (w + 1) * u, y + (s + 2) * v] for w, s in r.sample(tiles, r.choice([2, 3, 4]))]
        wells = [[x + a * u, y + b * v] for a, b in ((4, 4), (4, 1), (4, 6), (2, 4), (7, 4))]
    if far and any(sides_of(lines[0][1])):
        homes.append(some_position(r, lines[:1], frame))
    if turn % 50 == 3:
        name = r.choice(['a hole as large as its part', 'a figure of eight with even halves', 'a ring of two corners'])
        lines, names = [[r.randint(1, 9), laid(turned(r, shape(r, name)), frame)]], [name]
        homes = [[*r.choice(sides_of(lines[0][1]))[0]]]
    if homes and r.random() < .3:
        wells.append(r.choice(homes))
    return {'pick': ('largest', 'first')[turn % 2], 'among': ('chosen', 'all')[turn // 2 % 2], 'watersheds': lines, 'settlements': homes, 'wells': wells}, set(names)


def regions_at(p, regions, side=False):
    return [n for n in regions if within(*p, regions[n]) or side and meets_edge(*p, regions[n])]


def rounds_away(p, regions, side):
    """Whether the regions are others when the position has 8 decimals."""
    return regions_at([half_up(Fraction(v, 10**7)) * 10**7 for v in p], regions, side) != regions_at(p, regions, side)


def look_settlements(tags, q, found, seen):
    look_outlines(tags, [outline for _, outline in q['watersheds']])
    pick, among, regions = q['pick'], q['among'], seen['regions']
    tags.add(f'`{pick}`, `{among}`')
    chosen = [n for n, _ in found['chosen']]
    for name, states, positions in (('settlement', found['settlements'], q['settlements']), ('well', found['wells'], q['wells'])):
        for (state, number), p in zip(states, positions):
            tags.add(f'a {name} of state {state}')
            if p is None:
                continue
            holds, touched = regions_at(p, regions), regions_at(p, regions, True)
            if len(touched) > len(holds):
                tags |= {f'a {name} on a side, `{pick}`'} | ({f'a {name} on a side of two regions'} if len(touched) > 1 else set()) | (set() if holds else {f'a {name} on a side, in none, `{pick}`'})
            if len(holds) > 1:
                tags |= {f'a {name} in two regions, `{pick}`'} | ({f'a {name} in two regions, the first has not the lower number, `{pick}`'} if holds[0] != min(holds) else set())
            if name == 'well':
                every = where(p, regions, [*regions] if pick == 'first' else sorted(regions), pick == 'first')
                if every[1] and every[1] not in chosen:
                    tags.add(f'a well whose watershed is not chosen, `{among}`')
                    if state == 1 and among == 'chosen':
                        tags.add('a well whose watershed is not chosen, and a chosen one has it too')
            if rounds_away(p, regions, pick == 'first'):
                tags.add('a position that is elsewhere when it is rounded to 8 decimals')
    for number, centre in found['chosen']:
        if centre is None:
            tags.add('a chosen watershed without a centre')
            continue
        if any((v / 10**6).denominator == 2 for v in exact_centre(regions[number])):
            tags.add('a centre is an exact half')
        if abs(centre[0]) > 180 * 10**9 or abs(centre[1]) > 60 * 10**9:
            tags.add('a centre that is no position')
        elif not within(*(v * 10**6 for v in centre), regions[number]):
            tags.add('a centre outside its watershed')
        if sum(n == number for n, _ in q['watersheds']) > 1:
            tags.add('a chosen watershed in two lines')
    order = [n for n in regions if n in chosen]
    tags |= {name for name, holds in (('none chosen', not chosen), ('two chosen watersheds', len(chosen) > 1), ('chosen watersheds, and no centre of the village', chosen and found['centre'] is None), ('the chosen are not in order in the list', order != sorted(order)), ('no watershed', not regions), ('no settlement', not q['settlements']),
                                      ('no well', not q['wells']), ('one number in two lines', len(regions) < len(q['watersheds'])), ('the number 10^9', 10**9 in regions)) if holds}


SETTLEMENTS_CASES = [*PARTS, 'six parts', 'a ring of 25 to 200 corners'] + [f'`{a}`, `{b}`' for a in ('largest', 'first') for b in ('chosen', 'all')] + [f'a {name} of state {i}' for name in ('settlement', 'well') for i in (1, 2, 3)] + \
    [f'a {name} {what}, `{pick}`' for name in ('settlement', 'well') for what in ('on a side', 'on a side, in none', 'in two regions', 'in two regions, the first has not the lower number') for pick in ('largest', 'first')] + [f'a {name} on a side of two regions' for name in ('settlement', 'well')] + \
    ['a well whose watershed is not chosen, `chosen`', 'a well whose watershed is not chosen, `all`', 'a well whose watershed is not chosen, and a chosen one has it too', 'a position that is elsewhere when it is rounded to 8 decimals', 'a chosen watershed without a centre', 'a centre is an exact half', 'a centre that is no position', 'a centre outside its watershed',
     'a chosen watershed in two lines', 'two chosen watersheds', 'chosen watersheds, and no centre of the village', 'the chosen are not in order in the list', 'none chosen', 'no watershed', 'no settlement', 'no well', 'one number in two lines', 'the number 10^9', 'four watersheds with common sides', *SHAPES]


# ------------------------------------------------ works

WRONG_STAMPS = ['soon', '', '   ', '\t', '2019-07-055', '19/07/05', '05-July-19', '2019', '05-13-2019', '29-02-2019', '29-02-1900', '2100-2-29', '2201-01-01', '1899-12-31', '05-Jul-2019T10:00', '2019-07-05\t', '\t2019-07-05', '2019-07-05t10', '2019/7-5', '2019-0-5', '2019-13-1', '2019-4-31', '0-1-2019',
                '5-7-019', '5-7-9', '05-J\u016bl-19', '05-\u017fep-19', '\u0662\u0660\u0661\u0669-1-1', '2019-07-05,', '5-7-19T1', '2019-07', '05/Jul/2019', '--', '2019-00-10', '31-11-20', '05-jux-19', '05-anf-19', '5-7-20191', '002019-1-1', '2019 -1-1', '\u00a02019-1-1', '2019-07-05\n']
KIND_NAMES = {'known': ['SWC - Landscape level impact', 'Agri Impact - HH, Community', 'Agri Impact - HH,  Community', 'Plantation', 'PLANTATION ', 'Irrigation - Site level impact', 'Irrigation Site level - Non RWH', 'Household Livelihood', 'household_livelihood', 'Others - HH, Community', '\tothers hh,\ncommunity'],
              'unknown': ['Un Identified', '', None, 'Agri Impact - HH,Community', 'Plantations', 'NA', 'Plantat\u00efon', 'Household\u00a0Livelihood', 'Irrigation Site level', '3']}


def a_stamp(r, first, last):
    """A date in one of the forms."""
    year = min(2_200, max(1_900, r.choice([first, last, first - 1, last + 1, *(r.randint(first, last) for _ in range(3)), 1_900, 2_200])))
    month = r.randint(1, 12)
    day = r.choice([1, r.randint(1, 28), {2: 28, 4: 30, 6: 30, 9: 30, 11: 30}.get(month, 31)])
    if r.random() < .2 and year % 4 == 0 and year not in (1_900, 2_100, 2_200):
        month, day = 2, 29

    def short(v):
        return r.choice([str(v), f'{v:02}'])

    form, name = r.choice('aabcc'), MONTHS[3 * month - 3:3 * month]
    behind = str(year) if not 2_000 <= year < 2_100 or r.random() < .5 else f'{year % 100:02}'
    text = r.choice('-/').join([str(year), short(month), short(day)]) if form == 'a' else '-'.join([short(day), short(month) if form == 'b' else r.choice([name, name.title(), name.upper(), name[0] + name[1:].upper()]), behind])
    return ' ' * r.choice([0, 0, 2]) + text + r.choice(['', '', ' 12:04:33', '  ', ' x-T'] + (['T10:48', 'T', 'Tx y'] if form == 'a' else []))


def make_works(r, turn):
    frame = some_frame(r)
    lines, names = net_of_regions(r, turn // 6, frame) if turn % 31 else ([], [])
    first = r.choice([2_019, 2_004, 2_000, 1_900, r.randint(1_900, 2_200), 2_198])
    last = min(2_200, first + (r.choice([0, 1, 2, 2, 5]) if turn % 27 else 99))
    works = []
    for _ in range(r.choice([1, 3, 5, 8]) if turn % 29 else 0):
        stamp = r.choice([None, *WRONG_STAMPS]) if r.random() < .25 else a_stamp(r, first, last)
        works.append([None if r.random() < .15 else some_position(r, lines, frame), stamp, r.choice(KIND_NAMES['unknown' if r.random() < .3 else 'known'])])
    return {'first': first, 'last': last, 'unknown': turn % 3, 'shared': turn // 3 % 2, 'least': r.choice([0, 1, 1, 2, 2, 3, 100, 10**6]), 'regions': lines, 'works': works}, set(names)


def look_works(tags, q, found, seen):
    look_outlines(tags, [outline for _, outline in q['regions']])
    unknown, regions = q['unknown'], joined(q['regions'])
    tags.add(f"`unknown` {unknown}, `shared` {q['shared']}")
    for (p, stamp, text), (fate, year, kind, its) in zip(q['works'], seen['fates']):
        tags |= {fate, f'kind {kind}'}
        if kind == 0:
            tags.add(f'kind 0: {fate}, `unknown` {unknown}')
        if fate == 'undated':
            tags.add('undated, and outside' if not its else 'undated, and in a region')
        else:
            clean = stamp.strip(' ')
            tags |= {name for name, holds in (('a stamp with a slash', '/' in clean[:6]), ('two digits of a year', re.match(r'[0-9]+-[0-9A-Za-z]+-[0-9]{2}(?: |$)', clean)), ('the month in letters', re.match('[0-9]+-[A-Za-z]', clean)), ('a T behind the date', re.match('[-/0-9]+T', clean)),
                                              ('29 February', re.match('(.*[-/]0?2[-/]29|29-(0?2|feb)-)', clean, re.I)), ('the year is `first`', year == q['first']), ('the year is `last`', year == q['last']), ('the year is one before `first`', year == q['first'] - 1), ('the year is one after `last`', year == q['last'] + 1)) if holds}
        if fate == 'other years':
            tags |= {name for name, holds in (('other years, with kind 0', kind == 0), ('other years, and outside', not its)) if holds}
        if fate == 'counted':
            tags.add(f"counted in {'one region' if len(its) == 1 else 'two regions or more'}, `shared` {q['shared']}")
            if its[0] != min(its):
                tags.add('counted: the first region has not the lowest number')
        if p is None:
            tags.add('a work without a position: ' + fate)
            continue
        if len(regions_at(p, regions, True)) > len(its):
            tags.add('a work on a side: ' + ('in none' if not its else 'in one' if len(its) == 1 else 'in two'))
        if rounds_away(p, regions, False):
            tags.add('a position that is elsewhere when it is rounded to 8 decimals')
        if any(sum(within(*p, outline) for n, outline in q['regions'] if n == m) > 1 for m in its):
            tags.add('a work in two lines of one number')
    for _, _, total, low in found['regions']:
        tags |= {f'low {low}'} | {name for name, holds in (('the total is `least`', total == q['least']), ('the total is one below `least`', total == q['least'] - 1), ('a region without a work', total == 0)) if holds}
    numbers = [n for n, _ in q['regions']]
    tags |= {name for name, holds in (('no region', not numbers), ('no work', not q['works']), ('one year', q['first'] == q['last']), ('100 years', q['last'] - q['first'] == 99), ('the year 1900', q['first'] == 1_900), ('the year 2200', q['last'] == 2_200), ('`least` is 0', q['least'] == 0), ('`least` is 1,000,000', q['least'] == 10**6),
                                      ('one number in two lines', len(set(numbers)) < len(numbers)), ('the regions are not in order', numbers != sorted(numbers))) if holds}


WORKS_CASES = [*PARTS, 'six parts', 'a ring of 25 to 200 corners'] + [f'`unknown` {a}, `shared` {b}' for a in (0, 1, 2) for b in (0, 1)] + ['undated', 'other years', 'left out', 'outside', 'counted'] + [f'kind {i}' for i in range(8)] + ['kind 0: left out, `unknown` 2'] + [f'kind 0: {fate}, `unknown` {u}' for fate in ('counted', 'outside', 'other years', 'undated') for u in (0, 1)] + \
    [f'counted in {a}, `shared` {b}' for a in ('one region', 'two regions or more') for b in (0, 1)] + [f'a work without a position: {fate}' for fate in ('undated', 'other years', 'left out', 'outside')] + [f'a work on a side: {a}' for a in ('in none', 'in one', 'in two')] + \
    ['undated, and outside', 'undated, and in a region', 'a stamp with a slash', 'two digits of a year', 'the month in letters', 'a T behind the date', '29 February', 'the year is `first`', 'the year is `last`', 'the year is one before `first`', 'the year is one after `last`', 'other years, with kind 0', 'other years, and outside',
     'counted: the first region has not the lowest number', 'a position that is elsewhere when it is rounded to 8 decimals', 'a work in two lines of one number', 'low 0', 'low 1', 'the total is `least`', 'the total is one below `least`', 'no region', 'no work', 'one year', '100 years', 'the year 1900', 'the year 2200',
     '`least` is 0', '`least` is 1,000,000', 'one number in two lines', 'the regions are not in order', 'a region without a work', *SHAPES]


# ------------------------------------------------ body

def flipped(r):
    """A latitude in units, with another kx or ky than at the nearest 10^-9 degree."""
    which = r.randrange(2)

    def whole_at(v):
        return to_whole(exact_scales(v)[which])

    while True:
        low = r.randint(9 * 10**9, 35 * 10**9) * 10**6
        high, start = low + 2 * 10**10 * (1 if which == 0 else 100), whole_at(low)
        if whole_at(high) == start:
            continue
        while high - low > 1:
            m = (low + high) // 2
            low, high = (m, high) if whole_at(m) == start else (low, m)
        near = (low + 5 * 10**5) // 10**6 * 10**6
        exact = low - r.randint(1, 1_000) if near > low else high + r.randint(1, 1_000)
        if 0 < abs(exact - near) < 5 * 10**5 and whole_at(exact) != whole_at(near):
            return exact


def outline_with_centre(r, turn, unit):
    """A body or a watershed that has scales, with the net it is laid on."""
    if r.random() < .07:
        frame = r.randint(70 * D, 95 * D), flipped(r) - 4 * unit, unit, unit
        return {'the scales are others at the exact centre'}, laid(turned(r, [[rect(1, 2, 7, 6)]]), frame), frame
    if r.random() < .06:
        south = r.choice([12, -1, 58]) * D
        for _ in range(100):
            kx, ky = scales(south // 10**6 + 10**9)
            if kx * ky % 25 == 0:
                break
            south -= r.randint(1, 10**4) * 10**9
        frame = r.choice([77, 80]) * D, south, D // 4, D // 4
        return {'two degrees wide and high'}, laid(turned(r, [[rect(0, 0, 8, 8)]]), frame), frame
    while True:
        name, its = drawn_shape(r, turn, WITH_CENTRE if r.random() < .93 else OVER, .22)
        frame = r.choice([78 * D, r.randint(68 * D, 96 * D)]), r.choice([13 * D + D // 2, r.randint(8 * D, 36 * D), r.randint(-59 * D, 59 * D), -3 * unit]), unit, r.choice([unit, unit, 2 * r.randint(unit // 4, unit)])
        if r.random() < .2:
            frame = frame[0] + 5 * 10**5, frame[1] + 5 * 10**5, *frame[2:]
        if with_scales(laid(its, frame)):
            return {name}, laid(its, frame), frame


def make_body(r, turn):
    take = ('centre', 'touched', 'centre', 'touched', 'centre')[turn % 5]
    names, outline, frame = outline_with_centre(r, turn // 5, r.choice([10**11, 10**11, 2 * r.randint(10**10, 2 * 10**11), 2 * 10**10]))
    x, y, u, v = frame
    corners = [corner for part in outline for ring in part for corner in ring]

    def high_pixels(rows):
        """Pixels much higher than wide. The foot of the lowest is a little below the highest corner, or at it."""
        cx, cy = max(corners, key=lambda corner: corner[1])
        dx = r.choice([u, 2 * u])
        dy = min(D, dx * r.choice([10, 20, 50]))
        row = r.randrange(len(rows))
        return {'x0': cx - dx * r.randrange(max(1, len(rows[0]))) - dx // 2, 'y0': cy - r.choice([1, 1, u // 10, u // 10, u // 3, 0]) + dy * (row + 1), 'dx': dx, 'dy': dy, 'rows': rows}

    def large_pixels(rows):
        """Pixels of more than 0.1 degree. The centre of one is near the body or in it."""
        dx, dy = r.choice([(D, D), (D, D // 5), *[(r.randint(D // 10 + 1, D), r.randint(D // 10 + 1, D))] * 4])
        cx, cy = (r.choice(corners)[i] + r.choice([0, u, -u, 10**11 * r.randint(-90, 90), 10**11 * r.randint(-90, 90)]) for i in (0, 1))
        return {'x0': cx - dx * r.randrange(max(1, len(rows[0]))) - dx // 2, 'y0': cy + dy * r.randrange(len(rows)) + dy // 2, 'dx': dx, 'dy': dy, 'rows': rows}

    def grid(kind):
        dx, dy = (r.choice([1, 2, 2, 3, 4, 4]) * w for w in (u, v))
        if r.random() < .15:
            dx, dy = dx - r.randint(0, 1_000), dy // 3
        rows, columns = r.choice([1, 2, 3, 4]), r.choice([1, 2, 3, 4])
        values = r.choice([[1, 2, 3, 4, 5, 6], [None, 1, 2, 7], [None, None, 0, -5], [None], [-D, D, 0], [-999, -999, 1, 2], [-999, -999, None, 3], [-999, 10**12 + 1, 4 * 10**12, 7], [-999, 5, 10**12, 10**13 + 7]] + [[10**12 + 1, 2 * 10**12, 3 * 10**13, -999], [None, 5 * 10**12, 40]] * (2 if kind == 'catchment' else 0))
        its = [[r.choice(values) for _ in range(columns)] for _ in range(rows)]
        if r.random() < .06:
            its = r.choice([[], [[], []]])
        elif r.random() < .12:
            its = [[None] * 5 for _ in range(4)]
            its[r.randrange(4)][r.randrange(5)] = r.choice([3, -999, 2 * 10**12])
        way = r.random()
        if its and its[0] and u < D // 4 and way < .55:
            made_grid = high_pixels(its) if take == 'touched' and way < .33 else large_pixels(its) if way > .33 or take == 'centre' and way < .1 else None
            if made_grid and made_grid['y0'] <= 60 * D:
                return made_grid
        x0, y0 = x + r.randint(-3, 6) * u + r.choice([0, 0, u // 2]), y + r.randint(2, 10) * v + r.choice([0, 0, v // 2])
        if r.random() < .2 and u < D // 4:
            x0, y0, dx, dy = x, y + 8 * v, 2 * u, 2 * v
            its = [[r.choice(values) for _ in range(4)] for _ in range(4)]
        return {'x0': x0, 'y0': min(60 * D, y0), 'dx': min(D, dx), 'dy': min(D, dy), 'rows': its}

    order, catchment = grid('order'), grid('catchment')
    grow = r.choice([15_000, 0, 1, 10**6, r.randint(1, 60_000), r.randint(600_001, 10**6), r.randint(600_001, 10**6)])
    if take == 'centre' and u < D // 8 and r.random() < (.9 if names & {*OVER} else .1):
        # a pixel for each square of the net, with its centre in the middle or on the net
        grow = r.choice([0, 1])
        order = {'x0': x - r.choice([0, u // 2]), 'y0': min(60 * D, y + 8 * v + r.choice([0, v // 2])), 'dx': u, 'dy': v, 'rows': [[r.randint(1, 1_000) for _ in range(8)] for _ in range(8)]}
    elif grow > 600_000 and take == 'centre' and r.random() < .7:
        far = r.choice([g for g in (order, catchment) if g['rows'] and g['rows'][0]] or [order])
        cx, cy = max(corners)
        far['x0'] = cx + r.randint(600_001, grow) * 9 * 10**6 - far['dx'] // 2 - far['dx'] * r.randrange(len((far['rows'] or [[]])[0]) or 1)
        far['y0'] = min(60 * D, cy + far['dy'] // 2 + far['dy'] * r.randrange(len(far['rows']) or 1))
    if r.random() < .25:
        catchment = {**order, 'rows': [[r.choice([None, 1, 5, 9, -999, 3 * 10**12]) for _ in row] for row in order['rows']]}
    _, kx, ky = with_scales(outline)
    area = area_by_border([outline], False) * kx * ky / 10**32
    below = area.numerator // area.denominator
    small = min(A17, r.choice([9_000_000, 0, A17, A17, below, below + 1, half_up(area), half_up(area), half_up(area) + 1]))
    if area.denominator == 1 and r.random() < .7:
        small = int(area)
    if grow > 600_000 and r.random() < .7:
        small = A17
    elif r.random() < .5 and take == 'centre':
        choices = []
        for g in (order, catchment):
            for i, row in enumerate(g['rows']):
                for c in range(len(row)):
                    p = g['x0'] + Fraction((2 * c + 1) * g['dx'], 2), g['y0'] - Fraction((2 * i + 1) * g['dy'], 2)
                    if not within(*p, outline):
                        choices.append(gap_squared(*p, sides_of(outline), kx, ky))
        if choices:
            with localcontext() as context:
                context.prec = 60
                gap = r.choice(choices)
                way = int((Decimal(gap.numerator) / Decimal(gap.denominator)).sqrt() / D)
            grow, small = min(10**6, max(0, way + r.choice([0, 1, 1, 0, -1]))), r.choice([small, A17, A17])
    return {'grow': grow, 'small': small, 'take': take, 'outline': outline, 'order': order, 'catchment': catchment}, names


GRID = ('x0', 'y0', 'dx', 'dy')


def look_body(tags, q, found, seen):
    look_outlines(tags, [q['outline']])
    take, area, small, margin = q['take'], seen['area'], q['small'], found['margin']
    centre = [v * 10**6 for v in found['centre']]
    top = max(corner[1] for part in q['outline'] for ring in part for corner in ring)
    if margin > 600_000:
        tags.add(BODY_WIDE[1])
        if take == 'centre' and any(near and not holds and gap > (600_000 * D)**2 for holds, near, gap in seen['pixels']):
            tags.add('a centre is more than 600 m away and near enough')
    at = 0
    for name in ('order', 'catchment'):
        grid = q[name]
        values = [v for row in grid['rows'] for v in row]
        its, at = seen['pixels'][at:at + len(values)], at + len(values)
        tags |= {text for text, holds in ((BODY_WIDE[0], values and max(grid['dx'], grid['dy']) > D // 10), ('a pixel wider or higher than 0.1 degree is taken', max(grid['dx'], grid['dy']) > D // 10 and any(holds or near for holds, near, _ in its)), (BODY_WIDE[2], -999 in values), (BODY_WIDE[3], name == 'catchment' and any(v is not None and 10**12 < v < D for v in values)),
                                          ('the largest value is -999', found[name][0] == -999), ('the largest catchment is above 10^12', name == 'catchment' and 10**12 < (found[name][0] or 0) < D), ('one known value of 20', len(values) == 20 and values.count(None) == 19)) if holds}
        if take == 'touched' and grid['dy'] >= 8 * grid['dx']:
            for i, (holds, near, _) in enumerate(its):
                south = grid['y0'] - (i // len(grid['rows'][0]) + 1) * grid['dy']
                if near and not holds and south < top <= south + grid['dy'] // 10:
                    tags.add(BODY_WIDE[4])
    tags |= {f'`{take}`', f"`{take}`, {'below' if area < small else 'not below'} `small`"}
    tags |= {name for name, holds in (('the exact area is below `small`, and not when it is rounded', area < small <= half_up(area)), ('no area, and a centre', area == 0), ('the area is `small`, and `grow` is not 0', area == small and q['grow'] > 0), ('a margin', margin > 0),
                                      ('`grow` is 0', q['grow'] == 0), ('`grow` is 1,000,000', q['grow'] == 10**6), ('`small` is 0', small == 0), ('`small` is 10^17', small == A17), ('south of the equator', centre[1] < 0), ('a centre is an exact half', any((v / 10**6).denominator == 2 for v in exact_centre(q['outline']))),
                                      ('the centre is outside the body', not within(*centre, q['outline'])), ('the two maps have different grids', any(q['order'][k] != q['catchment'][k] for k in GRID))) if holds}
    for name in ('order', 'catchment'):
        (top, count, known), rows = found[name], q[name]['rows']
        tags |= {text for text, holds in ((f'{name}: a value', top is not None), (f'{name}: no pixel', not count), (f'{name}: pixels without a value', count and not known), (f'{name}: some pixels without a value', 0 < known < count), (f'{name}: a larger value is not taken', top is not None and max(v for row in rows for v in row if v is not None) > top),
                                          ('a map without rows', not rows), ('rows without a pixel', rows and not rows[0]), ('the largest value is below 0', top is not None and top < 0), ('a value of 10^15', any(D in row for row in rows)), ('a value of -10^15', any(-D in row for row in rows)), ('a pixel of one degree', D in (q[name]['dx'], q[name]['dy'])),
                                          ('all pixels are taken', count and count == sum(map(len, rows)))) if holds}
    for holds, near, gap in seen['pixels']:
        tags.add(f"a pixel {'in the body' if holds else 'only near it' if near else 'that is not taken'}, `{take}`")
        if gap == 0:
            tags.add('a centre on a side, ' + ('in' if holds else 'not in, with a margin' if near else 'not in, without a margin'))
        elif gap is not None and margin and not holds:
            if near and gap > ((margin - 1) * D)**2:
                tags.add('a centre is near enough by less than 1 mm')
            elif not near and gap <= ((margin + 1) * D)**2:
                tags.add('a centre is too far by less than 1 mm')


BODY_WIDE = ['pixels wider or higher than 0.1 degree', 'a margin of more than 600 m', 'a value of -999', 'a catchment above 10^12', 'a pixel much higher than wide that is touched only at its foot']
BODY_CASES = [*PARTS, *BODY_WIDE, 'six parts', 'a ring of 25 to 200 corners', 'a centre is more than 600 m away and near enough', 'a pixel wider or higher than 0.1 degree is taken', 'the largest value is -999', 'the largest catchment is above 10^12', 'one known value of 20'] + ['`centre`', '`touched`', *WITH_CENTRE, 'the scales are others at the exact centre', 'two degrees wide and high', 'the exact area is below `small`, and not when it is rounded', 'no area, and a centre', 'the area is `small`, and `grow` is not 0', 'a margin', '`grow` is 0',
              '`grow` is 1,000,000', '`small` is 0', '`small` is 10^17', 'south of the equator', 'a centre is an exact half', 'the centre is outside the body'] + [f'{name}: {what}' for name in ('order', 'catchment') for what in ('a value', 'no pixel', 'pixels without a value', 'some pixels without a value', 'a larger value is not taken')] + \
    ['a map without rows', 'rows without a pixel', 'the largest value is below 0', 'a value of 10^15', 'a value of -10^15', 'a pixel of one degree', 'all pixels are taken', 'the two maps have different grids'] + [f'a pixel {what}, `{take}`' for what in ('in the body', 'only near it', 'that is not taken') for take in ('centre', 'touched')] + \
    ['a centre on a side, in', 'a centre on a side, not in, with a margin', 'a centre on a side, not in, without a margin', 'a centre is near enough by less than 1 mm', 'a centre is too far by less than 1 mm'] + [f'`{take}`, {what} `small`' for take in ('centre', 'touched') for what in ('below', 'not below')]


# ------------------------------------------------ rivers

NO_NAMES = (None, '', 'NA', 'na ', 'n/a', 'N/A', 'No-Data', 'no data', '--', ' \t')
NAMES = {'asha nadi': ['Asha Nadi', 'asha-nadi', 'ASHA_NADI ', 'asha  nadi'], 'asha': ['Asha', 'asha '], 'kala': ['Kala', 'KALA'], 'bela': ['Bela'], 'accent': ['\u00c9kala'], 'accent2': ['\u00e9kala'], 'low': ['\uff21sha'], 'high': ['\U00010400sha'], 'digit': ['12'], 'long': ['a' * 1_000]}


def make_rivers(r, turn):
    names, outline, frame = outline_with_centre(r, turn, r.choice([10**12, 10**12, 10**11, 2 * r.randint(10**10, 5 * 10**12)]))
    x, y, u, v = frame
    _, kx, ky = with_scales(outline)
    edges = [side for side in sides_of(outline) if side[0] != side[1]]
    pool = r.sample([*NAMES], r.choice([1, 2, 3])) + r.choice([[], ['low', 'high'], ['asha', 'asha nadi'], ['accent', 'accent2'], [None], [None]])

    def a_part():
        how = r.choice(['net', 'net', 'net', 'side', 'side', 'across', 'far', 'one', 'half', 'half', 'two halves', 'two halves', 'none', 'free'])
        if how == 'side':
            a, b = r.choice(edges)
            return r.choice([[[*a], [*b]], [[*b], [*a]], [[2 * a[0] - b[0], 2 * a[1] - b[1]], [*b]], [[*a], [2 * b[0] - a[0], 2 * b[1] - a[1]]]])
        if how == 'across':
            k = r.randint(0, 8)
            return r.choice([[[x - 3 * u, y + k * v], [x + 13 * u, y + k * v]], [[x + k * u, y - 2 * v], [x + k * u, y + 11 * v]]])
        if how == 'far':
            return [[x + 20 * u, y], [x + 25 * u, y + 5 * v]]
        if how == 'one':
            return [[x + 3 * u, y + 3 * v]]
        if how == 'none':
            return []
        if how == 'free':
            return [[x + r.randint(-2 * u, 10 * u), y + r.randint(-2 * v, 10 * v)] for _ in range(r.choice([2, 3, 5]))]
        if how == 'half':
            step = (1_000 * r.randint(0, 5_000) + 500) * 10**12 // kx + r.choice([0, 0, 0, 1])
            for _ in range(20):
                a = [x + r.randint(0, 7) * u + u // 3, y + r.randint(0, 7) * v + v // 3]
                if part_inside(a, [a[0] + step, a[1]], outline) == 1:
                    return [a, [a[0] + step, a[1]]]
        if how == 'two halves':
            step = (1_000 * r.randint(0, 2_500) + 499) * 10**12 // kx + 5 * 10**11 // kx
            for _ in range(20):
                a = [x + r.randint(0, 8) * u, y + r.randint(0, 7) * v + v // 3]
                its = [[a[0] - step, a[1]], [a[0] + step, a[1]]]
                if part_inside(*its, outline) == Fraction(1, 2):
                    return its
        its = [[x + r.randint(-1, 9) * u, y + r.randint(-1, 9) * v] for _ in range(r.choice([2, 2, 3, 4]))]
        if r.random() < .15:
            its.insert(1, [*its[0]])
        return its

    def in_range(part):
        return [[c, min(60 * D, max(-60 * D, d))] for c, d in part]

    lines = []
    for _ in range(r.choice([1, 2, 3, 4, 5]) if turn % 23 else 0):
        name = r.choice(pool)
        lines.append([r.choice(NO_NAMES) if name is None else r.choice(NAMES[name]), [in_range(a_part()) for _ in range(r.choice([0, 1, 1, 1, 1, 2]))]])
    if lines and r.random() < .15:
        lines.append([*lines[0]])
    polygons = []
    for i in range(r.choice([0, 1, 1, 2])):
        name, its = drawn_shape(r, turn // 2 + 11 * i)
        polygons.append([r.choice(['Kere', None, 'NA']), [[in_range(ring) for ring in part] for part in laid(moved(its, r.choice([0, 0, 2, 4, 8, -5]), r.choice([0, 0, 3, -2])), frame)]])
        names.add('polygon: ' + name)
    if r.random() < .08:
        polygons.append([None, outline])
        names.add('polygon: the outline itself')
    way = turn % 6
    away = [[x + 20 * u, y], [x + 25 * u, y + 2 * v]]
    if way in (1, 3):
        known = [r.choice(['Asha', 'kala', 'Bela']) for _ in range(r.choice([1, 2]))]
        lines = [[r.choice(NO_NAMES), [r.choice([in_range(a_part()), in_range(away)])]] for _ in range(r.randint(12, 20))] + [[name, [in_range(a_part())]] for name in known]
    if way == 3 or way == 5:
        a, b = r.choice([[a, b] for a, b in edges if part_inside(a, b, outline)] or [edges[0]])
        lines = (lines if way == 3 else []) + [['Tunga', [[[*a], [*b]] if i == 0 else in_range(away)]] for i in range(r.randint(12, 16))]
    if way == 5:
        lines += [[f'Nadi {i}', [in_range(a_part())] if r.random() < .3 else []] for i in r.sample(range(100), r.randint(11, 15))]
    if way in (1, 3, 5):
        r.shuffle(lines)
    if way in (2, 5):
        polygons = [[r.choice(['Kere', None]), laid([[rect(20 + i, 0, 21 + i, 1)]], (x, y, u, min(v, u)))] for i in range(r.randint(11, 15))]
        polygons.insert(r.randrange(len(polygons) + 1), ['Kere', outline])
    return {'outline': outline, 'lines': lines, 'polygons': polygons}, names


def look_rivers(tags, q, found, seen):
    look_outlines(tags, [q['outline']])
    counts = Counter(seen['names'])
    inside = [v > 0 for v in seen['lengths']]
    known = [n for n, count in counts.items() if count > 11]
    tags |= {name for name, holds in ((RIVERS_WIDE[0], len(q['lines']) > 11), (RIVERS_WIDE[1], counts[None] > 11 and len(q['lines']) - counts[None] in (1, 2)), (RIVERS_WIDE[2], any(sum(v for v, other in zip(inside, seen['names']) if other == n) == 1 for n in known)), (RIVERS_WIDE[3], len(counts) > 10),
                                      (RIVERS_WIDE[4], len(seen['areas']) > 11 and sum(v > 0 for v in seen['areas']) == 1)) if holds}
    outline, names, lengths, kx, ky = q['outline'], seen['names'], seen['lengths'], found['kx'], found['ky']
    for name in set(names):
        its = [length for other, length in zip(names, lengths) if other == name]
        total = sum(its)
        tags |= {text for text, holds in (('a river of two lines or more', len(its) > 1), ('a river of length 0', total == 0), ('lengths that add up to another number when each is rounded', half_up(total / 1_000) != sum(half_up(v / 1_000) for v in its)), ('a length is an exact half', (total / 1_000).denominator == 2),
                                          ('lines without a name', name is None), ('one river in two spellings', name is not None and len({text for (text, _), other in zip(q['lines'], names) if other == name}) > 1)) if holds}
    for _, parts in q['lines']:
        tags |= {text for text, holds in (('a line without a part', not parts), ('a line of two parts', len(parts) > 1), ('a part of one corner', any(len(part) == 1 for part in parts)), ('a part without a corner', [] in parts), ('a line given twice', parts and sum(parts == other for _, other in q['lines']) > 1)) if holds}
        for a, b in ((a, b) for part in parts for a, b in zip(part, part[1:])):
            share = part_inside(a, b, outline)
            tags.add('an edge between equal corners' if a == b else 'an edge outside' if share == 0 else 'an edge inside' if share == 1 else 'an edge partly inside')
            if a != b and meets_edge(*(Fraction(v + w, 2) for v, w in zip(a, b)), outline) and meets_edge(*(Fraction(v + w, 2) + Fraction(w - v, 10**9) for v, w in zip(a, b)), outline):
                tags.add('an edge along a side, ' + ('in' if share else 'not in'))
            length = rounded_length(b[0] - a[0], 0, kx, ky)
            if share == Fraction(1, 2) and a[1] == b[1] and length % 2_000 == 999:
                tags.add('half of an edge is a half mm less half a thousandth')
            if share == 1 and a[1] == b[1] and length % 1_000 == 500:
                tags.add('an edge that is a half mm only by the rounding of the whole edge' if abs(b[0] - a[0]) * kx < length * 10**12 else 'an edge of a half mm or a little more')
    tags |= {'a polygon with a common area' if v else 'a polygon without a common area' for v in seen['areas']}
    order = [first for first, _ in found['rivers']]
    texts = [names[first - 1] for first in order]
    tags |= {text for text, holds in (('no line', not q['lines']), ('no polygon', not q['polygons']), ('the rivers are not in the order of their first lines', order != sorted(order)), ('three rivers or more', len(order) > 2), ('without a name behind others', len(texts) > 1 and texts[-1] is None), ('a name is the beginning of another', 'asha' in texts and 'asha nadi' in texts),
                                      ('the order of the signs is not that of their halves', '\uff21sha' in texts and '\U00010400sha' in texts), ('two names that differ in a letter with an accent', {'\u00c9kala', '\u00e9kala'} <= set(texts)), ('a name of 1,000 characters', 'a' * 1_000 in texts), ('south of the equator', found['centre'][1] < 0), ('a centre is an exact half', any((v / 10**6).denominator == 2 for v in exact_centre(outline)))) if holds}


RIVERS_WIDE = ['twelve lines or more', 'one or two lines with a name among twelve or more without', 'one line in the outline of twelve or more of its river', 'more than ten rivers', 'one polygon with a common area of twelve or more']
RIVERS_CASES = [*PARTS, *RIVERS_WIDE, 'six parts', 'a ring of 25 to 200 corners'] + [*WITH_CENTRE, 'the scales are others at the exact centre', 'two degrees wide and high'] + [f'polygon: {name}' for name in (*SHAPES, 'the outline itself')] + \
    ['a river of two lines or more', 'a river of length 0', 'lengths that add up to another number when each is rounded', 'a length is an exact half', 'lines without a name', 'one river in two spellings', 'a line without a part', 'a line of two parts', 'a part of one corner', 'a part without a corner', 'a line given twice',
     'an edge between equal corners', 'an edge outside', 'an edge inside', 'an edge partly inside', 'an edge along a side, in', 'an edge along a side, not in', 'an edge that is a half mm only by the rounding of the whole edge', 'an edge of a half mm or a little more', 'half of an edge is a half mm less half a thousandth', 'a polygon without a common area', 'a polygon with a common area', 'no line', 'no polygon',
     'the rivers are not in the order of their first lines', 'three rivers or more', 'without a name behind others', 'a name is the beginning of another', 'the order of the signs is not that of their halves', 'two names that differ in a letter with an accent', 'a name of 1,000 characters', 'south of the equator', 'a centre is an exact half']


# ================================================ what is refused
# A fault is (kind, name, change). The kind is what is paired with the kinds of the next name of refusal.

def put(name, *values):
    def change(r, q):
        q[name] = r.choice(values)
    return change


def word(name):
    return 'word', f'`{name}` is another word', put(name, 'every', 'First', '', None)


def number(name, low, high):
    return [('number', f'`{name}` is below its range', put(name, low - 1)), ('number', f'`{name}` is above its range', put(name, high + 1))]


OUT = {'west of -180 degrees': (0, -180 * D - 1), 'east of 180 degrees': (0, 180 * D + 1), 'south of -60 degrees': (1, -60 * D - 1), 'north of 60 degrees': (1, 60 * D + 1)}


def corner_out(what, rings):
    def change(i, v):
        return lambda r, q: r.choice(r.choice([ring for ring in rings(q) if ring])).__setitem__(i, v)
    return [('corner', f'a corner of {what} {way}', change(*OUT[way])) for way in OUT]


def rings_of(outlines):
    return [ring for outline in outlines for part in outline or [] for ring in part]


def position_out(name, places):
    def change(i, v):
        def its(r, q):
            holder, k = r.choice(places(q))
            holder[k] = [75 * D, 13 * D]
            holder[k][i] = v
        return its
    return [('position', f'{name} {way}', change(*OUT[way])) for way in OUT]


def region_number(name):
    return [('number of a region', f'the number of a region is {v:,}', lambda r, q, v=v: r.choice(q[name]).__setitem__(0, v)) for v in (0, 10**9 + 1)]


def long_text(name, place):
    def change(r, q):
        r.choice(q[name])[place] = r.choice(['x' * 1_001, 'Asha' + ' ' * 997, '-' * 1_001, 'a\u0909' * 501])
    return change


def years(first, last):
    def change(r, q):
        q['first'], q['last'] = first, last
    return change


def in_grid(name, value):
    return lambda r, q: q[r.choice(['order', 'catchment'])].__setitem__(name, value)


def uneven(which):
    def change(r, q):
        rows = q[which]['rows']
        size = len(r.choice(rows))
        rows.insert(r.randrange(len(rows) + 1), [1] * (size + r.choice([1, 2] + ([-1] if size else []))))
    return change


def value_out(value):
    def change(r, q):
        row = r.choice([row for name in ('order', 'catchment') for row in q[name]['rows'] if row])
        row[r.randrange(len(row))] = value
    return change


def without_centre(name, ratio=None):
    def change(r, q):
        q['outline'] = laid(turned(r, shape(r, name, ratio)), (78 * D, 13 * D, 10**11, 10**11))
    return change


def too_large(width, height):
    def change(r, q):
        x, y = r.choice([76, 80]) * D, r.choice([11, 57, -1]) * D
        q['outline'] = turned(r, [[[[x, y], [x + width, y], [x + width, y + height], [x, y + height]]]])
        if r.random() < .7:
            q['outline'] = [[[[x, y], [x + D, y], [x + D, y + D], [x, y + D]]] + ([[[x + width, y + height]]] if r.random() < .5 else [])]
            if len(q['outline'][0]) == 1:
                q['outline'].append([[[x + width, y + height], [x + 5, y + 5]]])
    return change


CENTRES = [('no centre', name, without_centre(name)) for name in EMPTY] + [('no position', 'the centre is no position', without_centre('rings that nearly cancel', 10**6))] + \
    [('too large', 'more than two degrees wide by one unit', too_large(2 * D + 1, D)), ('too large', 'more than two degrees high by one unit', too_large(D, 2 * D + 1))]
FAULTS = {
    'watersheds': ([word('source'), *number('least', 0, A17)],
                   [('stored', 'one stored area less', lambda r, q: q['stored'].pop(r.choice(range(len(q['stored']))))), ('stored', 'one stored area more', lambda r, q: q['stored'].append(r.choice([None, 5])))],
                   corner_out('a watershed', lambda q: rings_of(q['outlines'])) + [('stored area', f'a stored area is {v:,}', lambda r, q, v=v: q['stored'].__setitem__(r.choice(range(len(q['stored']))), v)) for v in (-1, A17 + 1)], []),
    'settlements': ([word('pick'), word('among')], [], corner_out('a watershed', lambda q: rings_of(outline for _, outline in q['watersheds'])) + region_number('watersheds')
                    + position_out('a settlement', lambda q: [(q['settlements'], i) for i in range(len(q['settlements']))]) + position_out('a well', lambda q: [(q['wells'], i) for i in range(len(q['wells']))]), []),
    'works': ([('year', '`first` is 1899', years(1_899, 1_950)), ('year', '`last` is 2201', years(2_190, 2_201)), ('year', '`first` is after `last`', years(2_020, 2_019)), ('year', '101 years', years(1_950, 2_050)), ('number', '`unknown` is none of 0, 1, 2', put('unknown', 3, -1)), ('number', '`shared` is neither 0 nor 1', put('shared', 2, -1)),
               *number('least', 0, 10**6)], [('text', 'a stamp of 1,001 characters', long_text('works', 1)), ('text', 'a kind of 1,001 characters', long_text('works', 2))],
              corner_out('a region', lambda q: rings_of(outline for _, outline in q['regions'])) + region_number('regions') + position_out('a work', lambda q: [(work, 0) for work in q['works']])
              + position_out('an undated work', lambda q: [(work, 0) for work in q['works'] if date_of(work[1]) is None])[:1], []),
    'body': ([*number('grow', 0, 10**6), *number('small', 0, A17), word('take')], [('row', 'two rows of the orders with different lengths', uneven('order')), ('row', 'two rows of the catchments with different lengths', uneven('catchment'))],
             corner_out('the body', lambda q: rings_of([q['outline']])) + [('corner of a grid', f'a grid {way}', in_grid(GRID[i], v)) for way, (i, v) in OUT.items()]
             + [('pixel', f'`{name}` is {v:,}', in_grid(name, v)) for name in ('dx', 'dy') for v in (0, D + 1)] + [('value', f'a value is {v:,}', value_out(v)) for v in (-D - 1, D + 1)], CENTRES),
    'rivers': ([], [('text', 'a river name of 1,001 characters', long_text('lines', 0)), ('text', 'a polygon name of 1,001 characters', long_text('polygons', 0))],
               corner_out('the outline', lambda q: rings_of([q['outline']])) + corner_out('a line', lambda q: [part for _, parts in q['lines'] for part in parts]) + corner_out('a polygon', lambda q: rings_of(shape for _, shape in q['polygons'])), CENTRES),
}
REFUSALS = 'Argument', 'Size', 'Range', 'Centre'
MAKE = {'watersheds': make_watersheds, 'settlements': make_settlements, 'works': make_works, 'body': make_body, 'rivers': make_rivers}
EXPECTED = {'watersheds': expected_watersheds, 'settlements': expected_settlements, 'works': expected_works, 'body': expected_body, 'rivers': expected_rivers}
LOOK = {'watersheds': look_watersheds, 'settlements': look_settlements, 'works': look_works, 'body': look_body, 'rivers': look_rivers}
CASES = {'watersheds': WATERSHEDS_CASES, 'settlements': SETTLEMENTS_CASES, 'works': WORKS_CASES, 'body': BODY_CASES, 'rivers': RIVERS_CASES}


def spoil(r, kind, turn, changes):
    """A small question with the changes, that of the outline first, so that none undoes another. None when a change finds no place."""
    for _ in range(80):
        q = json.loads(json.dumps(MAKE[kind](r, turn * 5 + r.randrange(1, 9))[0]))
        if len(json.dumps(q)) > 12_000:
            continue
        try:
            for _, change in sorted(changes, key=lambda each: (each[0] != 'Centre', REFUSALS.index(each[0]))):
                change(r, q)
            return q
        except IndexError:
            continue


def plans(kind):
    """The faults alone and in pairs of neighbouring names, 20 times each. Each two faults of a pair of kinds come once at least."""
    names, rows = FAULTS[kind], []
    for refusal, faults in zip(REFUSALS, names):
        rows += [(refusal, [f'{refusal}: {name}'], [(refusal, change)]) for _, name, change in faults for _ in range(20)]
    there = [i for i in range(4) if names[i]]
    for i, j in zip(there, there[1:]):
        kinds = {}
        for a, b in product(names[i], names[j]):
            if spoil(random.Random('a trial'), kind, 1, [(REFUSALS[i], a[2]), (REFUSALS[j], b[2])]):
                kinds.setdefault((a[0], b[0]), []).append((a, b))
        for (first, second), its in kinds.items():
            pair = f'{REFUSALS[i]}, {first}, beside {REFUSALS[j]}, {second}'
            rows += [(REFUSALS[i], [pair, f'{REFUSALS[i]}: {a[1]} / {REFUSALS[j]}: {b[1]}'], [(REFUSALS[i], a[2]), (REFUSALS[j], b[2])]) for a, b in (its[n % len(its)] for n in range(max(20, len(its))))]
    return rows


PLANS = {}


def refused_cases(kind):
    """The names of the faults and of the pairs of kinds, and those of two single faults."""
    rows = PLANS.setdefault(kind, plans(kind))
    return sorted({tags[0] for _, tags, _ in rows}), sorted({tags[1] for _, tags, _ in rows if len(tags) > 1})


# ================================================ all questions

def made(seed, count, kind):
    """(question, cases, answer), all from this file alone."""
    rows = PLANS.setdefault(kind, plans(kind))
    accepted = refused = 0
    for turn in range(count):
        r = random.Random(f'{seed} {kind} {turn}')
        if (turn + 1) * len(rows) // 2_000 > turn * len(rows) // 2_000:
            name, tags, changes = rows[refused % len(rows)]
            refused += 1
            yield {'question': kind, **spoil(r, kind, turn, changes)}, set(tags), {'refused': name}
            continue
        q, names = MAKE[kind](r, accepted)
        accepted += 1
        found, seen = EXPECTED[kind](q)
        tags = set(names) - {MANY_PARTS, f'polygon: {MANY_PARTS}'}
        LOOK[kind](tags, q, found, seen)
        yield {'question': kind, **q}, tags, {'answer': found}


def large(seed):
    """(name, question, answer) for the largest sizes and the first that are refused. Most hold one list many times: as text they are too long."""
    r = random.Random(f'large {seed}')
    million, bad = 10**6, [200 * D, 0]
    box = laid([[rect(0, 0, 8, 8)]], (78 * D, 13 * D, 10**12, 10**12))
    corner = [78 * D, 13 * D]
    grid = {'x0': 78 * D, 'y0': 13 * D, 'dx': 10**11, 'dy': 10**11, 'rows': []}
    areas = {'question': 'watersheds', 'source': 'each', 'least': 5}
    yield 'watersheds: 1,000,000', {**areas, 'outlines': [None] * (million - 1) + [box], 'stored': [7] * million}, {'answer': {'remain': [million], 'watersheds': [[1, None]] * (million - 1) + [[0, 7]]}}
    yield 'watersheds: 1,000,001', {**areas, 'outlines': [None] * million + [[[[bad]]]], 'stored': [7] * (million + 1)}, {'refused': 'Size'}
    q = {'question': 'works', 'first': 2_000, 'last': 2_001, 'unknown': 0, 'shared': 1, 'least': million, 'regions': [[4, box]]}
    lost, there = [None, '2000-1-1', None], [[78 * D, 13 * D], '2001-1-1', 'Plantation']
    yield 'works: 1,000,000', {**q, 'works': [lost] * (million - 9) + [there] * 9}, {'answer': {'regions': [[4, [[0] * 8, [0, 0, 0, 9, 0, 0, 0, 0]], 9, 1]], 'works': [0, 0, 0, million - 9, 9], 'nowhere': million - 9}}
    yield 'works: 1,000,001', {**q, 'works': [lost] * million + [[bad, None, None]]}, {'refused': 'Size'}
    q = {'question': 'rivers', 'outline': box, 'polygons': []}
    names = [r.choice(['B', 'a', None]) for _ in range(million)]
    first = {name: names.index(name) + 1 for name in ('B', 'a', None)}
    c, kx, ky = with_scales(box)
    yield 'rivers: 1,000,000 lines', {**q, 'lines': [[name, []] for name in names]}, {'answer': {'rivers': [[first[name], 0] for name in ('a', 'B', None)], 'polygons': [], 'centre': c, 'kx': kx, 'ky': ky}}
    yield 'rivers: 1,000,001 lines', {**q, 'lines': [[None, []]] * million + [[None, [[bad]]]]}, {'refused': 'Size'}
    yield 'rivers: 1,000,001 polygons', {**q, 'lines': [], 'polygons': [[None, []]] * million + [[None, [[[bad]]]]]}, {'refused': 'Size'}
    row = [1] * million
    body = {'question': 'body', 'grow': 0, 'small': 0, 'take': 'centre', 'outline': box, 'order': {**grid, 'rows': [row] * 500}}
    yield 'body: 1,000,001,000 pixels', {**body, 'order': {**grid, 'rows': [row] * 500}, 'catchment': {**grid, 'dx': 0, 'rows': [[1] * 1_000] * 500_001}}, {'refused': 'Size'}
    ring = [corner] * million
    over = [[ring] * 100]
    yield 'watersheds: 100,000,101 things', {**areas, 'outlines': over, 'stored': [-1]}, {'refused': 'Size'}
    yield 'settlements: 100,000,101 things', {'question': 'settlements', 'pick': 'first', 'among': 'all', 'watersheds': [[0, over]], 'settlements': [], 'wells': []}, {'refused': 'Size'}
    yield 'rivers: 100,000,100 things in the parts of lines', {'question': 'rivers', 'outline': [], 'lines': [[None, [ring] * 100]], 'polygons': []}, {'refused': 'Size'}

    frame = 78 * D, 13 * D, 2 * 10**10, 2 * 10**10
    big = [laid(turned(r, many_parts(r, 6, 200)), (frame[0] + 5 * i * frame[2], *frame[1:])) for i in range(3)]
    spots = [some_position(r, [[1, outline] for outline in big], frame) for _ in range(300)]
    where = {**grid, 'x0': 78 * D - 10**10, 'y0': 13 * D + 9 * 2 * 10**10, 'dx': 10**10, 'dy': 10**10}
    values = [[r.choice([None, -999, 5, 3 * 10**12]) for _ in range(20)] for _ in range(20)]
    lines = [[None, [[r.choice(spots), r.choice(spots)]]] for _ in range(60)] + [['Asha', [[[78 * D, 13 * D], [79 * D, 14 * D]]]]]
    for q in ({**areas, 'outlines': big, 'stored': [None, 7, None]}, {'question': 'settlements', 'pick': 'first', 'among': 'all', 'watersheds': [[9 - i, outline] for i, outline in enumerate(big)], 'settlements': spots[:150], 'wells': spots[150:]},
              {'question': 'works', 'first': 2_000, 'last': 2_001, 'unknown': 0, 'shared': 1, 'least': 5, 'regions': [[9 - i, outline] for i, outline in enumerate(big)], 'works': [[spot, '2001-1-1', 'Plantation'] for spot in spots]},
              {'question': 'body', 'grow': 900_000, 'small': A17, 'take': 'centre', 'outline': big[0], 'order': {**where, 'rows': values}, 'catchment': {**where, 'dx': D // 5, 'dy': D // 5, 'rows': values[:3]}},
              {'question': 'rivers', 'outline': big[0], 'lines': lines, 'polygons': [['Kere', outline] for outline in big]}):
        its = {name: v for name, v in q.items() if name != 'question'}
        yield f"{q['question']}: six parts, each with a hole, and 200 corners in every ring", q, {'answer': EXPECTED[q['question']](its)[0]}


def main():
    from shape_chains import answer
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    if arguments[2:3] == ['large']:
        for name, q, wanted in large(seed):
            if answer(q) != wanted:
                sys.exit(f'DIFFERS: {name}')
            print(f'agrees   {name}')
        return
    few = 0
    for kind in arguments[2:3] or [*MAKE]:
        singles, pairs = refused_cases(kind)
        reached, refused = Counter(), 0
        for q, tags, wanted in made(seed, count, kind):
            got = answer(q)
            if got != wanted:
                sys.exit(f'DIFFERS: {json.dumps(q)[:3000]}\nshape_chains.py {got}\nmade_up.py {wanted}')
            if write:
                print(json.dumps([q, got]))
            reached.update(tags)
            refused += 'refused' in got
        if write:
            continue
        print(f'\n{kind}: {count} questions, {refused} of them refused')
        for name in CASES[kind] + singles + sorted(set(reached) - set(CASES[kind]) - set(singles) - set(pairs)):
            listed = name in CASES[kind] or name in singles
            low = listed and reached[name] * 2_000 < 20 * count
            few += low
            print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if listed else '  (not in the list)'))
        met = sum(name in reached for name in pairs)
        print(f'{met:6}  of {len(pairs)} pairs of two single faults with neighbouring names')
        few += count >= 2_000 and met < len(pairs)
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
