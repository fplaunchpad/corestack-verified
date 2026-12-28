"""Water bodies and their zones of influence: a plain program for
experiments/coverage/zones/rule_1.md, one function for each step.

Positions are fractions of a degree. Real functions (pi, sin, cos, ln, exp) are decimals
of 100 digits. Each number that is rounded from one comes with `margin`, its distance to
the nearest half, and `sure`, which is true when the margin is above 10^-40.
"""
import re
from collections import Counter, deque
from datetime import date
from decimal import Decimal, localcontext, MAX_EMAX, MIN_EMIN
from fractions import Fraction
from math import floor

DIGITS = 100
TINY = Fraction(1, 10**40)
HALF = Fraction(1, 2)
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name):
    seen[name] += 1


class Refused(Exception):
    """The input is refused; the text says why."""


def refuse_unless(ok, why):
    if not ok:
        raise Refused(why)


# ---------------------------------------------------------------- sections 1 and 2

def nearest(v):
    """The nearest whole number, a half up. floor(v + 1/2)."""
    v = Fraction(v)
    if v - floor(v) == HALF:
        note('nearest: exactly a half')
    return floor(v + HALF)


def margin(v):
    """The distance of v to the nearest number that ends in a half."""
    v = Fraction(v)
    return abs(v - floor(v) - HALF)


def dec(x):
    x = Fraction(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def with_digits(function):
    """Runs a function with 100 digits in every decimal step."""
    def run(*args):
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.Emin = DIGITS, MAX_EMAX, MIN_EMIN
            return function(*args)
    run.__doc__ = function.__doc__
    return run


@with_digits
def arctan_of_one_over(n):
    """1/n - 1/(3 n^3) + 1/(5 n^5) - ..."""
    total, power, k = Decimal(0), Decimal(1) / n, 0
    while abs(power) > Decimal(10) ** -(DIGITS + 5):
        total += (-1) ** k * power / (2 * k + 1)
        power /= n * n
        k += 1
    return total


@with_digits
def pi_():
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    return 16 * arctan_of_one_over(5) - 4 * arctan_of_one_over(239)


PI = pi_()


@with_digits
def sin_cos(x):
    """The two power series. x is a decimal of small size, in radians."""
    sin = cos = Decimal(0)
    term, k = Decimal(1), 0
    while k < 10 or abs(term) > Decimal(10) ** -(DIGITS + 5):
        sign = -1 if k % 4 in (2, 3) else 1
        if k % 2 == 0:
            cos += sign * term
        else:
            sin += sign * term
        k += 1
        term = term * x / k
    return sin, cos


@with_digits
def scales_exact(y):
    """kx and ky before rounding, at latitude y in degrees."""
    a = Decimal(6378137000)
    f = 1 / Decimal('298.257223563')
    e2 = f * (2 - f)
    sin, cos = sin_cos(dec(y) * PI / 180)
    w = 1 - e2 * sin * sin
    return PI / 180 * a * cos / w.sqrt(), PI / 180 * a * (1 - e2) / (w * w.sqrt())


def scales(y):
    """(kx, ky) in mm per degree at latitude y."""
    kx, ky = scales_exact(y)
    return nearest(kx), nearest(ky)


def inside_zone(point, centre, r):
    """Is the point in the zone? centre is the rounded one, in degrees."""
    kx, ky = scales(centre[1])
    dx = (Fraction(point[0]) - Fraction(centre[0])) * kx
    dy = (Fraction(point[1]) - Fraction(centre[1])) * ky
    d2, r2 = dx * dx + dy * dy, r * r
    if d2 == r2:
        note('inside: on the circle')
    elif d2 < r2:
        note('inside: yes')
    else:
        note('inside: no')
    return d2 <= r2


# ---------------------------------------------------------------- section 3

WATER = (2, 3, 4)


def check_maps(maps, grid, inside, areas, gap, years, join, least):
    refuse_unless(gap in ('ignore', 'strict'), 'argument gap')
    refuse_unless(years in ('all', 'but_last'), 'argument years')
    refuse_unless(join in (4, 8), 'argument join')
    refuse_unless(least >= 1, 'least below 1')
    refuse_unless(len(maps) >= 1, 'no map')
    rows = len(maps[0])
    columns = len(maps[0][0]) if rows else 0
    refuse_unless(1 <= rows <= 50_000 and 1 <= columns <= 50_000, 'rows or columns of a map')
    for m in maps + [inside]:
        refuse_unless(len(m) == rows and all(len(row) == columns for row in m),
                      'maps do not fit together')
    refuse_unless(len(areas) == rows, 'maps do not fit together')
    x0, y0, dx, dy = (Fraction(v) for v in grid)
    refuse_unless(dx > 0 and dy > 0, 'dx or dy not above 0')
    refuse_unless(-180 <= x0 and x0 + columns * dx <= 180
                  and y0 <= 60 and y0 - rows * dy >= -60, 'grid out of range')
    refuse_unless(all(1 <= a <= 2 * 10**9 for a in areas), 'area of a pixel')


def wet_pixels(maps, inside, gap, years):
    """{(row, column)} of all wet pixels."""
    if years == 'but_last' and len(maps) > 1:
        note('years: the last map left out')
        maps = maps[:-1]
    wet = set()
    for r in range(len(inside)):
        for c in range(len(inside[r])):
            codes = [m[r][c] for m in maps]
            if not any(code in WATER for code in codes):
                continue
            if not inside[r][c]:
                note('wet: water outside the area')
            elif gap == 'strict' and not all(1 <= code <= 13 for code in codes):
                note('wet: strict, a year missing')
            else:
                note('wet: yes')
                wet.add((r, c))
    return wet


def flood(start, wet, join):
    """All pixels that one can walk to from `start`."""
    steps = [(-1, 0), (1, 0), (0, -1), (0, 1)]
    if join == 8:
        steps += [(-1, -1), (-1, 1), (1, -1), (1, 1)]
    reached, queue = {start}, deque([start])
    while queue:
        r, c = queue.popleft()
        for dr, dc in steps:
            p = (r + dr, c + dc)
            if p in wet and p not in reached:
                reached.add(p)
                queue.append(p)
    return reached


def bodies_of(wet, join, least):
    """The bodies in order, each a sorted list of (row, column)."""
    found, done = [], set()
    for p in sorted(wet):
        if p in done:
            continue                      # p is in a body that is found already
        body = sorted(flood(p, wet, join))
        done.update(body)
        if len(body) < least:
            note('body: too few pixels')
        else:
            note('body: kept')
            found.append(body)
    return found


def centre_of_pixels(body, grid):
    """The centre in whole 10^-9 degrees."""
    x0, y0, dx, dy = (Fraction(v) for v in grid)
    n = len(body)
    X = sum(x0 + (c + HALF) * dx for r, c in body) / n
    Y = sum(y0 - (r + HALF) * dy for r, c in body) / n
    return nearest(X * 10**9), nearest(Y * 10**9)


# ---------------------------------------------------------------- section 4

def ring_sums(ring):
    A = X = Y = Fraction(0)
    for (x1, y1), (x2, y2) in zip(ring, ring[1:] + ring[:1]):
        t = x1 * y2 - x2 * y1
        A += t
        X += (x1 + x2) * t
        Y += (y1 + y2) * t
    if A == 0:
        note('outline: a ring with A = 0 adds nothing')
        return A, A, A
    if A < 0:
        note('outline: a ring turned round')
        A, X, Y = -A, -X, -Y
    return A, X, Y


def outline(parts):
    """((X, Y) in 10^-9 degrees, area in cm2). The area may be 0 here."""
    parts = [[[(Fraction(x), Fraction(y)) for x, y in ring] for ring in part]
             for part in parts]
    # a first corner that is repeated at the end is taken off
    parts = [[ring[:-1] if len(ring) > 1 and ring[0] == ring[-1] else ring
              for ring in part] for part in parts]
    corners = [p for part in parts for ring in part for p in ring]
    refuse_unless(all(len(ring) >= 3 for part in parts for ring in part),
                  'fewer than 3 corners')
    refuse_unless(all(-180 <= x <= 180 and -60 <= y <= 60 for x, y in corners),
                  'a corner out of range')
    if corners:
        for i in (0, 1):
            along = [p[i] for p in corners]
            refuse_unless(max(along) - min(along) <= 2, 'more than 2 degrees across')
    A = X = Y = Fraction(0)
    for part in parts:
        for i, ring in enumerate(part):
            a, x, y = ring_sums(ring)
            if i == 0:
                A, X, Y = A + a, X + x, Y + y
            else:
                note('outline: a hole')
                A, X, Y = A - a, X - x, Y - y
    refuse_unless(A > 0, 'no area')
    centre = nearest(X / (3 * A) * 10**9), nearest(Y / (3 * A) * 10**9)
    # only an outline that crosses itself can have its centre out there
    if not (abs(centre[0]) <= 180 * 10**9 and abs(centre[1]) <= 60 * 10**9):
        note('outline: centre out of range')
        raise Refused('a corner out of range')
    kx, ky = scales(Fraction(centre[1], 10**9))
    note('outline: centre and area')
    return centre, nearest(A / 2 * kx * ky / 100)


def watershed(parts):
    """The centre of a watershed in 10^-9 degrees, or a refusal."""
    try:
        return {'centre': outline(parts)[0]}
    except Refused as e:
        note('watershed: refused')
        return {'refused': str(e)}


# ---------------------------------------------------------------- section 5

NUMBER = re.compile(r'[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?')


def stored_area(stored):
    """Whole cm2 of a stored area in hectares, or None when it is not a number.
    A float is taken by its shortest decimal text, which is its repr."""
    if stored is None:
        note('stored: none')
        return None
    text = stored if isinstance(stored, str) else repr(stored)
    if len(text) > 40:
        note('stored: more than 40 characters')
        return None
    text = text.strip(' ')
    if not NUMBER.fullmatch(text):
        note('stored: not a number')
        return None
    mantissa, _, exponent = text.lower().partition('e')
    value, exponent = Decimal(mantissa), int(exponent or 0)
    size = value.adjusted() + exponent         # the place of the first digit
    if value == 0 or size < -20:
        return 0                               # far below half a cm2
    if size > 20:
        return 10**20 if value > 0 else -10**20          # far out of range
    return nearest(Fraction(value) * Fraction(10)**exponent * 10**8)


def area_for_zone(stored, shape_area, prefer):
    if prefer == 'stored':
        area = stored_area(stored)
        if area is not None and area > 0:
            note('area: stored')
            return area
        if area is not None:
            note('area: stored one not above 0')
    note('area: shape')
    return shape_area


# ---------------------------------------------------------------- section 6

@with_digits
def curve(area):
    """(s, small, large) of the function, for an area in cm2."""
    A = Decimal(area) / 10**8
    s = 1 / (1 + (-50 * (A - Decimal('0.2'))).exp())
    ln = (A + Decimal('0.05')).ln()
    return s, Decimal('126.84') * ln + Decimal('383.57'), 140 * ln + 500


@with_digits
def f_metres(area):
    s, small, large = curve(area)
    return (1 - s) * small + s * large


@with_digits
def first_term(area):
    s, small, large = curve(area)
    return (1 - s) * small


@with_digits
def second_term(area):
    s, small, large = curve(area)
    return s * large


def radius(area, round):
    """(R in mm, margin, sure)"""
    if round == 'second':
        m_exact = second_term(area)
        v = 1000 * (Fraction(first_term(area)) + nearest(m_exact))
        near = min(margin(v), margin(m_exact))
        R = nearest(v)
    elif round == 'none':
        v = 1000 * Fraction(f_metres(area))
        near, R = margin(v), nearest(v)
    else:
        v = f_metres(area)
        near, R = margin(v), 1000 * nearest(v)
    sure = near > TINY
    if sure:
        note('radius: sure')
    else:
        note('radius: not sure')
    return R, near, sure


def beyond(R, area):
    """Is the zone smaller than the body?"""
    return Fraction(PI) * R * R / 100 < area


# ---------------------------------------------------------------- section 7

def area_of_zone(R):
    return nearest(Fraction(PI) * R * R / 10**8)


def zone(centre, area, round):
    """Everything about the zone of one body."""
    refuse_unless(1 <= area <= 10**15, 'an area out of range')
    kx, ky = scales(Fraction(centre[1], 10**9))
    R, near, sure = radius(area, round)
    over = beyond(R, area)
    if over:
        note('zone: beyond')
    return {'centre': centre, 'area': area, 'kx': kx, 'ky': ky, 'radius': R, 'sure': sure,
            'margin': float(near), 'zone area': area_of_zone(R), 'beyond': over}


# ---------------------------------------------------------------- section 8

def calendar_date(d):
    """[year, month, day] as a date of the calendar."""
    try:
        return date(*d)
    except (ValueError, TypeError, OverflowError):
        raise Refused('not a date')


def year_of(d):
    return d.year if d.month >= 7 else d.year - 1


def window(first=None, last=None, y1=None, y2=None, part='accept'):
    """Gives {'years': [first, ..., last]} or {'refused': why}. Dates are [y, m, d]."""
    try:
        refuse_unless(part in ('accept', 'whole', 'refuse'), 'argument part')
        refuse_unless(first is not None or y1 is not None, 'no first date')
        refuse_unless(last is not None or y2 is not None, 'no last date')
        if first is not None and y1 is not None or last is not None and y2 is not None:
            note('window: a date and a year')
        a = calendar_date(first if first is not None else [y1, 7, 1])
        b = calendar_date(last if last is not None else [y2 + 1, 6, 30])
        refuse_unless(a <= b, 'first date after the last')
        starts, ends = (a.month, a.day) == (7, 1), (b.month, b.day) == (6, 30)
        low, high = year_of(a), year_of(b)
        if starts and ends:
            note('window: whole years')
        elif part == 'refuse':
            raise Refused('a part of a year')
        elif part == 'whole':
            low, high = low if starts else low + 1, high if ends else high - 1
            refuse_unless(low <= high, 'no whole year')
            note('window: cut to whole years')
        else:
            note('window: a part counts as a year')
        return {'years': list(range(low, high + 1))}
    except Refused as e:
        note('window: refused')
        return {'refused': str(e)}


# ---------------------------------------------------------------- the whole

def from_maps(maps, grid, inside, areas, gap='ignore', years='all', join=8, least=1,
              round='none'):
    """Sections 3, 6 and 7. maps[year][row][column], grid (x0, y0, dx, dy), inside like a
    map, areas in cm2 for each row. Gives {'bodies': [...]} or {'refused': why}. A body
    that is too large or too wide has its pixels and `refused`, and no other figures."""
    try:
        refuse_unless(round in ('none', 'second', 'whole'), 'argument round')
        check_maps(maps, grid, inside, areas, gap, years, join, least)
    except Refused as e:
        note('maps: refused')
        return {'refused': str(e)}
    out = []
    dx, dy = Fraction(grid[2]), Fraction(grid[3])
    for body in bodies_of(wet_pixels(maps, inside, gap, years), join, least):
        b = {'pixels': body, 'number': len(body)}
        try:
            rows, columns = [r for r, _ in body], [c for _, c in body]
            refuse_unless((max(columns) - min(columns) + 1) * dx <= 2
                          and (max(rows) - min(rows) + 1) * dy <= 2,
                          'more than 2 degrees across')
            b.update(zone(centre_of_pixels(body, grid), sum(areas[r] for r in rows), round))
        except Refused as e:
            note('maps: a body refused')
            b['refused'] = str(e)
        out.append(b)
    if not out:
        note('maps: no body')
    return {'bodies': out}


def from_outline(parts, stored=None, prefer='stored', round='none'):
    """Sections 4 to 7 for a body of a layer."""
    try:
        refuse_unless(prefer in ('stored', 'shape'), 'argument prefer')
        refuse_unless(round in ('none', 'second', 'whole'), 'argument round')
        centre, shape_area = outline(parts)
        return zone(centre, area_for_zone(stored, shape_area, prefer), round)
    except Refused as e:
        note('body of a layer: refused')
        return {'refused': str(e)}
