"""Grids and tables: a plain program for experiments/coverage/shapes/rule_2.md, with a function
for each section.

The marks, the refusals and the limits of size are as in rule_1.py, from which the areas of what
edges enclose are taken too.
"""
import re
from collections import Counter
from fractions import Fraction
from math import floor, isqrt

from rule_1 import (ABSENT, MOST_THINGS, by_part, has_far_corner, known_and_outside, nearest, note,
                    odd_in, one_of, outside, pieces, refuse_first, things, x_at)

MILLION = 1_000_000


def is_no_class(v):
    return outside(v, 1, 13)


def is_wrong_class(v):
    return v is not None and is_no_class(v)


# ---------------------------------------------------------------- section 2

def cut_at(polygon, axis, limit, side):
    """The part of a polygon without dents on one side of a line: where side * p[axis] is at least
    side * limit."""
    kept = []
    for i, p in enumerate(polygon):
        before = polygon[i - 1]
        if (side * before[axis] < side * limit) != (side * p[axis] < side * limit):
            s = Fraction(limit - before[axis]) / (p[axis] - before[axis])
            kept.append(tuple(before[k] + s * (p[k] - before[k]) for k in (0, 1)))
        if side * p[axis] >= side * limit:
            kept.append(p)
    return kept


def area_of(polygon):
    return abs(Fraction(sum(polygon[i - 1][0] * p[1] - p[0] * polygon[i - 1][1]
                            for i, p in enumerate(polygon)), 2))


def grid_cells(outline, side, least, by, holes, most_things=MOST_THINGS, most_cells=10_000_000):
    """Section 2. Gives for each shape its kept cells (i, j, share), and `left`."""
    one_of(by, 'whole', 'parts')
    one_of(holes, 'keep', 'fill')
    used = [part[:1] for part in outline] if holes == 'fill' else outline
    shapes = [used] if by == 'whole' else [[part] for part in used]

    def grid(shape):
        """The west and south side, and the numbers of columns and rows."""
        xs = [x for part in shape for ring in part for x, _ in ring]
        ys = [y for part in shape for ring in part for _, y in ring]
        if not xs:
            return 0, 0, 0, 0
        return min(xs), min(ys), (max(xs) - min(xs)) // side + 1, (max(ys) - min(ys)) // side + 1

    def number_of_cells():
        if side < 1:                      # such a grid has no cells
            return 0
        return sum(columns * rows for _, _, columns, rows in map(grid, shapes))

    refuse_first(
        ('Long', lambda: things(outline) > most_things),
        ('Side', lambda: outside(side, 1, 10**15)),
        ('Least', lambda: outside(least, 1, 1_000)),
        ('Corner', lambda: has_far_corner([outline])),
        ('Large', lambda: number_of_cells() > most_cells))
    answers = []
    for shape in shapes:
        west, south, columns, rows = grid(shape)
        inside = []                       # pieces with four corners, which make up the shape
        for area, low, high, left, right, turns in pieces([ring for part in shape for ring in part]):
            if odd_in(by_part(shape, turns)):
                inside.append((area, [(x_at(left, low), low), (x_at(right, low), low),
                                      (x_at(right, high), high), (x_at(left, high), high)]))
        whole = sum(area for area, _ in inside)
        kept, covered = [], 0
        for i in range(columns):
            slices = [cut_at(cut_at(piece, 0, west + i * side, 1), 0, west + (i + 1) * side, -1)
                      for _, piece in inside]
            for j in range(rows):
                shared = sum(area_of(cut_at(cut_at(piece, 1, south + j * side, 1), 1, south + (j + 1) * side, -1))
                             for piece in slices)
                note('2.2 a cell without any of the shape', shared == 0)
                note('2.2 a cell with exactly `least`', 1_000 * shared == least * side**2)
                note('2.2 a cell with less than `least`', 0 < 1_000 * shared < least * side**2)
                if 1_000 * shared >= least * side**2:
                    kept.append((i, j, nearest(Fraction(shared) * MILLION / side**2, '2.2 a half in a share')))
                    covered += shared
        left = nearest(Fraction(whole - covered) * MILLION / whole, '2.2 a half in `left`') if whole else None
        note('2.2 a shape without an area', not whole)
        answers.append({'cells': kept, 'left': left})
    return answers


# ---------------------------------------------------------------- section 3

def crop_share(cells, crops, over, most_cells=10_000_000, most_pixels=10**9):
    """Section 3. cells: for each the classes of its pixels. Gives (pixels, b, share, kept)."""
    refuse_first(
        ('Long', lambda: len(cells) > most_cells or sum(map(len, cells)) > most_pixels),
        ('Over', lambda: outside(over, 0, 1_000)),
        ('Crops', lambda: any(is_no_class(v) for v in crops)),
        ('Code', lambda: any(is_wrong_class(v) for cell in cells for v in cell)))
    answers = []
    for cell in cells:
        known = [v for v in cell if v is not None]
        a, b = sum(v in crops for v in known), len(known)
        note('2.3 a share of exactly `over`', b > 0 and 1_000 * a == over * b)
        answers.append((len(cell), b, nearest(Fraction(MILLION * a, b), '2.3 a half in a share') if b else None,
                        b > 0 and 1_000 * a > over * b))
    return answers


# ---------------------------------------------------------------- section 4

def joined(first, further, join, twice, clash, most_tables=100, most_columns=1_000,
           most_lines=1_000_000, most_joined=10_000_000):
    """Section 4. A table is (columns, lines), a line (key, values). A further table can be ABSENT."""
    one_of(join, 'inner', 'left')
    one_of(twice, 'refuse', 'all')
    one_of(clash, 'last', 'first')
    absent = [n for n, table in enumerate(further, 1) if table == ABSENT]
    there = [(n, table) for n, table in enumerate(further, 1) if table != ABSENT]
    tables = [first] + [table for _, table in there]

    def with_a_key_twice():
        """The place of the first further table that has a key on two lines, or 0."""
        for n, (_, lines) in there:
            keys = [key for key, _ in lines if key is not None]
            if twice == 'refuse' and len(set(keys)) < len(keys):
                return n
        return 0

    def is_too_large():
        """Every line of the first table grows for itself."""
        many = Counter(key for key, _ in first[1])
        for _, (_, lines) in there:
            fits = Counter(key for key, _ in lines if key is not None)
            many = Counter({key: n * (fits[key] or join == 'left') for key, n in many.items()})
            if sum(many.values()) > most_joined:
                return True
        return False

    refuse_first(
        ('Long', lambda: len(further) > most_tables
         or any(len(columns) > most_columns or len(lines) > most_lines for columns, lines in tables)),
        ('Names', lambda: any(len(set(columns)) < len(columns) for columns, _ in tables)),
        ('Fields', lambda: any(len(values) != len(columns) for columns, lines in tables for _, values in lines)),
        ('Twice', with_a_key_twice),
        ('Large', is_too_large))

    # so far: for each line its key, and the lines of the tables that are joined in it, by column
    so_far = [(key, [dict(zip(first[0], values))]) for key, values in first[1]]
    columns = list(first[0])
    for _, (names, lines) in there:
        columns += [name for name in names if name not in columns]
        after = []
        for key, parts in so_far:
            fits = [values for other, values in lines if key is not None and other == key]
            note('2.4 several lines with the key', len(fits) > 1)
            after += [(key, parts + [dict(zip(names, values))]) for values in fits]
            if not fits and join == 'left':
                after.append((key, parts))
        so_far = after
    answer = []
    for key, parts in so_far:
        values, doubt = [], []
        for name in columns:
            known = [part[name] for part in parts if part.get(name) is not None]
            values.append((known[-1] if clash == 'last' else known[0]) if known else None)
            if len(set(known)) > 1:
                doubt.append(name)
            note('2.4 three values for one column', len(set(known)) > 2)
            note('2.4 a missing value beside a known one', known and any(name in part and part[name] is None for part in parts))
        answer.append((key, values, doubt))
    return {'columns': columns, 'lines': answer, 'absent': absent}


# ---------------------------------------------------------------- section 5

def pixel_area(a, b, d, e):
    """Section 5. In cm2, from four numbers in nanometres."""
    refuse_first(
        ('Grid', lambda: any(outside(v, -10**15, 10**15) for v in (a, b, d, e))),
        ('Flat', lambda: a * e - b * d == 0))
    return nearest(Fraction(abs(a * e - b * d), 10**14), '2.5 a half of a cm2')


# ---------------------------------------------------------------- section 6

def most_frequent(Y, pixels, gaps, tie):
    """Section 6. pixels: for each its classes of the Y years. Gives (class, votes, known, tied)."""
    one_of(gaps, 'skip', 'vote')
    one_of(tie, 'low', 'middle', 'late', 'none')
    if any(len(years) != Y for years in pixels):
        raise ValueError('a pixel has not one class for each year')
    refuse_first(
        ('Years', lambda: outside(Y, 1, 100)),
        ('Code', lambda: any(is_wrong_class(v) for years in pixels for v in years)))
    answers = []
    for years in pixels:
        known = sum(v is not None for v in years)
        votes = [(y, v) for y, v in enumerate(years, 1) if v is not None or gaps == 'vote']
        if not votes:
            answers.append((None, 0, known, False))
            continue
        number = Counter(v for _, v in votes)
        most = max(number.values())
        leaders = [v for v in number if number[v] == most]
        voted = [(y, v) for y, v in votes if v in leaders]
        note('2.6 two leaders', len(leaders) == 2)
        note('2.6 three leaders or more', len(leaders) > 2)
        note('2.6 "missing" among several leaders', len(leaders) > 1 and None in leaders)
        if len(leaders) == 1:
            winner = leaders[0]
        elif tie == 'low':
            winner = min(leaders, key=lambda v: 14 if v is None else v)
        elif tie == 'middle':
            distances = sorted(abs(2 * y - (Y + 1)) for y, _ in voted)
            winner = min(voted, key=lambda vote: (abs(2 * vote[0] - (Y + 1)), vote[0]))[1]
            note('2.6 two years are the same way from the middle', distances[0] == distances[1])
        elif tie == 'late':
            winner = max(voted, key=lambda vote: vote[0])[1]
        else:
            winner = None
        answers.append((winner, most, known, len(leaders) > 1))
    return answers


# ---------------------------------------------------------------- section 7

def soil_on_land(values, classes, land, most_pixels=10**9):
    """Section 7. Gives the values that are kept and the five numbers of pixels."""
    refuse_first(
        ('Long', lambda: max(len(values), len(classes)) > most_pixels),
        ('Map', lambda: len(classes) != len(values)),
        ('Land', lambda: any(is_no_class(v) for v in land)),
        ('Code', lambda: any(is_wrong_class(v) for v in classes)),
        ('Value', lambda: any(known_and_outside(v, -10**12, 10**12) for v in values)))
    kept, numbers = [], [0] * 5
    for value, c in zip(values, classes):
        wanted = c is not None and c in land
        kept.append(value if wanted else None)
        if wanted:
            numbers[0 if value is not None else 1] += 1
        elif value is None:
            numbers[4] += 1
        else:
            numbers[2 if c is not None else 3] += 1
    return {'values': kept, 'numbers': numbers}


# ---------------------------------------------------------------- section 8

def greenness(dates, drop, first, last, end, most_dates=100_000, most_drops=1_000):
    """Section 8. dates: (day, value, weight)."""
    one_of(end, 'with', 'without')

    def is_no_day(v):
        return outside(v, -1_000_000, 1_000_000)
    refuse_first(
        ('Long', lambda: len(dates) > most_dates or len(drop) > most_drops),
        ('Window', lambda: is_no_day(first) or is_no_day(last) or first > last),
        ('Day', lambda: any(is_no_day(day) for day, _, _ in dates)),
        ('Value', lambda: any(known_and_outside(v, -10_000, 10_000) for _, v, _ in dates)),
        ('Weight', lambda: any(known_and_outside(w, 0, 100) for _, _, w in dates)
         or any(outside(w, 0, 100) for w in drop)))
    series, window = [], []
    for day, value, weight in dates:
        is_good = value is not None and (not drop or (weight is not None and weight not in drop))
        note('2.8 a known value without a weight', value is not None and weight is None)
        series.append(value if is_good else None)
        note('2.8 a date on `first`', day == first)
        note('2.8 a date on `last`', day == last)
        if first <= day < last or (day == last and end == 'with'):
            window.append(series[-1])
    good = [v for v in window if v is not None]
    note('2.8 dates in the window, but none good', window and not good)
    return {'series': series, 'mean': nearest(Fraction(sum(good), len(good)), '2.8 a half in the mean') if good else None,
            'k': len(good), 'n': len(window)}


# ---------------------------------------------------------------- section 9

def fire(Y, pixels, least, most_pixels=1_000_000):
    """Section 9. pixels: (part, power, peak, days)."""
    refuse_first(
        ('Long', lambda: len(pixels) > most_pixels),
        ('Years', lambda: outside(Y, 1, 60)),
        ('Least', lambda: outside(least, 0, MILLION)),
        ('Part', lambda: any(outside(p[0], 1, MILLION) for p in pixels)),
        ('Value', lambda: any(known_and_outside(v, 0, most) for p in pixels
                              for v, most in zip(p[1:], (600_000_000, 10_000_000, 21_960)))))
    mean = days_a_year = None
    with_power = [(part, power) for part, power, _, _ in pixels if power is not None]
    if with_power:
        mean = nearest(Fraction(100 * sum(part * power for part, power in with_power),
                                Y * sum(part for part, _ in with_power)), '2.9 a half in the mean power')
    peaks = [peak for _, _, peak, _ in pixels if peak is not None]
    with_days = [(part, days) for part, _, _, days in pixels if days is not None]
    if with_days:
        s = sum(part * days for part, days in with_days)
        note('2.9 exactly `least`', s == 1_000 * least > 0)
        note('2.9 below `least`', 0 < s < 1_000 * least)
        days_a_year = 0 if s < 1_000 * least else nearest(Fraction(s, 1_000 * Y), '2.9 a half in the days')
    return {'mean power': mean, 'peak': max(peaks) if peaks else None, 'days a year': days_a_year,
            'parts': sum(p[0] for p in pixels), 'parts with days': sum(part for part, _ in with_days)}


# ---------------------------------------------------------------- section 10

NUMBER = r'(-?[0-9]+(?:\.[0-9]{1,6})?)'
BELOW = re.compile('< *' + NUMBER)
FROM = re.compile('> *' + NUMBER)
BETWEEN = re.compile(NUMBER + ' *- *' + NUMBER)
ALONE = re.compile(NUMBER)


def millionths(text):
    return int(Fraction(text) * MILLION)


def intervals(text, most_characters=10_000):
    """Section 10. Gives the cuts, in millionths, and the labels."""
    refuse_first(('Long', lambda: len(text) > most_characters))
    wanted = []                           # (a, b) for a <= x < b, with None for no limit

    def fault(piece):
        for form in (BELOW, FROM, BETWEEN, ALONE):
            match = form.fullmatch(piece)
            if match:
                break
        else:
            return 'Text'
        numbers = [millionths(n) for n in match.groups()]
        if any(abs(n) > 10**9 * MILLION for n in numbers):
            return 'Number'
        if form is ALONE:
            return 'Single'
        if form is BETWEEN and numbers[0] >= numbers[1]:
            return 'Order'
        wanted.append({BELOW: (None, numbers[0]), FROM: (numbers[0], None), BETWEEN: tuple(numbers)}[form])
        return None

    for place, piece in enumerate(text.split(','), 1):
        reason = fault(piece.strip(' '))
        if reason:
            refuse_first((reason, lambda: place))

    def label(x):
        return int(any((a is None or x >= a) and (b is None or x < b) for a, b in wanted))
    limits = sorted({v for piece in wanted for v in piece if v is not None})
    cuts, labels = [], [label(limits[0] - 1)]
    for limit in limits:                  # from one limit to the next all values are alike
        if label(limit) != labels[-1]:
            cuts.append(limit)
            labels.append(label(limit))
        else:
            note('2.10 a limit that is no cut')
    note('2.10 all values', not cuts)
    note('2.10 intervals that only touch', any(a is not None and a == b for a, _ in wanted for _, b in wanted))
    return {'cuts': cuts, 'labels': labels}


# ---------------------------------------------------------------- section 11

def dry_curve_number(C):
    """Section 11. In hundredths."""
    refuse_first(('Number', lambda: known_and_outside(C, 0, 10_000)))
    if C is None:
        return None
    return nearest(Fraction(7_500 * C, 17_500 - C), '2.11 a half')


# ---------------------------------------------------------------- section 12

def gradient(T, most_denominator=16 * 10**24):
    """Section 12. The root of T in millionths, nearest. T is an int, a Fraction or None.

    For a whole number n, n^2 <= 4 * 10^12 * T is the same as n^2 <= the whole part of that. So
    the root of the whole part, rounded down, is the largest such n, and no precision is lost."""
    if T is None:
        return None
    if type(T) not in (int, Fraction):
        raise ValueError(f'{T!r} is no fraction')
    refuse_first(('Slope', lambda: not 0 <= T <= 242_000_000 or T.denominator > most_denominator))
    four_squares = 4 * 10**12 * T
    n = isqrt(floor(four_squares))        # 2d - 1 or 2d
    d = (n + 1) // 2
    assert (d == 0 or (2 * d - 1)**2 <= four_squares) and four_squares < (2 * d + 1)**2
    note('2.12 a root that lies on a half', d > 0 and four_squares == (2 * d - 1)**2)
    return d
