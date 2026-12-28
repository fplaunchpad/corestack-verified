"""When the monsoon sets in, and how far the rain is from normal: a plain program for
experiments/coverage/drought/rule_1.md, with a function for each section.

Whole numbers are int, positions and quotients are int or Fraction, and nothing is ever a
float. An outline is [part, ...], a part [ring, ...], a ring [(x, y), ...]. A missing figure
is None, but for the numbers for which the words give a code. Every function that can refuse
raises Refused with the reason of the words.
"""
from collections import Counter
from fractions import Fraction
from math import ceil, floor

HALF = Fraction(1, 2)
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name, reached=True):
    if reached:
        seen[name] += 1


class Refused(Exception):
    """The input is refused. The text is the reason."""


def refuse_unless(ok, reason):
    if not ok:
        raise Refused(reason)


def one_of(value, *allowed):
    """An argument with a name that the words do not have is a mistake of the caller."""
    if value not in allowed:
        raise ValueError(f'{value!r} is not one of {allowed}')


def whole(v, low, high):
    return type(v) is int and low <= v <= high


def exact(v, low, high):
    return type(v) in (int, Fraction) and low <= v <= high


# ---------------------------------------------------------------- section 1

MISSING_RAIN = -1
MISSING_DEVIATION = -1_000_000
MOST_RAIN = 2_000_000
LAST_DAY = 116            # 31 August
FIRST_YEAR = 1981


def nearest(v):
    """The largest whole number that is at most v + 1/2."""
    note('nearest: exactly a half', Fraction(v).denominator == 2)
    return floor(v + HALF)


def leap(year):
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)


def day_of_year(d, year):
    """The day of the year, from 1, of day d of the onset."""
    return (128 if leap(year) else 127) + d


def standard_week(d):
    return 19 + d // 7


def centre(row, col):
    """The centre of a cell of the rain grid, as (degrees east, degrees north)."""
    return Fraction(2 * col + 1, 40) - 180, 50 - Fraction(2 * row + 1, 40)


def cells_of(row, col, down, across):
    return [(row + r, col + c) for r in range(down) for c in range(across)]


def place_ok(row, col, down, across):
    return (whole(row, 0, 3999) and whole(col, 0, 7199) and whole(down, 1, 1000)
            and whole(across, 1, 1000) and row + down <= 4000 and col + across <= 7200)


# ---------------------------------------------------------------- outlines

def edges_of(ring):
    """Each corner with the next, and the last with the first."""
    return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]


def in_ring(x, y, ring):
    crossed = 0
    for (x1, y1), (x2, y2) in edges_of(ring):
        if (y1 > y) != (y2 > y):
            there = x1 + Fraction((y - y1) * (x2 - x1), y2 - y1)
            note('outline: a centre on an edge', there == x)
            crossed += there > x
    return crossed % 2 == 1


def in_part(x, y, part):
    return sum(in_ring(x, y, ring) for ring in part) % 2 == 1


def in_outline(x, y, outline):
    return any(in_part(x, y, part) for part in outline)


def corners_of(outline):
    return [corner for part in outline for ring in part for corner in ring]


def area_of(outline, box=None):
    """The exact area of the points in an odd number of rings of at least one part and, with
    a box (west, south, east, north), also in the box.

    The plane is cut into strips at the height of every corner and of every crossing of two
    edges. Within a strip no two edges cross. So their order at the middle is their order
    everywhere, and the width at the middle times the height is the area.
    """
    shapes = list(outline)
    if box is not None:
        w, s, e, n = box
        shapes.append([[(w, s), (e, s), (e, n), (w, n)]])
    lines = []            # (shape, low y, high y, slope, x at y = 0), x as a function of y
    for k, part in enumerate(shapes):
        for ring in part:
            for (x1, y1), (x2, y2) in edges_of(ring):
                if y1 != y2:
                    slope = Fraction(x2 - x1) / (y2 - y1)
                    lines.append((k, min(y1, y2), max(y1, y2), slope, x1 - slope * y1))
    heights = {y for line in lines for y in line[1:3]}
    for i, (_, low, high, a, b) in enumerate(lines):
        for _, low2, high2, a2, b2 in lines[:i]:
            if a != a2:
                y = (b2 - b) / (a - a2)
                if max(low, low2) < y < min(high, high2):
                    heights.add(y)
                    note('area: two edges cross')
    heights = sorted(heights)
    total = Fraction(0)
    for y1, y2 in zip(heights, heights[1:]):
        middle = Fraction(y1 + y2) / 2
        across = sorted((a * middle + b, k) for k, low, high, a, b in lines
                        if low <= y1 and high >= y2)
        odd = [False] * len(shapes)
        for (x, k), (x_next, _) in zip(across, across[1:]):
            odd[k] = not odd[k]
            if any(odd[:len(outline)]) and (box is None or odd[-1]):
                total += (x_next - x) * (y2 - y1)
                note('area: two parts lie on each other', sum(odd[:len(outline)]) > 1)
    return total


# ---------------------------------------------------------------- section 2

def regions(row, col, down, across, land, areas, mainland):
    """The region of each cell, and 1 or 0 for India. `areas` is a list of (outline, code)."""
    refuse_unless(place_ok(row, col, down, across), 'Place')
    refuse_unless(len(land) == down * across and all(whole(v, 0, 1) for v in land), 'Land')
    refuse_unless(all(whole(code, 0, 7) for _, code in areas), 'Code')
    for outline in [outline for outline, _ in areas] + list(mainland):
        refuse_unless(all(exact(x, -180, 180) and exact(y, -90, 90)
                          for x, y in corners_of(outline)), 'Corner')
    cells = cells_of(row, col, down, across)
    own = {}              # step 1
    for cell in cells:
        codes = [code for outline, code in areas if code and in_outline(*centre(*cell), outline)]
        if codes:
            own[cell] = codes[-1]
            note('region: two areas on one cell, with different codes', len(set(codes)) > 1)
    refuse_unless(own, 'No region')
    region = []
    for (r, c), on_land in zip(cells, land):
        def order(cell):
            return (cell[0] - r) ** 2 + (cell[1] - c) ** 2, cell[0], cell[1]
        source = min(own, key=order)
        if source != (r, c):
            note('region: from the nearest cell')
            equal = {cell: own[cell] for cell in own if order(cell)[0] == order(source)[0]}
            if len(set(equal.values())) > 1:
                note('region: equally near in other rows', len({cell[0] for cell in equal}) > 1)
                note('region: equally near in one row',
                     len({code for cell, code in equal.items() if cell[0] == source[0]}) > 1)
            note('region: from a cell that is not land', not land[cells.index(source)])
        note('region: a cell that is not land', not on_land)
        region.append(own[source] if on_land else 0)
    india = [int(on_land == 1 and any(in_outline(*centre(*cell), o) for o in mainland))
             for cell, on_land in zip(cells, land)]
    note('region: land outside India', any(a and not b for a, b in zip(land, india)))
    note('region: no mainland', not mainland)
    return {'region': region, 'india': india}


# ---------------------------------------------------------------- section 3

# limit in micrometres a day or None, speed in quarter degrees a day, margin in days
SETTINGS = [(2500, 3, 3), (5000, 4, 0), (1000, 3, 3), (500, 2, 5), (500, 8, 5), (1000, 3, 3),
            (None, 3, 0)]
NO_RAIN, RAIN, NO_TEST = 3, 1, 2


def kerala_day(stations):
    """Step 1, for the 117 lists of 12 stations of one year. None when there is no such day."""
    wet = [sum(v >= 15_000 for v in day) >= 6 for day in stations]
    for d in range(15, LAST_DAY + 1):
        if wet[d] and wet[d - 1]:
            note('kerala: the pair begins on day 14', d == 15)
            note('kerala: the pair ends on day 116', d == LAST_DAY)
            return d
    return None


def way_north(row, speed):
    """Step 2: the larger of 0 and (n - 10) / (speed / 4)."""
    note('way north: south of 10 degrees', centre(row, 0)[1] < 10)
    return max(Fraction(0), (centre(row, 0)[1] - 10) / Fraction(speed, 4))


def neighbours(place, k, india):
    """Step 3: the places in the list of the cells that count for cell k."""
    cells = cells_of(*place)
    r, c = cells[k]
    box = [j for j, (r2, c2) in enumerate(cells) if abs(r2 - r) <= 10 and abs(c2 - c) <= 10]
    note('wet: a cell in India beyond the box', sum(india) > sum(india[j] for j in box))
    return [j for j in box if india[j]]


def is_wet(rain, near, limit):
    """Step 3, for the rain of one day."""
    total = sum(max(rain[j], 0) for j in near)
    if near:
        note('wet: exactly the limit', total == limit * len(near))
        there = [rain[j] for j in near if rain[j] != MISSING_RAIN]
        note('wet: not wet only because missing rain is 0',
             total < limit * len(near) and there and sum(there) >= limit * len(there))
    return bool(near) and total >= limit * len(near)


def search(e, days, near, limit):
    """Step 4: (day, mark) for the 117 lists of rain of one year."""
    if limit is None:
        note('search: no test, e above 116', e > LAST_DAY)
        note('search: no test, e to 116', e <= LAST_DAY)
        return min(e, LAST_DAY), NO_TEST
    if e > LAST_DAY:
        note('search: e above 116')
        return LAST_DAY, NO_RAIN
    before = is_wet(days[e - 1], near, limit)
    for d in range(e, LAST_DAY + 1):
        now = is_wet(days[d], near, limit)
        if now and before:
            note('search: a pair across e', d == e)
            note('search: a pair later than e', d > e)
            note('search: found on day 116', d == LAST_DAY)
            return d, RAIN
        before = now
    note('search: no pair')
    note('search: no cell of India in the box', not near)
    return e, NO_RAIN


def median_of_days(values):
    """The middle one, or the mean of the two in the middle."""
    values = sorted(values)
    n = len(values)
    note('usual lag: odd number of years', n % 2 == 1)
    note('usual lag: even number of years', n % 2 == 0)
    return Fraction(values[(n - 1) // 2] + values[n // 2], 2)


def onset(row, col, down, across, region, india, Y, season, rain, stations, table=SETTINGS):
    """rain[year][day][cell] and stations[year][day][station]. The answer is K and, for each
    cell with a region, (e, day, week, mark), else None."""
    refuse_unless(whole(Y, 1, 120) and whole(season, FIRST_YEAR, FIRST_YEAR + Y - 1), 'Years')
    refuse_unless(place_ok(row, col, down, across), 'Place')
    n = down * across
    refuse_unless(len(region) == n == len(india) and all(whole(v, 0, 7) for v in region)
                  and all(whole(v, 0, 1) for v in india)
                  and not any(i and not r for r, i in zip(region, india)), 'Cells')
    refuse_unless(len(table) == 7 and all(
        (limit is None or whole(limit, 1, 1_000_000)) and whole(speed, 1, 40)
        and whole(margin, 0, 60) for limit, speed, margin in table), 'Table')
    refuse_unless(len(rain) == Y == len(stations)
                  and all(len(year) == 117 and all(len(day) == n for day in year) for year in rain)
                  and all(len(year) == 117 and all(len(day) == 12 for day in year)
                          for year in stations), 'Days')
    refuse_unless(all(whole(v, -1, MOST_RAIN) for years in (rain, stations) for year in years
                      for day in year for v in day), 'Values')
    K = [kerala_day(year) for year in stations]
    refuse_unless(None not in K, 'Kerala')
    this = season - FIRST_YEAR
    note('onset: years after the season', this < Y - 1)
    note('onset: a first year', this == 0)
    answer = []
    for k in range(n):
        if region[k] == 0:
            note('onset: a cell without a region')
            answer.append(None)
            continue
        limit, speed, margin = table[region[k] - 1]
        T = way_north(row + k // across, speed)
        near = neighbours((row, col, down, across), k, india)
        note('onset: a cell outside India', not india[k])
        note('onset: a cell outside India with wet days of others', not india[k] and near)
        U = Fraction(0)
        if this:
            U = median_of_days([search(ceil(K[y] + T), rain[y], near, limit)[0] - K[y]
                                for y in range(this)])
            note('usual lag: ends in a half', U.denominator == 2)
        late = max(T, U - margin, 0)
        note('onset: e from the way north', late == T > 0)
        note('onset: e from the usual lag', late == U - margin > T)
        note('onset: e is the Kerala day', late == 0)
        e = ceil(K[this] + late)
        day, mark = search(e, rain[this], near, limit)
        answer.append((e, day, standard_week(day), mark))
    return {'K': K[this], 'cells': answer}


# ---------------------------------------------------------------- section 4

def mean_by_weight(pairs, gaps):
    """The mean of [(weight, value), ...]. None when there is none, or with `strict` when one
    is None."""
    there = [(w, v) for w, v in pairs if v is not None]
    if not there or (gaps == 'strict' and len(there) < len(pairs)):
        note('mean: missing, no cell has a value', not there)
        note('mean: missing, strict', bool(there))
        return None
    note('mean: some cells skipped', len(there) < len(pairs))
    return sum(w * Fraction(v) for w, v in there) / sum(w for w, _ in there)


def total_or_missing(values):
    return None if any(v is None for v in values) else sum(values, Fraction(0))


def weeks_of_cell(season, past):
    """Step 1: four sums of the season and four normals."""
    def week(days, k):
        seven = days[7 * k:7 * k + 7]
        return None if MISSING_RAIN in seven else sum(seven)
    rain, normal = [], []
    for k in range(4):
        rain.append(week(season, k))
        total = total_or_missing([week(year, k) for year in past])
        normal.append(None if total is None else total / len(past))
    return rain, normal


def percent_off(A, N):
    """Step 4."""
    if A is None or N is None or N == 0:
        note('deviation: missing, a normal of 0', A is not None and N == 0)
        note('deviation: missing rain', A is None)
        note('deviation: missing normal', N is None)
        return None
    return 100 * (A - N) / N


def deviation(P, cells, mean='totals', gaps='skip'):
    """`P` past years, and for each cell (weight, 28 days, P lists of 28 days). The answer has
    the exact q, or None, and the number that is given out."""
    one_of(mean, 'totals', 'ratios')
    one_of(gaps, 'skip', 'strict')
    refuse_unless(whole(P, 1, 120), 'Years')
    refuse_unless(1 <= len(cells) <= 100_000
                  and all(whole(w, 1, 1_000_000) for w, _, _ in cells), 'Cells')
    refuse_unless(all(len(past) == P and all(len(days) == 28 for days in [season, *past])
                      for _, season, past in cells), 'Days')
    refuse_unless(all(whole(v, -1, MOST_RAIN) for _, season, past in cells
                      for days in [season, *past] for v in days), 'Values')
    weeks = [(w, *weeks_of_cell(season, past)) for w, season, past in cells]
    if mean == 'ratios':
        q = mean_by_weight([(w, percent_off(total_or_missing(rain), total_or_missing(normal)))
                            for w, rain, normal in weeks], gaps)
    else:
        note('deviation: rain and normal of one week over different cells', gaps == 'skip' and any(
            {i for i, x in enumerate(weeks) if x[1][k] is not None}
            != {i for i, x in enumerate(weeks) if x[2][k] is not None} for k in range(4)))
        A = total_or_missing([mean_by_weight([(w, rain[k]) for w, rain, _ in weeks], gaps)
                              for k in range(4)])
        N = total_or_missing([mean_by_weight([(w, normal[k]) for w, _, normal in weeks], gaps)
                              for k in range(4)])
        q = percent_off(A, N)
    return {'q': q, 'given': MISSING_DEVIATION if q is None else nearest(100 * q)}


# ---------------------------------------------------------------- section 5

def class_of_deviation(q, limits='manual'):
    """-1 not known, 0 normal, 1 deficit, 2 scanty, from the exact q."""
    one_of(limits, 'manual', 'older')
    if q is None:
        note('class: not known')
        return -1
    note('class: q is -19', q == -19)
    note('class: q is -59', q == -59)
    note('class: q is -60', q == -60)
    if q >= -19:
        return 0
    if limits == 'manual':
        return 2 if q <= -60 else 1
    return 2 if q < -59 else 1


# ---------------------------------------------------------------- section 6

def _box(*texts, percent):
    return (*map(Fraction, texts), percent)


ZONES = [             # west, south, east, north, percent
    _box('69.17606600131256', '26.132493256032653', '82.09598787631256', '37.50688033728282',
         percent=75),
    _box('67.68192537631256', '18.36801791110178', '76.00956209506256', '26.148475498372616',
         percent=75),
    _box('76.0413365622055', '18.346936996159776', '82.0398717184555', '26.089074629747927',
         percent=69),
    _box('82.15028471689531', '18.390939094394867', '99.33290190439531', '30.784246603238188',
         percent=65),
    _box('72.28204341674216', '7.596336766662568', '84.43292232299216', '18.348999397274717',
         percent=50)]


def zone(outline, table=ZONES, pick='first'):
    """Step 1: the number of the box, from 1, and its percent."""
    one_of(pick, 'first', 'largest')
    refuse_unless(all(exact(x, -180, 180) and exact(y, -90, 90)
                      for x, y in corners_of(outline)), 'Corner')
    refuse_unless(1 <= len(table) <= 20 and all(
        w < e and s < n and whole(percent, 0, 100) for w, s, e, n, percent in table), 'Table')
    areas = [area_of(outline, line[:4]) for line in table]
    refuse_unless(any(areas), 'No zone')
    first = next(i for i, a in enumerate(areas) if a > 0)
    best = areas.index(max(areas))
    note('zone: the largest is not the first', first != best)
    note('zone: two boxes with the largest area', areas.count(max(areas)) > 1)
    i = first if pick == 'first' else best
    return {'zone': i + 1, 'percent': table[i][4]}


def percentile(values, percent, rank):
    """Step 2.3, for any number of values. The words have 52."""
    s = sorted(values)
    n = len(s)
    if rank == 'step':
        j = max(1, ceil(Fraction(percent * n, 100)))
        return Fraction(s[j - 1])
    h = Fraction(percent * (n - 1), 100)
    k = floor(h)
    if k == n - 1:
        return Fraction(s[k])
    note('limit: between two numbers', h != k and s[k] != s[k + 1])
    return s[k] + (h - k) * (s[k + 1] - s[k])


def days_of_bin(i, bins):
    first = 7 * i if bins == 'eight' else 7 * i + 1
    return range(max(first, 1), 7 * i + 8)


def older_onset(years, percent, bins='eight', rank='line', day='before', own=1):
    """Step 2. years[0] is 1981 and the last one is the season. Day 1 is years[y][0]."""
    one_of(bins, 'eight', 'seven')
    one_of(rank, 'line', 'step')
    one_of(day, 'before', 'on')
    one_of(own, 0, 1)
    refuse_unless(1 <= len(years) <= 120 and not (len(years) == 1 and own == 0), 'Years')
    refuse_unless(whole(percent, 0, 100), 'Percent')
    refuse_unless(all(len(year) == (366 if leap(FIRST_YEAR + y) else 365)
                      for y, year in enumerate(years)), 'Days')
    refuse_unless(all(whole(v, 0, 10**12) for year in years for v in year), 'Values')
    season = years[-1]
    used = years if own else years[:-1]
    W = [sum(year[d - 1] for year in used for d in days_of_bin(i, bins)) for i in range(52)]
    L = percentile(W, percent, rank)
    over = [i for i in range(18, 52) if W[i] >= L]
    passed = int(bool(over))
    i = over[0] if over else 18
    note('bin: none reaches the limit', not over)
    note('bin: exactly the limit', over and W[i] == L)
    note('bin: the last one, 51', i == 51)
    x = [season[7 * i + j - 1] for j in range(1, 7)]
    for j in range(1, 6):
        if x[j] > x[j - 1]:
            note('day: a rise')
            note('day: a rise from day 5 to day 6 only', j == 5)
            return {'bin': i, 'day': 7 * i + j + (day == 'on'), 'passed': passed, 'rose': 1}
    note('day: no rise')
    note('day: a rise on the seventh day is not seen', season[7 * i + 6] > x[5])
    return {'bin': i, 'day': 7 * i + 1, 'passed': passed, 'rose': 0}


def date_of(day, year):
    """(month, day of the month) of a day of the year."""
    for month, length in enumerate((31, 29 if leap(year) else 28, 31, 30, 31, 30, 31, 31, 30,
                                    31, 30, 31), 1):
        if day <= length:
            return month, day
        day -= length
    raise ValueError('no such day')
