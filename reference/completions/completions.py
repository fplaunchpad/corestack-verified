"""The last step of eight calculations: a plain program for native/completions/rule.md.

A map is a list of rows, a row a list of whole numbers. `Refused` is raised where the rule
gives no figure at all. Every number is exact until it is given out: whole numbers,
fractions, and `isqrt` where a root is rounded down.
"""
from collections import Counter
from fractions import Fraction
from math import floor, isqrt

seen = Counter()          # how often each branch was reached, for made_up.py


def note(name):
    seen[name] += 1


class Refused(Exception):
    pass


def refuse_if(bad, why):
    if bad:
        note('refused: ' + why)
        raise Refused(why)


def cells(rows):
    return [(y, x, v) for y, row in enumerate(rows) for x, v in enumerate(row)]


# ------------------------------------------------ common to 106, 116 and 58

LARGEST_AREA = 2_000_000_000


def check_shape(rows, most, who):
    refuse_if(any(len(r) != len(rows[0]) for r in rows), who + ', rows of different lengths')
    refuse_if(len(rows) > most, who + ', too many rows')
    refuse_if(bool(rows) and len(rows[0]) > most, who + ', too many columns')


def check_ground(rows, ground, who):
    refuse_if(len(ground) != len(rows), who + ', number of ground areas')
    refuse_if(any(g < 1 for g in ground), who + ', ground area below 1')
    refuse_if(any(g > LARGEST_AREA for g in ground), who + ', ground area too large')


def check_land(rows, ground):
    check_shape(rows, 40_000, 'land')
    refuse_if(any(v < -1 for _, _, v in cells(rows)), 'land, value below -1')
    check_ground(rows, ground, 'land')


def without_data(v):
    return v == 0 or v >= 14


def area_where(rows, ground, wanted):
    return sum(ground[y] for y, _, v in cells(rows) if wanted(v))


def area_of_classes(rows, ground, classes):
    """The figure of 106 and 116."""
    check_land(rows, ground)
    if not cells(rows):
        note('area: empty map')
    cm2 = area_where(rows, ground, lambda v: v in classes)
    missing = area_where(rows, ground, without_data)
    m2 = Fraction(cm2, 10_000)
    if m2 - floor(m2) == Fraction(1, 2):
        note('area: exactly half a square metre')
    note('area: some of the classes' if cm2 else 'area: none of the classes')
    note('area: some without data' if missing else 'area: all with data')
    return {'cm2': cm2, 'm2': floor(m2 + Fraction(1, 2)), 'without data': missing}


def trees(rows, ground):                                              # 106
    return area_of_classes(rows, ground, (6, 13))


def single_cropped(rows, ground):                                     # 116
    return area_of_classes(rows, ground, (8, 9))


# ------------------------------------------------ 58

LARGE = 5_000 * 10_000_000_000         # 5,000 square kilometres in square centimetres
USUAL = 8                              # the usual area is the mean of the first eight years


def kharif_sown(maps, ground, season):
    """`season` is the place of the season among the years, from 0. The answer has either
    'percent' (in hundredths) and 'class', or 'reason' (and 'year' for `large`), and always
    four areas in square centimetres. The usual area is given as the sum of its eight years.
    'area sown' and 'usual area, sum of 8 years' are None when there is no common land."""
    refuse_if(len(maps) < USUAL, 'sown, fewer than eight maps')
    refuse_if(not 0 <= season < len(maps), 'sown, no such season')
    for rows in maps:
        check_land(rows, ground)
    outside = [[[v == -1 for v in row] for row in rows] for rows in maps]
    refuse_if(any(o != outside[0] for o in outside), 'sown, not the same pixels outside')

    later = season >= USUAL
    note('sown: the season is a later year' if later else 'sown: the season is one of the eight')
    years = [*range(USUAL), season] if later else [*range(USUAL)]
    inside = [(y, x) for y, x, v in cells(maps[season]) if v != -1]
    common = [(y, x) for y, x in inside if all(1 <= maps[j][y][x] <= 13 for j in years)]
    note('sown: common land of ' + {0: 'no pixel', 1: 'one pixel', 2: 'two pixels'}.get(len(common), 'more pixels'))
    note('sown: all land is common' if len(common) == len(inside) else 'sown: some land is not common')

    def area(pixels):
        return sum(ground[y] for y, _ in pixels)

    areas = {'area sown': None, 'usual area, sum of 8 years': None,
             'common land': area(common), 'all land': area(inside)}
    if not common:
        note('sown: no common land')
        return {'reason': 'no common land', **areas}
    sown = {j: area((y, x) for y, x in common if maps[j][y][x] in (8, 10, 11)) for j in years}
    eight = sum(sown[j] for j in range(USUAL))
    areas['area sown'], areas['usual area, sum of 8 years'] = sown[season], eight
    if LARGE in sown.values():
        note('sown: exactly 5,000 square kilometres')
    for j in years:
        if sown[j] > LARGE:
            note('sown: large, ' + ('the season' if j >= USUAL else 'one of the eight')
                 + (', and never' if eight == 0 else ''))
            return {'reason': 'large', 'year': j, **areas}
    if eight == 0:
        note('sown: never, ' + ('sown in the season' if sown[season] else 'not sown in the season'))
        return {'reason': 'never', **areas}
    percent = 100 * sown[season] / Fraction(eight, USUAL)
    if percent in (0, 75, 85, 100):
        note(f'sown: exactly {percent} percent')
    if percent > 100:
        note('sown: more than 100 percent')
    drought = 2 if percent <= 75 else 1 if percent < 85 else 0
    note(f'sown: class {drought}')
    if (percent * 100).denominator > 1:
        note('sown: percent rounded down')
    return {'percent': floor(percent * 100), 'class': drought, **areas}


# ------------------------------------------------ 7

NUMBERS = {'trees': (30, 55, 70, 77), 'grass': (39, 61, 74, 80), 'shrub': (39, 61, 74, 80),
           'bare': (49, 69, 79, 84), 'crops': (64, 75, 82, 85), 'built-up': (82, 88, 91, 93)}
LABELS = {0: 'water', 1: 'trees', 2: 'grass', 3: 'water', 4: 'crops', 5: 'shrub',      # 3: flooded land
          6: 'built-up', 7: 'bare'}
YEARLY = {1: ('built-up',) * 3, 2: ('water',) * 3, 3: ('water',) * 3, 4: ('water',) * 3,
          5: ('shrub',) * 3, 6: ('trees',) * 3, 7: ('bare',) * 3, 8: ('crops', 'shrub', 'shrub'),
          9: ('shrub', 'crops', 'shrub'), 10: ('crops', 'crops', 'shrub'), 11: ('crops',) * 3,
          12: ('shrub',) * 3, 13: ('trees',) * 3}


def number_for(cover, soil, runs_off):
    if cover is None:
        note('number: no cover')
        return 'no cover'
    if soil == 0:
        group = 3
        note('number: soil without a code')
    elif 1 <= soil <= 4:
        group = soil - 1
    elif 11 <= soil <= 14:
        group = soil - 11
        note('number: high ground water')
    else:
        note('number: no group' + (', on water' if cover == 'water' else ''))
        return 'no group'
    if cover == 'water':
        note('number: water, rain runs off' if runs_off else 'number: water, holds all')
        return 100 if runs_off else 'holds all'
    note(f'number: {cover} on {"ABCD"[group]}')
    return NUMBERS[cover][group]


def number_of_label(label, soil, runs_off):
    """`label` is one of Dynamic World."""
    return number_for(LABELS.get(label), soil, runs_off)


def number_of_class(land, season, soil, runs_off):
    """`land` is a class of the yearly map; season 0 is kharif, 1 rabi, 2 summer."""
    if season not in (0, 1, 2):
        note('number: no season' + ('' if land in YEARLY else ', and no cover'))
        return 'no season'
    return number_for(YEARLY[land][season] if land in YEARLY else None, soil, runs_off)


def numbers_of_units(lands, season, soils, runs_off):
    refuse_if(season not in (0, 1, 2), 'units, no such season')
    refuse_if(len(lands) != len(soils), 'units, lists of different lengths')
    answers = [number_of_class(c, season, s, runs_off) for c, s in zip(lands, soils)]
    return [a if isinstance(a, int) else 0 if a == 'holds all' else -1 for a in answers]


# ------------------------------------------------ 193

PIXEL = 625_000_000                    # 25 m by 25 m in square millimetres


def threshold(lost_at):
    """Section 4 of pipeline D: the middle of the first bin with 99.5 percent of the losses."""
    least, k = min(lost_at), 0
    while True:
        up_to = sum(d < least + 25 * (k + 1) for d in lost_at)
        if Fraction(up_to, len(lost_at)) == Fraction(995, 1000):
            note('density: a bin with exactly 99.5 percent')
        if Fraction(up_to, len(lost_at)) >= Fraction(995, 1000):
            note('density: threshold in the first bin' if k == 0 else 'density: threshold in a later bin')
            if up_to < len(lost_at):
                note('density: a loss beyond the bin of the threshold')
            return least + 25 * k + 12
        k += 1


def class_of(d, n):
    """Section 5 of pipeline D: 1 far from the edge to 30 at the edge."""
    if d >= n:
        note('density: at the threshold' if d == n else 'density: beyond the threshold')
        return 1
    return next(i for i in range(1, 30) if d ** 29 >= n ** (29 - i) * 25 ** i) + 1


def check_deforestation(pixels, years, gap, ahead):
    y1, y2, y3 = years
    refuse_if(not y1 < y2 < y3, 'density, order of the years')
    refuse_if(y3 - y1 > 100, 'density, more than 100 years')
    refuse_if(gap not in (0, 1, 2), 'density, gap')
    refuse_if(not 1 <= ahead <= 100, 'density, ahead')
    refuse_if(not 1 <= len(pixels) <= 16_777_216, 'density, number of pixels')
    for inside, division, states, distances in pixels:
        refuse_if(inside not in (0, 1), 'density, inside')
        if inside:
            refuse_if(not 0 <= division <= 999, 'density, division')
            for s, d in zip(states, distances):
                refuse_if(s not in (-1, 0, 1), 'density, state')
                refuse_if(s == 1 and d < 25, 'density, forest nearer than 25 m')
                refuse_if(s == 1 and d > 100_000, 'density, forest too far')
                refuse_if(s == 0 and d != 0, 'density, distance without forest')


def rate_of(region, table, gap):
    """Lost and counted pixels that give the rate, or None. `table` has them by region."""
    if region in table:
        note('density: rate of the region')
        return table[region]
    by_class = {}
    for (c, _), (lost, counted) in table.items():
        a, b = by_class.get(c, (0, 0))
        by_class[c] = (a + lost, b + counted)
    c = region[0]
    if c in by_class:
        note('density: rate of the class')
        return by_class[c]
    if not by_class:
        note('density: empty table')
        return None
    above = min((k for k in by_class if k > c), default=None)
    below = max((k for k in by_class if k < c), default=None)
    if gap == 0:
        note('density: class without a rate, gap 0')
        return None
    if above is None or below is None:
        note(f'density: gap {gap}, classes on one side only, ' + ('below' if above is None else 'above'))
        return by_class[below if above is None else above]
    if gap == 2:
        note('density: gap 2, the next one up'
             + (', though the one below is nearer' if c - below < above - c else ''))
        return by_class[above]
    if above - c == c - below:
        note('density: gap 1, two equally near')
    else:
        note('density: gap 1, nearest is ' + ('above' if above - c < c - below else 'below'))
    return by_class[above if above - c <= c - below else below]


def density(rate):
    exact = PIXEL * Fraction(*rate)
    if exact.denominator > 1:
        note('density: rounded down')
    return floor(exact)


def deforestation(pixels, years, gap, ahead):
    """A pixel is (inside, division, (s1, s2, s3), (d1, d2, d3)). The answer has four maps,
    or is 'no classes'."""
    check_deforestation(pixels, years, gap, ahead)
    lost_at = [d[0] for inside, _, s, d in pixels if inside and s[0] == 1 and s[2] == 0]
    if not lost_at:
        note('density: no classes')
        return 'no classes'
    n = threshold(lost_at)
    answer = {'threshold': n}
    for stage, end in (('test', 1), ('application', 2)):
        table = {}
        for inside, g, s, d in pixels:
            if inside and s[0] == 1 and s[end] != -1:
                region = class_of(d[0], n), g
                lost, counted = table.get(region, (0, 0))
                table[region] = lost + (s[end] == 0), counted + 1
        fitted, predicted = [], []
        for inside, g, s, d in pixels:
            if not inside:
                note('density: outside')
                fitted.append(-1)
            elif s[0] == 0:
                note('density: fitted, no forest' + (', and the end is not known' if s[end] == -1 else ''))
                fitted.append(0)
            elif s[0] == -1 or s[end] == -1:
                note('density: fitted, not known at the ' + ('start' if s[0] == -1 else 'end'))
                fitted.append(-1)
            else:
                fitted.append(density(table[class_of(d[0], n), g]))
            if not inside or s[end] == -1:
                predicted.append(-1)
            elif s[end] == 0:
                predicted.append(0)
            else:
                rate = rate_of((class_of(d[end], n), g), table, gap)
                predicted.append(-2 if rate is None else density(rate))
        answer[stage] = {'fitted': fitted, 'predicted': predicted}
    return answer


# ------------------------------------------------ 203 and 222

LONGEST = 1_000_000


def distances(rows, marked, square):
    """Whole units rounded down. `square` gives the squared width of a pixel by its row."""
    targets = [(y, x) for y, x, _ in cells(rows) if marked(y, x)]
    if not targets:
        note('distance: nothing marked')
        return [[-1] * len(row) for row in rows]
    answer = []
    for y, row in enumerate(rows):
        answer.append([])
        for x in range(len(row)):
            near = [(y - b) ** 2 + (x - a) ** 2 for b, a in targets] if len(targets) > 1 \
                else [(y - targets[0][0]) ** 2 + (x - targets[0][1]) ** 2]
            least = square[y] * min(near)
            root = isqrt(least)
            note('distance: 0' if least == 0 else 'distance: whole' if root * root == least
                 else 'distance: rounded down')
            if len(near) > 1 and near.count(min(near)) > 1:
                note('distance: two targets equally near')
            answer[-1].append(root)
    return answer


def distance_to_value(rows, value, no_data, width):                   # 203
    """`no_data` is None when no value stands for no data."""
    check_shape(rows, LONGEST, 'distance')
    refuse_if(width < 1, 'distance, width below 1')
    refuse_if(width > 1_000_000, 'distance, width too large')
    if no_data is not None and no_data == value:
        note('distance: the target is also the value for no data')
    elif no_data is not None and any(v == no_data for _, _, v in cells(rows)):
        note('distance: a pixel without data')
    return distances(rows, lambda y, x: rows[y][x] == value and value != no_data,
                     [width * width] * len(rows))


def usual_class(votes, tie):
    """`votes` are the values of the three years in their order; None when no class holds."""
    votes = [v for v in votes if 1 <= v <= 13]
    note(f'settlements: {len(votes)} votes')
    if not votes:
        return None
    first, *others = Counter(votes).most_common()
    if first[1] > 1 or not others:
        return first[0]
    note(f'settlements: tie of {len(votes)}, {tie}')
    return {'lowest': min(votes), 'latest': votes[-1], 'none': None}[tie]


def distance_to_feature(feature, maps, ground, tie='lowest'):         # 222
    """`feature` is roads, drainage or settlements; `maps` has one map, or those of three years."""
    if feature == 'settlements':
        refuse_if(len(maps) != 3, 'distance, not three years')
    for rows in maps:
        check_shape(rows, LONGEST, 'distance')
    refuse_if(any(len(m) != len(maps[0]) for m in maps), 'distance, maps with other numbers of rows')
    refuse_if(any([len(r) for r in m] != [len(r) for r in maps[0]] for m in maps),
              'distance, maps with other numbers of columns')
    check_ground(maps[0], ground, 'distance')
    is_marked = {'roads': lambda v: v[0] == 1, 'drainage': lambda v: 3 <= v[0] <= 7,
                 'settlements': lambda v: usual_class(v, tie) == 1}[feature]
    marked = [[is_marked([m[y][x] for m in maps]) for x in range(len(row))]
              for y, row in enumerate(maps[0])]
    for v in {r for row in maps[0] for r in row} if feature == 'drainage' else ():
        if v in (2, 3, 7, 8):
            note(f'drainage: order {v}')
    note(feature)
    return distances(maps[0], lambda y, x: marked[y][x], [100 * g for g in ground])


# ------------------------------------------------ 121

NO_INDEX = -1_000_000_000_000
LOWEST, HIGHEST = -100_000, 1_000_000  # heights in centimetres; any other number is no height


def standardised(heights, zone, ring, only_zone):
    inner, outer = ring

    def height(y, x):
        return LOWEST <= heights[y][x] <= HIGHEST

    places = [(y, x) for y, x, _ in cells(heights)]
    counts = [p for p in places if height(*p) and (zone[p[0]][p[1]] == 1 or not only_zone)]
    positions = {}
    for y, x in places:
        if zone[y][x] != 1:
            note('index: outside the zone')
        elif not height(y, x):
            note('index: without a height')
        else:
            on_ring = [heights[b][a] for b, a in counts
                       if inner ** 2 < (y - b) ** 2 + (x - a) ** 2 <= outer ** 2]
            if not on_ring:
                note('index: no height on the ring')
                continue
            exact = 10_000 * (heights[y][x] - Fraction(sum(on_ring), len(on_ring)))
            if exact - floor(exact) == Fraction(1, 2):
                note('index: position with exactly a half')
            positions[y, x] = floor(exact + Fraction(1, 2))
    answer = [[NO_INDEX] * len(row) for row in heights]
    if not positions:
        note('index: no position at all')
        return answer
    n = len(positions)
    mean = Fraction(sum(positions.values()), n)
    variance = sum((t - mean) ** 2 for t in positions.values()) / n
    if variance == 0:
        note('index: one position only' if n == 1 else 'index: all positions equal')
        return answer
    for (y, x), t in positions.items():
        # In thousandths: 500 and a signed root, whose square is `squared`.
        squared = (100_000 * (t - mean)) ** 2 / variance
        root = isqrt(floor(squared))
        whole = root * root == squared
        if whole:
            note('index: whole thousandths')
        if t < mean:
            root = -root if whole else -root - 1
        note('index: ' + ('below' if t < mean else 'above' if t > mean else 'at') + ' the mean')
        answer[y][x] = root + 500
    return answer


def index_of_position(heights, zone, sizes, small, large, only_zone=True):
    """`sizes` has the width and the height of the pixels of each row. A ring is (inner,
    outer): the pixels at a distance above inner and up to outer. One map for each ring, in
    thousandths."""
    check_shape(heights, float('inf'), 'index')
    refuse_if([len(r) for r in heights] != [len(r) for r in zone], 'index, maps of different shapes')
    refuse_if(len(sizes) != len(heights), 'index, number of sizes')
    refuse_if(any(w <= 0 for w, _ in sizes), 'index, width of 0 or less')
    refuse_if(any(h <= 0 for _, h in sizes), 'index, height of 0 or less')
    note('index: rings see only the zone' if only_zone else 'index: rings see all')
    return [standardised(heights, zone, ring, only_zone) for ring in (small, large)]
