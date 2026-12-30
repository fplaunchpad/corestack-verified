"""Whole chains from the images to the figure, part 2: a plain program for sections 1 to 4 of experiments/coverage/images/rule_10.md.

    answer(question)    the answer, or {'refused': name}

README.md gives the form of a question and of its answer. There are four questions: `trees` (section 2), `crop`
(section 3), and `slope` and `label` (section 4). Every number is a whole number or an exact fraction, and only an
answer is rounded, but for the two indices of `label`. The cosine is kept between two bounds, which are made closer
until they decide.
"""
import re
import sys
from fractions import Fraction
from math import floor

LAST_DAY, LAST_TIME = 84_005, 10**13
DAY, MINUTE = 86_400_000, 60_000
HALF_DAY = DAY // 2
MILLION, BILLION = 10**6, 10**9
WEATHER, LEAF = 10**18, 10**9
NAMES = ['MSAVI', 'NDMI', 'NDVI', 'NDWI', 'SAVI', 'NDBI', 'NDIIB7', 'Albedo', 'LST',
         'Rainf_tavg', 'RootMoist_inst', 'SoilMoi0_10cm_inst', 'CanopInt_inst', 'AvgSurfT_inst', 'Qair_f_inst', 'Wind_f_inst', 'Psurf_f_inst', 'SoilTMP0_10cm_inst',
         'Qsb_acc', 'Swnet_tavg', 'Lwnet_tavg', 'Qg_tavg', 'Qh_tavg', 'Qle_tavg', 'SWdown_f_tavg', 'Tair_f_inst']


# A number that is used, and one that is not. `is_plain` looks at the points of the second kind.
USED, PLAIN = r'-?[0-9]+(?:\.[0-9]+)?', r'[0-9.]+'
ROOT = re.compile(rf'1\) root ({PLAIN}) ({PLAIN}) (-?{PLAIN}) \(({PLAIN})\)( \*)?')
LINE = re.compile(rf'( *)([1-9][0-9]*)\) ([^ ]+) (<=|>) ({USED}) ({PLAIN}) ({PLAIN}) (-?{PLAIN})( \*)?')
sys.set_int_max_str_digits(0)                            # the number of a node doubles with each step down


class Refused(Exception):
    """The question is refused. The text is the name."""


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def outside(v, low, high):
    return not low <= v <= high


def nearest(v):
    return floor(v + Fraction(1, 2))


# ------------------------------------------------ days and windows (rule 1, sections 1 and 2)

def is_long(year):
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)


def first_day(year, month):
    """The first day of a month. Month 13 is January of the next year, and so on."""
    year, month = year + (month - 1) // 12, (month - 1) % 12
    lengths = [31, 29 if is_long(year) else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    return sum(366 if is_long(y) else 365 for y in range(1970, year)) + sum(lengths[:month])


def year_of(day):
    year = 1970
    while first_day(year + 1, 1) <= day:
        year += 1
    return year


def windows_of(way):
    """The windows, or a refusal with Window or Size. Zone stands between the two, so a list with a
    wrong number comes back as None."""
    how = way['way']
    if how == 'one':
        start, end = way['from'], way['to']
        refuse_if(outside(start, 0, LAST_DAY) or outside(end, 0, LAST_DAY) or end < start, 'Window')
        return [(start, end)]
    if how == 'year':
        refuse_if(outside(way['y'], 1970, 2199), 'Window')
        found = [(first_day(way['y'], 7), first_day(way['y'] + 1, 7))]
        refuse_if(found[0][1] > LAST_DAY, 'Window')
        return found
    if how == 'months':
        y, m, n = way['y'], way['m'], way['n']
        refuse_if(outside(y, 1970, 2199) or outside(m, 1, 12), 'Window')
        refuse_if(n > 0 and (n > 12 * 230 or first_day(y, m + n) > LAST_DAY), 'Window')
        return [(first_day(y, m + k), first_day(y, m + k + 1)) for k in range(n)] if 1 <= n <= 1_000 else None
    if how == 'steps':
        A, B, S, L, end = (way[name] for name in ('A', 'B', 'S', 'L', 'end'))
        refuse_if(outside(A, 0, LAST_DAY) or outside(B, 0, LAST_DAY) or B < A or outside(S, 1, 366) or outside(L, 1, 366), 'Window')
        starts = range(A, B + 1, S)
        if end == 'cut':
            found = [(start, min(start + L, B)) for start in starts]
        elif end == 'whole':
            found = [(start, start + L) for start in starts]
        elif end == 'fit':
            found = [(start, start + L) for start in starts if start + L <= B]
        else:
            raise ValueError('no such end')
        refuse_if(any(stop > LAST_DAY for _, stop in found), 'Window')
        return found if len(starts) <= 1_000 else None
    raise ValueError('no such windows')


def is_in(time, window, zone):
    return window[0] * DAY - zone * MINUTE <= time < window[1] * DAY - zone * MINUTE


# ------------------------------------------------ the value of one image (section 2)

def number(v):
    """A whole number as it is, and a decimal [N, e] as the fraction N / 2^e."""
    return Fraction(v[0], 2**v[1]) if type(v) is list else Fraction(v)


def is_wrong_number(v):
    N, e = v if type(v) is list else (v, 0)
    return outside(e, 0, 149) or N is not None and outside(N, -10**16, 10**16)


def is_wrong_line(line):
    _, m, c, d = line
    return outside(m, 1, 10**9) or outside(c, -10**12, 10**12) or outside(d, 1, 10**9)


def is_wrong_limit(limits):
    if limits is None:
        return False
    lo, hi, under = limits
    return outside(lo, -10**12, 10**12) or outside(hi, -10**12, 10**12) or outside(under, 1, 10**9) or lo > hi


def band(x, lines, limits):
    """The value of a band as an exact fraction, or None."""
    if x is None or type(x) is list and x[0] is None:
        return None
    y = number(x)
    for way, m, c, d in lines:
        y = (m * y + c) / d if way == 'forth' else (d * y - c) / m
    if limits is not None:
        lo, hi, under = limits
        if y < Fraction(lo, under) or y > Fraction(hi, under):
            return None
    return y


def bands(image, sensors):
    """p and q of an image. Both are missing in an image that is not clear."""
    _, which, qualities, p, q = image
    sensor = sensors[which - 1]
    if any(quality is None or quality & mask for quality, mask in zip(qualities, sensor['masks'])):
        return None, None
    return band(p, sensor['p'], sensor['limits']), band(q, sensor['q'], sensor['limits'])


def index(p, q, below, zero):
    if p is None or q is None:
        return None
    if below == 'none' and (p < 0 or q < 0):
        return None
    if p + q == 0:
        return Fraction(0) if zero == 'zero' else None
    return (p - q) / (p + q)


# ------------------------------------------------ stored trees (rule 8, section 3)

def is_wrong_node(node, own, count):
    if len(node) == 1:
        return outside(node[0], -LEAF, LEAF)
    feature, limit, first, second = node
    return outside(feature, 0, 25) or outside(limit, -WEATHER, WEATHER) or any(outside(to, own + 1, count - 1) for to in (first, second))


def is_wrong_tree(tree):
    if tree is None or outside(len(tree), 1, 100_000) or any(is_wrong_node(node, own, len(tree)) for own, node in enumerate(tree)):
        return True
    named = [to for node in tree if len(node) == 4 for to in node[2:]]
    return sorted(named) != list(range(1, len(tree)))    # each node but node 0 once


def is_plain(word):
    return word.count('.') <= 1 and word.strip('-') != '.'


def scaled(word, places):
    """The decimal number in units of its last allowed place, or None when it has more places."""
    whole, _, rest = word.partition('.')
    return None if len(rest) > places or not re.fullmatch(USED, word) else int(whole + rest.ljust(places, '0'))


def nodes_of(text, names):
    """The list of nodes that a text says, in the order of its lines, or None when the form is another one.

    `waiting` holds the lines that have to come, the next one last: the number of the node, its steps
    from the root, and its parent in the list. A split has the name and the limit of its first child
    until its second child is read."""
    if not text.endswith('\n'):
        return None
    lines = text[:-1].split('\n')
    waiting, nodes = [(1, 0, None)], []
    for line in lines:
        if not waiting:
            return None
        k, steps, parent = waiting.pop()
        found = (ROOT if k == 1 else LINE).fullmatch(line)
        if not found:
            return None
        if k == 1:
            *unused, value, inside, star = found.groups()
            unused.append(inside)
        else:
            blanks, number, name, sign, limit, *unused, value, star = found.groups()
            if len(blanks) != 2 * steps or number != str(k) or name not in names or sign != ('>' if k % 2 else '<='):
                return None
            if k % 2 == 0:
                nodes[parent] = [name, limit, len(nodes)]
            elif nodes[parent][:2] != [name, limit]:
                return None
            else:
                limit = scaled(limit, 9)
                if limit is None:
                    return None
                nodes[parent] = [names.index(name), limit, nodes[parent][2], len(nodes)]
        if not all(map(is_plain, [*unused, value])):
            return None
        if star:
            leaf = scaled(value, 6)
            if leaf is None:
                return None
            nodes.append([leaf])
        else:
            waiting += [(2 * k + 1, steps + 1, len(nodes)), (2 * k, steps + 1, len(nodes))]
            nodes.append(None)
    return None if waiting else nodes


def ratio(u, v):
    return Fraction(u - v, u + v) if u + v else Fraction(0)


def features_of(pixel, quantities):
    """The features 1 to 25. Feature 0 has a root and is None here."""
    b1, b2, b3, b4, b5, b6, b7, t = pixel
    return [None, ratio(b5, b6), ratio(b5, b4), ratio(b3, b5), Fraction(3 * (b5 - b4), 2 * (b5 + b4) + 1), ratio(b6, b5), ratio(b5, b7),
            Fraction(356 * b1 + 130 * b2 + 373 * b3 + 85 * b4 + 72 * b5 - 18, 1_016), Fraction(341_802 * t, 10**8) + 149, *(each / BILLION for each in quantities)]


def is_at_most(feature, limit, features, pixel):
    limit = Fraction(limit, BILLION)
    if feature:
        return features[feature] <= limit
    b4, b5 = pixel[3], pixel[4]
    s = 2 * b5 + 1 - 2 * limit
    return s <= 0 or s * s <= (2 * b5 - 1)**2 + 8 * b4


def number_of_tree(tree, features, pixel):
    at = 0
    while len(tree[at]) == 4:
        feature, limit, first, second = tree[at]
        at = first if is_at_most(feature, limit, features, pixel) else second
    return tree[at][0]


# ------------------------------------------------ evapotranspiration of a month (section 2)

def mean(values):
    """The mean of the numbers that are there, or None."""
    there = [v for v in values if v is not None]
    return Fraction(sum(there), len(there)) if there else None


def at_the_pixel(corners, right, up, short):
    u, w = Fraction(right, BILLION), Fraction(up, BILLION)
    top = under = Fraction(0)
    for corner, weight in zip(corners, ((1 - u) * (1 - w), u * (1 - w), (1 - u) * w, u * w)):
        if weight == 0:
            continue
        if corner is not None:
            top += weight * corner
            under += weight
        elif short == 'none':
            return None
    return top / under if under else None


def value_of_scene(time, pixel, weather, place, trees, short):
    """The mean of the trees in millionths, before the scale, or None."""
    if None in pixel:
        return None
    of_the_day = [quantities for t, quantities in weather if time - HALF_DAY <= t < time + HALF_DAY]
    if not of_the_day:
        return None
    quantities = []
    for k in range(17):
        corners = [mean([mean(numbers) for numbers in zip(*(each[k][corner] for each in of_the_day))]) for corner in range(4)]
        quantities.append(at_the_pixel(corners, *place, short))
    if None in quantities:
        return None
    features = features_of(pixel, quantities)
    return Fraction(sum(number_of_tree(tree, features, pixel) for tree in trees), len(trees))


def month_of_trees(windows, scenes, weather, side, place, trees, short, a, b):
    if short not in ('none', 'leave') or any(len(pixel) != 8 for _, pixel in scenes) or any(len(quantities) != 17 or any(len(corners) != 4 for corners in quantities) for _, quantities in weather) \
            or any(type(tree) is list and any(len(node) not in (1, 4) for node in tree) for tree in trees):
        raise ValueError('no question')
    list_of_windows = windows_of(windows)
    refuse_if(list_of_windows is None or len(scenes) > 400 or len(weather) > 5_000 or outside(side, 1, 4), 'Size')
    if any(len(corner) != side * side for _, quantities in weather for corners in quantities for corner in corners):
        raise ValueError('no question')
    refuse_if(any(v is not None and outside(v, 0, 65_535) for _, pixel in scenes for v in pixel), 'Scene')
    times = [t for t, _ in weather]
    refuse_if(any(outside(t, 0, LAST_TIME) for t in [t for t, _ in scenes] + times) or any(t >= after for t, after in zip(times, times[1:])), 'Time')
    refuse_if(any(v is not None and outside(v, -WEATHER, WEATHER) for _, quantities in weather for corners in quantities for corner in corners for v in corner), 'Weather')
    refuse_if(any(outside(v, 0, BILLION) for v in place), 'Place')
    refuse_if(outside(len(trees), 1, 1_000), 'Tree')
    trees = [nodes_of(tree, NAMES) if type(tree) is str else tree for tree in trees]
    refuse_if(any(map(is_wrong_tree, trees)), 'Tree')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**9), 'Scale')
    values = [(time, value_of_scene(time, pixel, weather, place, trees, short)) for time, pixel in scenes]
    found = []
    for window in list_of_windows:
        inside = [v for time, v in values if is_in(time, window, 0)]
        there = [v for v in inside if v is not None]
        found.append([nearest(sum(there) / len(there) * a / b) if there else None, 0 if there else 2 if inside else 1, len(inside), len(there)])
    return {'windows': found}


# ------------------------------------------------ the kind of crop (section 3)

def median(values):
    values = sorted(values)
    return Fraction(values[(len(values) - 1) // 2] + values[len(values) // 2]) / 2


def line_through(pairs):
    """Slope and offset by least squares, or None."""
    n, X, Y = len(pairs), sum(x for x, _ in pairs), sum(y for _, y in pairs)
    E = n * sum(x * x for x, _ in pairs) - X * X
    if E == 0:
        return None
    slope = (n * sum(x * y for x, y in pairs) - X * Y) / Fraction(E)
    return slope, (Y - slope * X) / n


def mark_of(g):
    return 8 if g == 0 else 5 if g == 1 else 2 if g >= 2 else 10


def filled(dates, series, reach, single):
    """For each date the value and the way, or None and the reason (rule 2, `line`)."""
    known = [(t, v) for t, v in zip(dates, series) if v is not None]
    found = []
    for t, v in zip(dates, series):
        before = [each for each in known if t - reach <= each[0] < t]
        after = [each for each in known if t < each[0] <= t + reach]
        if v is not None:
            found.append((v, 0))
        elif before and after:
            (t1, v1), (t2, v2) = before[-1], after[0]
            found.append((v1 + (v2 - v1) * (t - t1) / (t2 - t1), 1))
        elif not before and not after:
            found.append((None, 4))
        elif single == 'none':
            found.append((None, 5))
        else:
            found.append((before[-1][1], 2) if before else (after[0][1], 3))
    return found


def crop(A, B, S, L, end, sensors, images, below, zero, modis, before, after, quality, fit_to, pairs, mark, reach, single, centres, leave, least, a, b, c, d):
    if end not in ('whole', 'cut') or below not in ('none', 'use') or zero not in ('none', 'zero') or quality not in ('median', 'worst') or single not in ('copy', 'none') \
            or any(line[0] not in ('forth', 'back') for sensor in sensors for line in sensor['p'] + sensor['q']):
        raise ValueError('no question')
    refuse_if(outside(A, 0, LAST_DAY) or outside(B, 0, LAST_DAY) or B < A or outside(S, 1, 366) or outside(L, 1, 366) or outside(before, 0, 366) or outside(after, 0, 366), 'Dates')
    dates = range(A, B + 1, S)
    refuse_if(len(dates) > 400 or len(modis) > 10_000 or len(centres) > 1_000 or len(leave) > 256, 'Size')
    refuse_if(outside(len(sensors), 1, 8) or len(images) > 10_000 or any(len(sensor['masks']) > 4 or len(sensor['p']) > 3 or len(sensor['q']) > 3 for sensor in sensors), 'Size')
    refuse_if(any(outside(m, 0, 65_535) for sensor in sensors for m in sensor['masks']) or any(is_wrong_line(line) for sensor in sensors for line in sensor['p'] + sensor['q'])
              or any(is_wrong_limit(sensor['limits']) for sensor in sensors) or any(outside(image[1], 1, len(sensors)) for image in images), 'Sensor')
    if any(len(image[2]) != len(sensors[image[1] - 1]['masks']) for image in images) or any(len(numbers) != len(dates) for _, numbers in centres):
        raise ValueError('no question')
    refuse_if(any(outside(image[0], 0, LAST_TIME) for image in images), 'Time')
    refuse_if(any(v is not None and outside(v, 0, 65_535) for image in images for v in image[2]), 'Quality')
    refuse_if(any(is_wrong_number(image[3]) or is_wrong_number(image[4]) for image in images), 'Value')
    refuse_if(any(outside(time, 0, LAST_TIME) for time, _, _ in modis), 'Time')
    refuse_if(any(v is not None and outside(v, -10**9, 10**9) for _, v, _ in modis) or any(is_wrong_number(v) for _, numbers in centres for v in numbers), 'Value')
    refuse_if(any(g is not None and outside(g, 0, 3) for _, _, g in modis) or outside(fit_to, 0, 3), 'Quality')
    refuse_if(any(outside(v, 0, 255) for v in [kind for kind, _ in centres] + leave), 'Class')
    refuse_if(outside(mark, 0, 10), 'Mark')
    refuse_if(outside(reach, 0, 400), 'Reach')
    refuse_if(outside(pairs, 2, 400) or outside(least, 1, len(dates)), 'Least')
    refuse_if(any(outside(v, 1, 10**9) for v in (a, b, c, d)), 'Scale')

    values = [(image[0], index(*bands(image, sensors), below, zero)) for image in images]
    own, others, qualities = [], [], []
    for date in dates:
        those = [v for time, v in values if v is not None and is_in(time, (date, min(date + L, B) if end == 'cut' else date + L), 0)]
        own.append(median(those) if those else None)
        near = [image for image in modis if is_in(image[0], (date - before, date + after), 0)]
        there, marks = [v for _, v, _ in near if v is not None], [g for _, _, g in near if g is not None]
        others.append(median(there) if there else None)
        qualities.append(3 if not marks else max(marks) if quality == 'worst' else median(marks))
    of_the_line = [(x, y) for x, y, g in zip(others, own, qualities) if x is not None and y is not None and g <= fit_to]
    line = line_through(of_the_line) if len(of_the_line) >= pairs else None
    series, ways = [], []
    for x, y, g in zip(others, own, qualities):
        if y is not None:
            each = y, 0, 10
        elif x is None:
            each = None, 2, None
        elif line is None:
            each = None, 3, None
        else:
            each = line[0] * x + line[1], 1, mark_of(g)
        series.append(each[0] if each[2] is not None and each[2] >= mark else None)
        ways.append(each[1:])
    whole = filled(dates, series, reach, single)

    in_use = [i for i, (v, _) in enumerate(whole) if v is not None]
    distances = []
    for place, (kind, numbers) in enumerate(centres, 1):
        numbers = [None if v is None or type(v) is list and v[0] is None else number(v) for v in numbers]
        if kind not in leave and all(numbers[i] is not None for i in in_use):
            distances.append((sum((whole[i][0] - numbers[i])**2 for i in in_use), place, kind))
    if len(in_use) < least or not distances:
        chosen = [None, 1 if len(in_use) < least else 2, None, None, None, None, len(in_use)]
    else:
        D, place, kind = min(distances)
        rest = [each for each in distances if each[2] != kind]
        chosen = [kind, 0, place, nearest(D * c / d), *((min(rest)[2], nearest(min(rest)[0] * c / d)) if rest else (None, None)), len(in_use)]
    return {'class': chosen, 'dates': [[None if v is None else nearest(v * a / b), *way, how] for (v, how), way in zip(whole, ways)]}


# ------------------------------------------------ the slope and the label (section 4)

def pi_between(p):
    """pi between two whole numbers of units of 2^-p, by 16 arctan(1/5) - 4 arctan(1/239)."""
    def arctan(n):
        one = total = (1 << p) // n
        k = 1
        while one:
            one //= n * n
            total += (-1)**k * (one // (2 * k + 1))
            k += 1
        return total, 2 * k + 2
    (one, wrong), (other, wrong_too) = arctan(5), arctan(239)
    return 16 * one - 4 * other - 16 * wrong - 4 * wrong_too, 16 * one - 4 * other + 16 * wrong + 4 * wrong_too


def cos_between(n, d, p):
    """The cosine of n / d degrees, from 0 to 60, between two whole numbers of units of 2^-p."""
    one, bounds = 1 << p, []
    low, high = pi_between(p)
    for x in ((n * high) // (180 * d) + 1, (n * low) // (180 * d)):
        square = x * x >> p
        term = total = one
        k = 0
        while term:
            term = term * square // ((k + 1) * (k + 2)) >> p
            k += 2
            total += -term if k % 4 else term
        bounds.append((total, 2 * k + 8))
    return bounds[0][0] - bounds[0][1], bounds[1][0] + bounds[1][1]


def steepness(heights, per, edge, row, degree, top, under, within=None):
    """`steep` and its reason. The bounds of the cosine are made closer until they decide. With `within` a slope is
    not decided when x² / K is nearer to cos² than 10^-within, for a test of what follows from that."""
    refuse_if(any(h is not None and outside(h, -1_000, 10_000) for h in heights), 'Height')
    refuse_if(outside(per, 1, MILLION) or outside(degree, 1, 112_000_000), 'Grid')
    refuse_if(outside(edge, -59, 60) or outside(row, 0, (edge + 60) * per - 1), 'Latitude')
    refuse_if(outside(top, 1, BILLION) or outside(under, 1, BILLION), 'Limit')
    if None in heights:
        return None, 1
    _, west, east, south, north = heights
    x, y = east - west, north - south
    s = Fraction(2 * degree, 1_000 * per)
    K = Fraction(top, under) * s * s - y * y           # x² ≥ c · K is asked, with c = cos² of the latitude
    if K <= 0:
        return 1, 0
    if x == 0:
        return 0, 0
    n, d = abs(2 * per * edge - 2 * row - 1), 2 * per  # the centre of the cell is n / d degrees from the equator
    limit, p = x * x / K, 64
    if within is not None:
        p = 4 * within + 64
        low, high = (Fraction(bound * bound, 1 << 2 * p) for bound in cos_between(n, d, p))
        if low - Fraction(1, 10**within) < limit < high + Fraction(1, 10**within):
            return None, 5
    while True:                                        # c is no fraction, so this ends
        low, high = cos_between(n, d, p)
        if Fraction(high * high, 1 << 2 * p) <= limit:
            return 1, 0
        if Fraction(low * low, 1 << 2 * p) > limit:
            return 0, 0
        p *= 2


def slope(heights, **more):
    if len(heights) != 5:
        raise ValueError('no question')
    steep, reason = steepness(heights, **more)
    return {'steep': steep, 'reason': reason}


def difference(p, q):
    """Section 6 of rule 1 with `both` = `zero`, in millionths."""
    if p is None or q is None or p < 0 or q < 0:
        return None
    return nearest(Fraction(MILLION * (p - q), p + q)) if p + q else 0


def follow(start, steep, green):
    """The label after the three steps, the last that acted, and the state and distance of each."""
    now, last, steps = start, 0, []
    for number_of_step, (among, figure, holds, limit, to) in enumerate(((5, steep, lambda v: v == 1, 1, 6), (5, green, lambda v: v < 150_000, 150_000, 7), (6, green, lambda v: v < 300_000, 300_000, 7)), 1):
        state = 5 if now is None else 0 if now != among else 3 if figure is None else 2 if holds(figure) else 1
        if state == 2:
            now, last = to, number_of_step
        steps.append([state, figure - limit if state in (1, 2) else None])
    return now, last, steps


def follow_both(start, green):
    """The same when the slope is not decided, and the reason of the label. What differs between the two ways is missing."""
    def same(one, other):
        return one if one == other else None
    (now, last, steps), (now_2, last_2, steps_2) = follow(start, 1, green), follow(start, 0, green)
    return same(now, now_2), same(last, last_2), [[same(*pair) for pair in zip(*each)] for each in zip(steps, steps_2)], 0 if now == now_2 else 5


def label(heights, per, edge, row, degree, top, under, start, y, zone, cloud, scenes, within=None):
    if len(heights) != 5:
        raise ValueError('no question')
    steep, reason = steepness(heights, per, edge, row, degree, top, under, within)
    refuse_if(start is not None and outside(start, 0, 255), 'Label')
    refuse_if(outside(y, 1970, 2199), 'Year')
    refuse_if(outside(zone, -720, 840), 'Zone')
    refuse_if(len(scenes) > 10_000, 'Size')
    refuse_if(any(outside(scene[0], 0, LAST_TIME) for scene in scenes), 'Time')
    refuse_if(outside(cloud, 0, 10**8) or any(v is not None and outside(v, low, high) for scene in scenes for v, low, high in zip(scene[1:], (0, 0, *[-10**9] * 3), (10**8, 65_535, *[10**9] * 3))), 'Value')
    year = first_day(y, 7), first_day(y + 1, 7) - 1       # 30 June is not in it
    seen = [bands_of_scene for time, share, qa, *bands_of_scene in scenes if is_in(time, year, zone) and share is not None and share < cloud and qa is not None and not qa & 3_072]
    wet, green = (max((v for v in found if v is not None), default=None) for found in ([difference(b3, b8) for b3, _, b8 in seen], [difference(b8, b4) for _, b4, b8 in seen]))
    now, last, steps, why = follow_both(start, green) if reason == 5 else (*follow(start, steep, green), 0)
    return {'steep': steep, 'reason': reason, 'wet': wet, 'green': green, 'label': now, 'label_reason': why, 'last': last, 'steps': steps}


QUESTIONS = {'trees': month_of_trees, 'crop': crop, 'slope': slope, 'label': label}


def answer(question):
    arguments = dict(question)
    asked = QUESTIONS.get(arguments.pop('question'))
    if asked is None:
        raise ValueError('no such question')
    try:
        return asked(**arguments)
    except Refused as why:
        return {'refused': str(why)}
