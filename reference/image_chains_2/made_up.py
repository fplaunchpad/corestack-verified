"""Made-up questions for sections 1 to 4 of rule_10.md, their answers worked out in another way, and what each question can find.

    made_up.py [SEED [COUNT [KIND]]] [--write | --cases]

KIND is `trees`, `crop`, `slope` or `label`, or with one fault each `refused trees`, `refused crop` or `refused slope`;
`ends of trees`, `ends of crop` or `ends of label` with numbers at the ends of their ranges, `large` with a few long lists,
and `starts` or `not decided` for the steps of a label. Without it all are made. A case of a question is a *slip*: a fault that changes the answer of this question. This file
works out the answer once by the rule and once with each slip. It ends with an error when a slip is found by fewer than
20 of 2,000 questions, when a refusal stands beside the next too seldom, or when image_chains_2.py gives another answer.
README.md gives the form of a question.
"""
import json
import math
import random
import struct
import sys
from collections import Counter
from datetime import date
from decimal import Decimal, localcontext

DAY, MINUTE, LAST_DAY, LAST_TIME = 86_400_000, 60_000, 84_005, 10**13
HALF_DAY = DAY // 2
EPOCH = date(1970, 1, 1).toordinal()
E9, E6 = 10**9, 10**6
SLIP = [None]


def slip(name):
    """Whether this fault is to be made."""
    return SLIP[0] == name


# ================================================ the second way
# A fraction is a pair of whole numbers (top, bottom) with bottom > 0. It is not brought to its lowest terms.

def pair(top, bottom):
    return (top, bottom) if bottom > 0 else (-top, -bottom)


def less(v, w):
    return v[0] * w[1] < w[0] * v[1]


def same(v, w):
    return v[0] * w[1] == w[0] * v[1]


def rounded(v, a, b):
    """nearest(v · a / b)"""
    top, bottom = v[0] * a, v[1] * b
    if slip('a half goes down'):
        return -((bottom - 2 * top) // (2 * bottom))
    if slip('a half goes away from 0') and top < 0:
        return -((2 * -top + bottom) // (2 * bottom))
    if slip('cut off and not rounded'):
        return top // bottom
    return (2 * top + bottom) // (2 * bottom)


def in_steps(v, a, b=1):
    """v, rounded to a whole number of b / a"""
    return (2 * v[0] * a + v[1] * b) // (2 * v[1] * b) * b, a


def total(values):
    top, bottom = 0, 1
    for t, u in values:
        top, bottom = top * u + t * bottom, bottom * u
    return top, bottom


def mean_of_two(s, t):
    return s[0] * t[1] + t[0] * s[1], 2 * s[1] * t[1]


def day_of(year, month):
    return date(year + (month - 1) // 12, (month - 1) % 12 + 1, 1).toordinal() - EPOCH


def year_of(day):
    return date.fromordinal(day + EPOCH).year


def windows_of(way):
    if way['way'] == 'one':
        return [(way['from'], way['to'])]
    if way['way'] == 'year':
        return [(day_of(way['y'], 7), day_of(way['y'] + 1, 7))]
    if way['way'] == 'months':
        starts = [day_of(way['y'], way['m'] + k) for k in range(way['n'] + 1)]
        return list(zip(starts, starts[1:]))
    found, start, end = [], way['A'], way['end']
    if slip('`whole` for `cut`') and end == 'cut':
        end = 'whole'
    if slip('`cut` for `fit`') and end == 'fit':
        end = 'cut'
    while start <= way['B']:
        stop = start + way['L']
        if end == 'cut' and stop > way['B']:
            stop = way['B']
        if end != 'fit' or stop <= way['B']:
            found.append((start, stop))
        start += way['S']
    return found


def holds(window, time, zone):
    if slip('no zone'):
        zone = 0
    if slip('the zone the other way'):
        zone = -zone
    if slip('a window without its first moment'):
        time -= 1
    if slip('a window with the first moment of its end') and time + zone * MINUTE == window[1] * DAY:
        return True
    return window[0] <= (time + zone * MINUTE) // DAY < window[1]


def bits(v):
    return {k for k in range(16) if v // 2**k % 2}


def value(x, lines, limits):
    if x is None or type(x) is list and x[0] is None:
        return (0, 1) if slip('a missing band is 0') else None
    v = (x[0], 1 if slip('a decimal without its e') else 2**x[1]) if type(x) is list else (x, 1)
    if slip('the lines in the other order'):
        lines = lines[::-1]
    if slip('no line'):
        lines = []
    steps = [v]
    for way, m, c, d in lines:
        if slip('`forth` for `back`'):
            way = 'forth'
        elif slip('`back` for `forth`'):
            way = 'back'
        top, bottom = v
        v = pair(m * top + c * bottom, d * bottom) if way == 'forth' else pair(d * top - c * bottom, m * bottom)
        if slip('millionths after each line'):
            v = in_steps(v, 10**6)
        steps.append(v)
    if limits is not None and not slip('no limits'):
        lo, hi, under = limits
        if slip('a limit without its `under`'):
            under = 1
        looked_at = steps[0] if slip('the limits before the lines') else steps[-2] if slip('the limits before the last line') and len(steps) > 1 else v
        low, high = less(looked_at, (lo, under)), less((hi, under), looked_at)
        if slip('a value at a limit is outside'):
            low, high = low or same(looked_at, (lo, under)), high or same(looked_at, (hi, under))
        if low or high:
            return (lo if low else hi, under) if slip('a value outside is put at the limit') else None
    if slip('a band is rounded to a whole number'):
        v = in_steps(v, 1)
    if slip('a band is rounded to millionths'):
        v = in_steps(v, 10**6)
    return v


def bands(image, sensors):
    """p, q, and whether the image is clear"""
    _, which, qualities, p, q = image
    own, after = sensors[which - 1], sensors[which % len(sensors)]
    masks = after['masks'] if slip('the masks of the next sensor') else own['masks']
    limits = after['limits'] if slip('the limits of the next sensor') else own['limits']
    lines = after if slip('the lines of the next sensor') else sensors[0] if slip('the lines of the first sensor') else own
    of_p, of_q = lines['p'], lines['q']
    if slip('the lines of p for both'):
        of_q = of_p
    if slip('the lines of q for both'):
        of_p = of_q
    if slip('the lines of p and q exchanged'):
        of_p, of_q = of_q, of_p
    tests = list(zip(qualities, masks))
    if slip('only the first mask'):
        tests = tests[:1]
    if slip('only the last mask'):
        tests = tests[-1:]
    clear = True
    for quality, mask in tests:
        if quality is None:
            clear = clear and (slip('a missing quality is clear') or slip('a missing quality is clear when the mask is 0') and mask == 0)
        elif slip('all bits of the mask are needed'):
            clear = clear and not (mask and bits(mask) <= bits(quality))
        else:
            clear = clear and not bits(quality) & bits(mask)
    if slip('one clear mask is enough') and tests:
        clear = any(quality is not None and not bits(quality) & bits(mask) for quality, mask in tests)
    if slip('no look at the quality'):
        clear = True
    p, q = value(p, of_p, limits), value(q, of_q, limits)
    if not clear:
        p, q = p if slip('only q goes when it is not clear') else None, q if slip('only p goes when it is not clear') else None
    if slip('a missing band takes the other with it') and (p is None or q is None):
        p = q = None
    if slip('p and q exchanged'):
        p, q = q, p
    return p, q, clear


def index(p, q, below, zero, a, b):
    if p is None or q is None:
        return (0, 1) if slip('a missing index is 0') else None
    if slip('0 is below 0') and below == 'none' and p[0] * q[0] == 0:
        return None
    if below == 'none' and not slip('no look below 0'):
        if p[0] < 0 and not slip('only q is looked at below 0') or q[0] < 0 and not slip('only p is looked at below 0'):
            return None
    top, bottom = p[0] * q[1] - q[0] * p[1], p[0] * q[1] + q[0] * p[1]
    if bottom == 0:
        return (0, 1) if (zero == 'zero') != slip('`zero` the other way') else None
    v = pair(top, bottom)
    if slip('numbers of 64 bits'):
        x, y = p[0] / p[1], q[0] / q[1]
        v = ((x - y) / (x + y)).as_integer_ratio() if x + y else v
    if slip('an index is rounded to millionths'):
        v = in_steps(v, 10**6)
    if slip('an index is rounded to the unit of the answer'):
        v = in_steps(v, a, b)
    return v


def in_the_middle(values):
    """The two in the middle, found by counting for each how many are smaller and how many are equal."""
    if slip('equal numbers count once'):
        once = []
        for v in values:
            if not any(same(v, w) for w in once):
                once.append(v)
        values = once
    k = len(values)
    if slip('put in order by numbers of 64 bits'):
        values = sorted(values, key=lambda v: v[0] / v[1])
        return values[(k - 1) // 2], values[k // 2]
    if slip('the middle of the list as it came'):
        return values[(k - 1) // 2], values[k // 2]

    def with_the_number(i):
        for v in values:
            smaller = sum(less(w, v) for w in values)
            if smaller <= i < smaller + sum(same(w, v) for w in values):
                return v

    s, t = with_the_number((k - 1) // 2), with_the_number(k // 2)
    if slip('the lower of the two in the middle'):
        t = s
    if slip('the upper of the two in the middle'):
        s = t
    return s, t


def low(v):
    """A pair in its lowest terms, so that long sums stay short."""
    g = math.gcd(*v)
    return v[0] // g, v[1] // g


def plus(v, w):
    return low((v[0] * w[1] + w[0] * v[1], v[1] * w[1]))


def minus(v, w):
    return plus(v, (-w[0], w[1]))


def times(v, w):
    return low((v[0] * w[0], v[1] * w[1]))


def over(v, w):
    return low(pair(v[0] * w[1], v[1] * w[0]))


def average(values):
    top, bottom = total(values)
    return low((top, bottom * len(values)))


def as_double(v):
    return (v[0] / v[1]).as_integer_ratio()


# ------------------------------------------------ section 2: trees

NAMES = ('MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst '
         'Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst').split()


def between(cells, right, up, short):
    """A quantity at the pixel, from its four corners, each a pair or None."""
    if slip('`right` and `up` exchanged'):
        right, up = up, right
    if slip('right and left exchanged'):
        right = E9 - right
    if slip('up and down exchanged'):
        up = E9 - up
    if slip('`short` the other way'):
        short = {'none': 'leave', 'leave': 'none'}[short]
    if slip('the nearest corner'):
        return cells[(2 * right > E9) + 2 * (2 * up > E9)]
    if None not in cells:
        lower, upper = (plus(cells[i], times(minus(cells[i + 1], cells[i]), (right, E9))) for i in (0, 2))
        return plus(lower, times(minus(upper, lower), (up, E9)))
    top, under = (0, 1), 0
    for i, v in enumerate(cells):
        weight = abs((i % 2 == 0) * E9 - right) * abs((i // 2 == 0) * E9 - up)
        if v is not None:
            top, under = plus(top, times((weight, 1), v)), under + weight
        elif short == 'none' and (weight or slip('a missing corner with the weight 0 counts')):
            return None
    if not under and slip('a corner with the weight 0 stands for the others') and any(v is not None for v in cells):
        return average([v for v in cells if v is not None])
    return times(top, (1, E9 * E9 if slip('the weight of a missing corner stays in the sum') else under)) if under else None


def corner_of(images):
    """One corner from the lists of the images of the day."""
    def middle(values):
        there = [(v, 1) if type(v) is int else v for v in values if v is not None]
        return average(there) if there else None

    if slip('a missing number is 0'):
        images = [[v or 0 for v in each] for each in images]
    if slip('all numbers of a corner in one mean'):
        return middle([v for each in images for v in each])
    if slip('the mean over the images first and then of a corner'):
        return middle([middle([each[i] for each in images]) for i in range(len(images[0]))])
    if slip('a corner needs all its numbers') and any(all(each[i] is None for each in images) for i in range(len(images[0]))):
        return None
    if slip('only the first number of a corner'):
        images = [each[:1] for each in images]
    return middle([middle(each) for each in images])


def features_of(pixel, quantities):
    """The 26 features as pairs. Feature 0 has a root and stays open."""
    b1, b2, b3, b4, b5, b6, b7, t = pixel

    def ratio(u, v):
        return pair(u - v, u + v) if u + v else (0, 1)

    return [None, ratio(b5, b6), ratio(b4, b5) if slip('B4 and B5 exchanged') else ratio(b5, b4), ratio(b3, b5), (3 * b5 - 3 * b4, 2 * b5 + 2 * b4 + 1), ratio(b6, b5), ratio(b5, b7), (356 * b1 + 130 * b2 + 373 * b3 + 85 * b4 + 72 * b5 - 18, 1016),
            (341_802 * t + 149 * 10**8, 10**8)] + [low((v[0], v[1] * E9)) for v in quantities]


def is_at_most(feature, limit, features, pixel):
    if feature:
        v = features[feature]
        if slip('a feature is rounded to millionths'):
            v = in_steps(v, E6)
        if slip('a feature of 64 bits'):
            return v[0] / v[1] <= limit / E9
        return v[0] * E9 < limit * v[1] if slip('a pixel at the limit goes to the second node') else v[0] * E9 <= limit * v[1]
    with localcontext() as c:
        c.prec = 120
        b4, b5 = pixel[3], pixel[4]
        root = Decimal((2 * b5 + 1)**2 - 8 * (b5 - b4)).sqrt()
        off = (2 * b5 + 1 - root) / 2 - Decimal(limit) / E9
        if slip('feature 0 by squares alone'):
            return (2 * b5 + 1 - 2 * Decimal(limit) / E9)**2 <= root * root + Decimal(10)**-60
        if slip('feature 0 at the limit goes to the second node'):
            return off < -Decimal(10)**-60
        return off < Decimal(10)**-60


def leaves(tree, features, pixel):
    """The leaf from which each question on the way back to node 0 was answered in this way."""
    above = {to: (i, k == 2) for i, node in enumerate(tree) if len(node) == 4 for k, to in ((2, node[2]), (3, node[3]))}
    found = []
    for i, node in enumerate(tree):
        if len(node) == 1:
            at = i
            while at and is_at_most(*tree[above[at][0]][:2], features, pixel) == above[at][1]:
                at = above[at][0]
            if at == 0:
                found.append(node[0])
    assert len(found) == 1
    return found[0]


def nodes_of(text):
    """The nodes of a text that is known to be right: by the numbers of its lines."""
    rows = {}
    for line in text.splitlines():
        words = line.split()
        rows[int(words[0][:-1])] = words[1:]
    place = {k: i for i, k in enumerate(rows)}
    found = []
    for k, words in rows.items():
        if words[-1] == '*':
            found.append([int(Decimal(words[-3] if k == 1 else words[-2]) * E6)])
        else:
            name, _, limit = rows[2 * k][:3]
            found.append([NAMES.index(name), int(Decimal(limit) * E9), place[2 * k], place[2 * k + 1]])
    return found


def answer_of_trees(q):
    trees = [nodes_of(tree) if type(tree) is str else tree for tree in q['trees']]
    scenes = [(time, pixel) for time, pixel in q['scenes']]
    served = set()
    known = {}

    def of_the_day(time):
        if slip('the weather of the first scene for all'):
            time = scenes[0][0]
        if slip('the weather of the calendar day'):
            return [each for t, each in q['weather'] if t // DAY == time // DAY]
        if slip('all weather images'):
            return [each for _, each in q['weather']]
        if slip('the nearest weather image'):
            near = [(abs(t - time), t, each) for t, each in q['weather'] if -HALF_DAY <= t - time < HALF_DAY]
            return [min(near, key=lambda one: one[:2])[2]] if near else []
        found = []
        for t, each in q['weather']:
            late = t - time
            if (-HALF_DAY < late if slip('12 h before is too early') else -HALF_DAY <= late) and (late <= HALF_DAY if slip('12 h after is in time') else late < HALF_DAY):
                if slip('a weather image serves one scene') and t in served:
                    continue
                served.add(t)
                found.append((t // DAY, each))
        if slip('the mean of each day first'):
            days = [[each for day, each in found if day == some] for some in sorted({day for day, _ in found})]
            return [[[[corner_of([each[k][i] for each in day])] for i in range(4)] for k in range(17)] for day in days]
        return [each for _, each in found]

    def value(time, pixel):
        if slip('a missing band is 0'):
            pixel = [v or 0 for v in pixel]
        images = of_the_day(time)
        if None in pixel or not images:
            return None
        quantities = []
        for k in range(17):
            key = json.dumps([each[k] for each in images]) + (str(k) if SLIP[0] and 'is not asked for' in SLIP[0] else '')
            if key not in known:
                if slip('the line for each image and then the mean'):
                    each_line = [between([corner_of([each[k][i]]) for i in range(4)], *q['place'], q['short']) for each in images]
                    there = [v for v in each_line if v is not None]
                    v = average(there) if there else None
                else:
                    short = 'leave' if slip('`none` is not asked for the last quantity') and k == 16 or slip('`none` is not asked for the first quantity') and k == 0 else q['short']
                    v = between([corner_of([each[k][i] for each in images]) for i in range(4)], *q['place'], short)
                known[key] = in_steps(v, 1) if v is not None and slip('a quantity is rounded to billionths') else v
            quantities.append(known[key])
        asked = {node[0] for tree in trees for node in tree if len(node) == 4}
        if slip('only a quantity that is asked for has to be there'):
            quantities = [(0, 1) if v is None and k + 9 not in asked else v for k, v in enumerate(quantities)]
        if None in quantities:
            return None
        features = features_of(pixel, quantities)
        numbers = [leaves(tree, features, pixel) for tree in trees]
        if slip('only the first tree'):
            numbers = numbers[:1]
        v = sum(numbers), 1 if slip('the sum of the trees') else len(numbers)
        if slip('a scene is rounded to millionths'):
            v = in_steps(v, 1)
        if slip('a scene is rounded to the unit of the answer'):
            v = in_steps(v, q['a'], q['b'])
        return v

    values = [(time, value(time, pixel)) for time, pixel in scenes]
    found = []
    for window in windows_of(q['windows']):
        inside = [v for time, v in values if holds(window, time, 0)]
        there = [v for v in inside if v is not None]
        counts = [len(inside), len(inside) if slip('a scene without a value is counted') and there else len(there)]
        if not there or slip('a scene without a value takes the month') and len(there) < len(inside):
            found.append([None, 2 if inside else 1, len(inside), 0 if slip('a scene without a value takes the month') else len(there)])
        else:
            top, bottom = total(there)
            found.append([rounded((top, bottom * (len(inside) if slip('the mean over all scenes') else len(there))), q['a'], q['b']), 0, *counts])
    return {'windows': found}


# ------------------------------------------------ section 3: crops

def the_median(values):
    if slip('the mean for the median'):
        return average(values)
    return low(mean_of_two(*in_the_middle(values)))


def answer_of_crop(q, series_too=None):
    """`series_too` is a list that gets the filled series."""
    a, b, end = q['a'], q['b'], q['end']
    dates = []
    while q['A'] + q['S'] * len(dates) <= q['B']:
        dates.append(q['A'] + q['S'] * len(dates))
    if slip('`whole` for `cut`'):
        end = 'whole'
    if slip('`cut` for `whole`'):
        end = 'cut'
    before, after = q['before'], q['after']
    if slip('`before` and `after` exchanged'):
        before, after = after, before
    if slip('MODIS of the date alone'):
        before, after = 0, 1
    values = []
    for image in q['images']:
        p, r, _ = bands(image, q['sensors'])
        values.append((image[0], index(p, r, q['below'], q['zero'], a, b)))
    own, others, qualities = [], [], []
    for d in dates:
        last = d + q['L'] if end == 'whole' else min(q['B'], d + q['L'])
        timed = [(time // DAY, v) for time, v in values if v is not None and holds((d, last), time, 0)]
        there = [v for _, v in timed]
        for number, sign in ((0, 'an index of 0 is missing'), (1, 'an index of 1 is missing'), (-1, 'an index of -1 is missing')):
            if slip(sign):
                there = [v for v in there if v[0] != number * v[1]]
        if slip('the mean of the images of each day first'):
            there = [average([v for day, v in timed if day == some]) for some in sorted({day for day, _ in timed})]
        v = the_median(there) if there else None
        if v is not None and slip('an own value is rounded to millionths'):
            v = in_steps(v, E6)
        own.append(v)
        near = [(v, g) for time, v, g in q['modis'] if holds((d - before, d + after), time, 0)]
        there = [(v, 1) for v, _ in near if v is not None]
        if slip('the mean of the MODIS images of each day first'):
            timed = [(time // DAY, (v, 1)) for time, v, _ in q['modis'] if v is not None and holds((d - before, d + after), time, 0)]
            there = [average([v for day, v in timed if day == some]) for some in sorted({day for day, _ in timed})]
        others.append(the_median(there) if there else None)
        if others[-1] and slip('the value of MODIS is rounded'):
            others[-1] = in_steps(others[-1], 1)
        marks = [(g, 1) for v, g in near if g is not None and (v is not None or not slip('only qualities beside a value'))]
        worst = (q['quality'] == 'worst') != slip('`median` and `worst` exchanged')
        qualities.append((0 if slip('no quality is a good one') else 3, 1) if not marks else max(marks) if worst else the_median(marks))
    pairs = []
    for x, y, g in zip(others, own, qualities):
        fits = g[0] < q['fit_to'] * g[1] if slip('a quality at `fit to` is too much') else g[0] <= q['fit_to'] * g[1] or slip('no look at `fit to`')
        if x is not None and y is not None and fits:
            pairs.append((y, x) if slip('the line the other way') else (x, y))
    line = None
    if len(pairs) >= q['pairs'] + slip('exactly `pairs` is too few'):
        mx, my = average([x for x, _ in pairs]), average([y for _, y in pairs])
        under = total([times(minus(x, mx), minus(x, mx)) for x, _ in pairs])
        if under[0]:
            line = mx, my, over(low(total([times(minus(x, mx), minus(y, my)) for x, y in pairs])), under)
            if slip('slope and offset of 64 bits'):
                slope = as_double(line[2])
                line = (0, 1), as_double(minus(my, times(slope, mx))), slope
            if slip('slope and offset in millionths'):
                slope = in_steps(line[2], E6)
                line = (0, 1), in_steps(minus(my, times(line[2], mx)), E6), slope
    series, ways = [], []
    for x, y, g in zip(others, own, qualities):
        if y is not None:
            v, way, mark = y, 0, 10
        elif x is None:
            v, way, mark = None, 2, None
        elif line is None:
            v, way, mark = None, 3, None
        else:
            v, way = plus(line[1], times(line[2], minus(x, line[0]))), 1
            if slip('a value of the line is cut to -1 to 1'):
                v = min(1, max(-1, v[0] / v[1])).as_integer_ratio() if abs(v[0]) > v[1] else v
            if slip('a value of the line is rounded to millionths'):
                v = in_steps(v, E6)
            mark = {0: 8, 1: 5}.get(g[0], 2) if g[1] == 1 else 10 if g[0] < 2 * g[1] else 2
            if slip('a quality between two is the worse') and mark == 10:
                mark = 5 if g[0] < g[1] else 2
        dropped = v is not None and (mark <= q['mark'] and way == 1 if slip('a mark at `mark` is dropped') else mark < q['mark']) and not slip('no look at `mark`') or way == 0 and q['mark'] == 10 and slip('an own value is dropped with `mark` 10')
        series.append(None if dropped else v)
        ways.append([way, mark])
    whole = []
    reach = q['reach']
    source = list(series)
    for i, d in enumerate(dates):
        if series[i] is not None:
            whole.append((series[i], 0))
            continue

        def look(places):
            for k in places:
                far = abs(dates[k] - d)
                if source[k] is not None and (far < reach if slip('a date at `reach` is too far') else far <= reach or slip('no look at `reach`')):
                    return source[k], far
            return None

        left, right = look(range(i - 1, -1, -1)), look(range(i + 1, len(dates)))
        if left and right:
            (v, near), (w, far) = left, right
            if slip('the value of the nearer date'):
                v, far = (v, 0) if near <= far else (w, 0)
                w = v
                near = 1
            if slip('the mean of the two dates'):
                near = far = 1
            each = low(((v[0] * w[1] * far + w[0] * v[1] * near), v[1] * w[1] * (near + far))), 1
        elif left or right:
            single = q['single'] if not slip('`single` the other way') else {'copy': 'none', 'none': 'copy'}[q['single']]
            each = (None, 5) if single == 'none' else (left[0], 2) if left else (right[0], 3)
        else:
            each = None, 4
        whole.append(each)
        if slip('a filled value fills another'):
            source[i] = each[0]
    shown = [v for v, _ in whole]
    if series_too is not None:
        series_too += shown
    used = shown
    if slip('the series is rounded to its unit before the distance'):
        used = [None if v is None else in_steps(v, a, b) for v in used]
    if slip('the series is rounded to millionths before the distance'):
        used = [None if v is None else in_steps(v, E6) for v in used]
    if slip('a filled 0 is missing'):
        used = [None if v is not None and v[0] == 0 else v for v in used]
    if slip('a missing date is 0'):
        used = [v or (0, 1) for v in used]
    dates_in_use = [i for i, v in enumerate(used) if v is not None]
    if slip('only own and line values are compared'):
        dates_in_use = [i for i in dates_in_use if whole[i][1] == 0]
    found, count = [], 0
    for place, (kind, numbers) in enumerate(q['centres'], 1):
        if kind in q['leave'] and not slip('no look at `leave`'):
            continue
        count += 1
        numbers = [None if x is None or type(x) is list and x[0] is None else value(x, [], None) for x in numbers]
        if slip('a missing number of a centre is 0'):
            numbers = [v or (0, 1) for v in numbers]
        if any(numbers[i] is None for i in dates_in_use) and not slip('a date without a number of the centre is left out'):
            continue
        if slip('a centre is rounded to millionths'):
            numbers = [v and in_steps(v, E6) for v in numbers]
        steps = [minus(used[i], numbers[i]) for i in dates_in_use if numbers[i] is not None]
        if slip('distances of 64 bits'):
            D = sum(((used[i][0] / used[i][1]) - (numbers[i][0] / numbers[i][1]))**2 for i in dates_in_use if numbers[i] is not None).as_integer_ratio() if steps else (0, 1)
        elif slip('the sum of the differences without squares'):
            D = low(total([(abs(v), w) for v, w in steps]))
        else:
            D = low(total([times(v, v) for v in steps]))
        if slip('a distance is rounded before it is compared'):
            D = in_steps(D, q['c'], q['d'])
        if D[0] == 0 and slip('a distance of 0 is none'):
            continue
        found.append((D, count if slip('the place without the centres left out') else place, kind))
    k = len(dates_in_use)
    if k < q['least'] + slip('exactly `least` is too few') or not found:
        chosen = [None, 2 if k >= q['least'] + slip('exactly `least` is too few') else 1, None, None, None, None, k]
    else:
        def nearest_of(those):
            best = those[0]
            for each in those[1:]:
                if less(each[0], best[0]) or slip('the last of two that are as near') and same(each[0], best[0]):
                    best = each
            return best

        best = nearest_of(found)
        rest = [each for each in found if each[1] != best[1]] if slip('the next centre can have the same class') else [each for each in found if each[2] != best[2]]
        after_it = nearest_of(rest) if rest else None
        chosen = [best[2], 0, best[1], rounded(best[0], q['c'], q['d']), *([after_it[2], rounded(after_it[0], q['c'], q['d'])] if after_it else [None, None]), k]
    if slip('the value before the filling'):
        shown = series
    return {'class': chosen, 'dates': [[None if v is None else rounded(v, a, b), *way, how] for v, way, (_, how) in zip(shown, ways, whole)]}


# ------------------------------------------------ section 4: the slope and the label

PI = {}


def pi(digits):
    """By the means of Gauss and Legendre."""
    if digits not in PI:
        with localcontext() as c:
            c.prec = digits + 10
            a, b, t, p = Decimal(1), 1 / Decimal(2).sqrt(), Decimal('0.25'), 1
            for _ in range(digits.bit_length() + 1):
                a, b, t, p = (a + b) / 2, (a * b).sqrt(), t - p * ((a - b) / 2)**2, 2 * p
            PI[digits] = (a + b)**2 / (4 * t)
    return PI[digits]


def centre(q):
    """The latitude of the centre of the cell in degrees, as two whole numbers."""
    return 2 * q['per'] * q['edge'] - 2 * q['row'] - 1, 2 * q['per']


def degrees(q):
    return centre(q)[0] / centre(q)[1]


def square_of_cos(latitude, digits):
    """cos² of a latitude, a pair, by cos² φ = (1 + cos 2φ) / 2. The cosine is that of a small part of the angle, doubled again."""
    with localcontext() as c:
        c.prec = digits + 20
        halves = 20
        x = Decimal(2 * latitude[0]) * pi(digits + 20) / (180 * latitude[1]) / 2**halves
        term = total_of = Decimal(1)
        k = 0
        while abs(term) > Decimal(10)**-(digits + 20):
            k += 2
            term = -term * x * x / (k * (k - 1))
            total_of += term
        less_than_1 = 1 - total_of                  # 1 - cos, which keeps its digits when it is doubled
        for _ in range(halves):
            less_than_1 = 2 * less_than_1 * (2 - less_than_1)
        return 1 - less_than_1 / 2


def of_32_bits(v):
    return struct.unpack('f', struct.pack('f', v))[0]


def steepness(q):
    heights, latitude, top, under = list(q['heights']), centre(q), q['top'], q['under']
    if slip('the own height for a missing neighbour') and heights[0] is not None:
        heights[1:] = [heights[0] if h is None else h for h in heights[1:]]
    if slip('a missing height is 0'):
        heights = [h or 0 for h in heights]
    if slip('no look at the own height'):
        heights[0] = 0
    if None in heights:
        return None
    _, west, east, south, north = heights
    if slip('west and south exchanged'):
        west, south = south, west
    x, y = east - west, north - south
    if slip('east and west against the own height'):
        x = 2 * max(abs(east - heights[0]), abs(west - heights[0]))
    if slip('x and y exchanged'):
        x, y = y, x
    if slip('the limit is the tangent and not its square'):
        top, under = top * top, under * under
    n, d = latitude
    for name, other in (('the latitude in whole degrees', ((2 * n + d) // (2 * d), 1)), ('the latitude in billionths', ((2 * n * E9 + d) // (2 * d), E9)), ('the north edge of the cell', (n + 1, d)), ('the south edge of the cell', (n - 1, d)), ('the rows begin with 1', (n + 2, d)),
                        ('the north edge is always 60', (120 * q['per'] - 2 * q['row'] - 1, d)), ('a row is half as high', (4 * q['per'] * q['edge'] - 2 * q['row'] - 1, 2 * d)), ('a latitude in the south is 0', (max(n, 0), d))):
        if slip(name):
            latitude = other
    degree, per = q['degree'], q['per']
    if slip('the distance to one neighbour'):
        per *= 2
    if slip('the distance in whole mm'):
        degree, per = (2 * degree + per) // (2 * per), 1
    if slip('a sphere of 6,378,137 m'):
        degree, per = degree * 6_378_137_000, per * 6_371_007_181
    if slip('numbers of 64 bits') or slip('an angle of 64 bits') or slip('an angle of 32 bits'):
        c, s, t = math.cos(math.radians(latitude[0] / latitude[1])), 2 * degree / (1000 * per), top / under
        if slip('numbers of 64 bits'):
            return int(x * x + y * y * (c * c) >= t * s * s * (c * c))
        angle, limit = math.degrees(math.atan(math.hypot(x / (s * c), y / s))), math.degrees(math.atan(math.sqrt(t)))
        return int(of_32_bits(angle) >= of_32_bits(limit) if slip('an angle of 32 bits') else angle >= limit)
    # x² + y² c ≥ (top / under) s² c, with s = 2 degree / (1000 per), times all that stands below
    left, right = x * x * under * (1000 * per)**2, top * 4 * degree**2 - y * y * under * (1000 * per)**2
    if slip('only from west to east'):
        right = top * 4 * degree**2
    digits = 40
    while True:
        with localcontext() as context:
            context.prec = digits + 60
            c = square_of_cos(latitude, digits)
            if slip('no cosine'):
                c = Decimal(1)
            if slip('the cosine and not its square'):
                c = c.sqrt()
            if slip('a cosine of 10 digits'):
                c = round(c.sqrt(), 10)**2
            if slip('a cosine of 16 digits'):
                c = round(c.sqrt(), 16)**2
            if q.get('within') and right > 0 and left and abs(left - right * c) < right * Decimal(10)**-q['within']:
                return 'not decided'
            off = left - right * c
            wide = abs(right) * Decimal(10)**-(digits - 5) + Decimal(10)**-(digits - 5)
            if off > wide:
                return 1
            if off < -wide:
                return 0
        if digits > 300:                            # only an equality is left
            assert left == right == 0 or SLIP[0]
            if slip('a slope at the limit is not steep'):
                return 0
            return 1
        digits *= 3


def with_reason(steep):
    return {'steep': None, 'reason': 5} if steep == 'not decided' else {'steep': steep, 'reason': int(steep is None)}


def answer_of_slope(q):
    return with_reason(steepness(q))


def answer_of_label(q):
    steep = steepness(q)
    first, last = (date(q['y'] + i, *day).toordinal() - EPOCH for i, day in ((0, (7, 1)), (1, (6, 30))))
    if slip('30 June is in the year'):
        last += 1
    if slip('the calendar year'):
        first, last = (date(q['y'] + i, 1, 1).toordinal() - EPOCH for i in (0, 1))
    greens, wets, days = [], [], []
    for time, share, qa, b3, b4, b8 in q['scenes']:
        if not holds((first, last), time, q['zone']):
            continue
        if share is None:
            if not slip('a scene without a share counts'):
                continue
        elif share > q['cloud'] or share == q['cloud'] and not slip('a share at `cloud` counts'):
            if not slip('no look at `cloud`'):
                continue
        if qa is None:
            if not slip('a missing QA60 is clear'):
                continue
        elif 10 in bits(qa) and not slip('only bit 11 of QA60') or 11 in bits(qa) and not slip('only bit 10 of QA60'):
            if not slip('no look at QA60'):
                continue
        for those, (p, r) in ((greens, (b8, b4)), (wets, (b3, b8))):
            if slip('the two bands exchanged'):
                p, r = r, p
            if p is None or r is None or (p < 0 or r < 0) and not slip('a band below 0 is used'):
                continue
            if p + r == 0:
                if not slip('p + q = 0 is missing'):
                    those.append((0, 1))
            else:
                v = pair(p - r, p + r)
                days.append((time // DAY, those is greens, v))
                those.append(v if slip('the greenness is not rounded before the limit') else (rounded(v, E6, 1), E6))

    def largest(those):
        if not those:
            return None
        if slip('the median for the largest'):
            return low(mean_of_two(*in_the_middle(those)))
        if slip('the first scene for the largest'):
            return those[0]
        best = those[0]
        for v in those:
            best = v if less(best, v) else best
        return best

    if slip('the mean of the scenes of each day first'):
        greens, wets = ([in_steps(average([v for day, of, v in days if (day, of) == (some, mine)]), E6) for some in sorted({day for day, of, _ in days if of == mine})] for mine in (True, False))
    for number, sign in ((1, 'an index of 1 is missing'), (-1, 'an index of -1 is missing')):
        if slip(sign):
            greens, wets = ([v for v in those if v[0] != number * v[1]] for those in (greens, wets))
    if slip('an index below 0 is missing'):
        greens, wets = ([v for v in those if v[0] >= 0] for those in (greens, wets))
    green, wet = largest(greens), largest(wets)
    if slip('the largest index of 0 is missing'):
        green, wet = (None if v is None or v[0] == 0 else v for v in (green, wet))
    figures = {**with_reason(steep), 'wet': None if wet is None else rounded(wet, E6, 1), 'green': None if green is None else rounded(green, E6, 1)}
    if steep == 'not decided':
        # The slope says something of a crop only. There each step and `last` differ, and the label is 7 both ways or not the same.
        start, g, no = q['start'], figures['green'], [0, None]
        if start == 5:
            seven = g is not None and g < 150_000
            return {**figures, 'label': 7 if seven else None, 'label_reason': 0 if seven else 5, 'last': None, 'steps': [[None, None]] * 3}
        if start == 6:
            third = [3, None] if g is None else [2 if g < 300_000 else 1, g - 300_000]
            return {**figures, 'label': 7 if third[0] == 2 else 6, 'label_reason': 0, 'last': 3 if third[0] == 2 else 0, 'steps': [no, no, third]}
        return {**figures, 'label': start, 'label_reason': 0, 'last': 0, 'steps': [[5, None] if start is None else no] * 3}
    asked = 0 if green is None and slip('a missing greenness is 0') else None if green is None else green
    if asked == 0:
        asked = 0, 1
    now, last, steps = q['start'], 0, []
    order = [(1, 5, 6), (2, 5, 7), (3, 6, 7)]
    if slip('the greenness before the slope'):
        order = [order[1], order[0], order[2]]
    for number, among, to in order:
        seen = q['start'] if slip('each step sees the first label') else now
        limit = {1: 1, 2: 150_000, 3: 300_000}[number]
        if slip('the limits of greenness exchanged') and number > 1:
            limit = 450_000 - limit
        figure = steep if number == 1 else None if asked is None else rounded(asked, E6, 1)
        if number == 1 and steep is None and slip('a missing slope is flat'):
            figure = 0
        if seen is None:
            state = 5
        elif seen != among:
            state = 0
        elif figure is None:
            state = 3
            if slip('a missing figure drops the label'):
                now, state = None, 4
        else:
            acts = figure == 1 if number == 1 else less((asked[0] * E6, asked[1]), (limit, 1)) or slip('a greenness at the limit is below') and figure == limit
            state = 2 if acts else 1
            if acts:
                now, last = to, number
        steps.append([state, figure - limit if state in (1, 2) else None])
    if slip('the greenness before the slope'):
        steps[0], steps[1] = steps[1], steps[0]
    return {**figures, 'label_reason': 0, 'label': now, 'last': last, 'steps': steps}


# ================================================ the slips that each kind of question has to find

HALVES = ['a half goes down', 'a half goes away from 0', 'cut off and not rounded']
IMAGE = ['a missing band is 0', 'a decimal without its e', 'no line', '`forth` for `back`', '`back` for `forth`', 'millionths after each line', 'no limits', 'a value at a limit is outside', 'a band is rounded to a whole number', 'a band is rounded to millionths',
         'the masks of the next sensor', 'the lines of the next sensor', 'the lines of p for both', 'the lines of p and q exchanged', 'only the first mask', 'a missing quality is clear', 'no look at the quality', '`zero` the other way', 'p and q exchanged',
         'no look below 0', 'numbers of 64 bits', 'an index is rounded to millionths', 'an index is rounded to the unit of the answer']
SLIPS = {
    'trees': HALVES[:1] + HALVES[2:] + ['`whole` for `cut`', '`cut` for `fit`', 'a window without its first moment', 'a window with the first moment of its end', '`right` and `up` exchanged', 'right and left exchanged', 'up and down exchanged', '`short` the other way', 'the nearest corner',
              'a missing corner with the weight 0 counts', 'the weight of a missing corner stays in the sum', 'a missing number is 0', 'all numbers of a corner in one mean', 'the mean over the images first and then of a corner', 'a corner needs all its numbers',
              'only the first number of a corner', 'B4 and B5 exchanged', 'a feature is rounded to millionths', 'a feature of 64 bits', 'a pixel at the limit goes to the second node', 'feature 0 by squares alone', 'feature 0 at the limit goes to the second node', 'the weather of the first scene for all', 'the weather of the calendar day', 'all weather images',
              'the nearest weather image', '12 h before is too early', '12 h after is in time', 'a weather image serves one scene', 'a missing band is 0', 'the line for each image and then the mean', 'a quantity is rounded to billionths',
              'only a quantity that is asked for has to be there', 'only the first tree', 'the sum of the trees', 'a scene is rounded to millionths', 'a scene is rounded to the unit of the answer', 'a scene without a value is counted', 'a scene without a value takes the month',
              'the mean over all scenes'],
    'crop': HALVES + ['a window without its first moment', 'a window with the first moment of its end'] + IMAGE + ['the lower of the two in the middle', 'the upper of the two in the middle', 'the mean for the median', '`whole` for `cut`', '`cut` for `whole`',
              '`before` and `after` exchanged', 'MODIS of the date alone', 'an own value is rounded to millionths', 'the value of MODIS is rounded', 'only qualities beside a value', '`median` and `worst` exchanged', 'no quality is a good one', 'a quality at `fit to` is too much',
              'no look at `fit to`', 'the line the other way', 'exactly `pairs` is too few', 'slope and offset of 64 bits', 'slope and offset in millionths', 'a value of the line is cut to -1 to 1', 'a value of the line is rounded to millionths', 'a quality between two is the worse',
              'a mark at `mark` is dropped', 'no look at `mark`', 'a date at `reach` is too far', 'no look at `reach`', 'the value of the nearer date', 'the mean of the two dates', '`single` the other way', 'a filled value fills another',
              'the series is rounded to its unit before the distance', 'the series is rounded to millionths before the distance', 'a missing date is 0', 'only own and line values are compared', 'no look at `leave`', 'a missing number of a centre is 0',
              'a date without a number of the centre is left out', 'a centre is rounded to millionths', 'distances of 64 bits', 'the sum of the differences without squares', 'a distance is rounded before it is compared', 'the place without the centres left out',
              'exactly `least` is too few', 'the last of two that are as near', 'the next centre can have the same class', 'the value before the filling'],
    'slope': ['the own height for a missing neighbour', 'a missing height is 0', 'no look at the own height', 'west and south exchanged', 'east and west against the own height', 'x and y exchanged', 'the limit is the tangent and not its square', 'the latitude in whole degrees',
              'the latitude in billionths', 'the north edge of the cell', 'the south edge of the cell', 'the rows begin with 1', 'the north edge is always 60', 'a row is half as high', 'a latitude in the south is 0',
               'the distance to one neighbour', 'the distance in whole mm', 'a sphere of 6,378,137 m', 'numbers of 64 bits', 'an angle of 64 bits', 'an angle of 32 bits', 'only from west to east', 'no cosine', 'the cosine and not its square',
              'a cosine of 10 digits', 'a cosine of 16 digits', 'a slope at the limit is not steep'],
    'label': ['a half goes down', 'a half goes away from 0', 'cut off and not rounded', 'an angle of 32 bits', 'no cosine', 'a missing height is 0', '30 June is in the year', 'the calendar year', 'no zone', 'the zone the other way', 'a window without its first moment', 'a scene without a share counts',
              'a share at `cloud` counts', 'no look at `cloud`', 'a missing QA60 is clear', 'only bit 11 of QA60', 'only bit 10 of QA60', 'no look at QA60', 'the two bands exchanged', 'a band below 0 is used', 'p + q = 0 is missing', 'the greenness is not rounded before the limit',
              'the median for the largest', 'the first scene for the largest', 'a missing greenness is 0', 'the greenness before the slope', 'each step sees the first label', 'the limits of greenness exchanged', 'a missing slope is flat', 'a missing figure drops the label',
              'a greenness at the limit is below'],
}
SECOND_WAY = {'trees': answer_of_trees, 'crop': answer_of_crop, 'slope': answer_of_slope, 'label': answer_of_label}


# ================================================ questions with an answer

REFLECT = ['forth', 275, -2_000_000, 10_000_000]
UNIT4 = ['forth', 1, 0, 10_000]
OLI = [114_061, -1_630, 100_000], [101_991, -210, 100_000]
MSI = [100_450, -760, 100_000], [105_681, -240, 100_000]


def some_windows(r):
    way = r.choice(['one', 'one', 'months', 'year', 'steps', 'steps', 'steps', 'steps'])
    if way == 'one':
        start = r.randrange(0, 80_000)
        return {'way': way, 'from': start, 'to': start + r.choice([0, 1, 1, 2, 31, 31])}
    if way == 'months':
        return {'way': way, 'y': r.choice([1970, 1999, 2016, 2019, 2100, r.randrange(1970, 2190)]), 'm': r.choice([1, 2, 6, 12, 11]), 'n': r.randint(1, 4)}
    if way == 'year':
        return {'way': way, 'y': r.randrange(1970, 2199)}
    S = r.choice([1, 5, 14, 16, 16])
    A = r.randrange(0, 80_000)
    return {'way': way, 'A': A, 'B': A + S * r.randint(0, 3) + r.choice([0, 0, r.randrange(S)]), 'S': S, 'L': r.choice([S, S, 16, 1]), 'end': r.choice(['cut', 'whole', 'fit'])}


def some_time(r, windows, zone):
    start, end = r.choice(windows)
    if r.random() < 0.62 and end > start:
        time = r.randrange(start * DAY, end * DAY)
    else:
        time = r.choice([start * DAY, end * DAY, end * DAY, end * DAY - 1, start * DAY - 1])
    return min(max(0, time - r.choice([zone, zone, zone, 0]) * MINUTE), LAST_TIME)


def some_line(r):
    if r.random() < 0.15:
        return [r.choice(['forth', 'back']), *r.choice(OLI + MSI)]
    return [r.choice(['forth', 'back']), r.choice([1, 1, 2, 3, 7]), r.choice([0, 0, 1, -1, 2, -3]), r.choice([1, 1, 2, 3])]


def some_sensor(r, full=False):
    lines = [[some_line(r) for _ in range(r.choice([0, 1, 1, 2, 3]))] for _ in range(2)]
    if r.random() < 0.3:
        lines[1] = list(lines[0])
    masks = [r.choice([1, 2, 3, 6, 16, 24, 0, 3072, 65_535]) for _ in range(r.choice([0, 1, 2, 2, 3, 4]))]
    lo = r.randint(-2, 2)
    limits = r.choice([None, None, [lo, lo + r.randint(1, 12), r.choice([1, 2, 3])]])
    if full:
        masks, lines, limits = masks or [16], [each or [some_line(r)] for each in lines], limits or [0, 5, 1]
    return {'masks': masks, 'p': lines[0], 'q': lines[1], 'limits': limits}


def some_quality(r, mask):
    how = r.random()
    if how < 0.12:
        return None
    if how < 0.75:
        return 65_535 - mask if r.random() < 0.3 else 0
    return r.choice([1, 2, 3, 4, 8, 16, 24, 64, 1024, 2048, 65_535])


def some_number(r):
    how = r.random()
    if how < 0.08:
        return r.choice([None, None, [None, r.choice([0, 24, 149])]])
    if how < 0.72:
        return r.choice([-1, 0, 0, 1, 2, 3, 4, 5, 6, 7, 9, 12])
    if how < 0.95:
        return [r.randint(-1, 40), r.randint(1, 3)]
    return [r.randint(1, 2**24), r.choice([22, 24, 149])]


def share(r):
    return r.choice([0, E9, E9 // 2, E9 // 4, 3 * E9 // 4, r.randint(0, E9)])


def grown(r, features, asked, depth, leaf):
    """A tree whose limits lie at the features of the scenes, or just beside them."""
    nodes = []

    def grow(depth):
        own = len(nodes)
        nodes.append(None)
        if depth == 0 or r.random() < 0.15:
            nodes[own] = [leaf()]
            return own
        some = r.choice(features)
        feature = r.choice([1, 2, 2, 2, 3, 4, 5, 6, 7, 8, *[9 + k for k in asked] * 4, r.randrange(9, 26), 0])
        if feature:
            top, bottom = some[feature]
            limit = top * E9 // bottom + r.choice([0, 0, 0, 0, 1, -1, 300, -300, 10**8, -10**8])
        else:
            limit = r.choice([0, E9, 2 * E9, r.randrange(3 * E9)])
        first, second = grow(depth - 1), grow(depth - 1)
        nodes[own] = [feature, max(-10**18, min(10**18, limit)), first, second]
        return own

    grow(depth)
    return nodes


def number_text(v, places):
    whole, rest = divmod(abs(v), 10**places)
    return ('-' if v < 0 else '') + str(whole) + ('.' + str(rest).rjust(places, '0').rstrip('0') if rest else '')


def text_of(tree):
    lines = []

    def write(k, own, steps, question):
        node = tree[own]
        end = f' 5 1.5 {number_text(node[0], 6)}' if len(node) == 1 else ' 9 2 3'
        lines.append(f'1) root{end} (9)' if k == 1 else '  ' * steps + f'{k}) {question}{end}')
        if len(node) == 1:
            lines[-1] += ' *'
        else:
            for i, sign in ((0, '<='), (1, '>')):
                write(2 * k + i, node[2 + i], steps + 1, f'{NAMES[node[0]]} {sign} {number_text(node[1], 9)}')

    write(1, 0, 0, '')
    return '\n'.join(lines) + '\n'


def some_pixel(r):
    big = r.random() < 0.3
    pixel = [r.choice([1, 2, 3, 4, 5, 7, 9]) if not big else r.randrange(7_000, 30_000) for _ in range(7)] + [r.choice([1, 40_000, 44_177])]
    if r.random() < 0.13:
        pixel[r.randrange(8)] = None
    if r.random() < 0.05:
        pixel[3] = pixel[4] = 0
    return pixel


def some_corner(r, side):
    unit = r.choice([E9, E9, E9, E9 // 2, 1])
    return [None if r.random() < 0.16 else r.randint(0, 9) * unit + r.choice([0, 0, r.randint(-2, 2)]) for _ in range(side * side)]


def some_trees(r, full=False):
    windows = some_windows(r)
    found = windows_of(windows) or [(50, 81)]
    if r.random() < 0.6:
        start = r.randrange(3, 80_000)
        found = [(start, start + r.choice([1, 2, 31]))]
        windows = {'way': 'one', 'from': start, 'to': found[0][1]}
    times = []
    for _ in range(max(full, r.choice([0, 1, 2, 2, 3, 3, 4]))):
        time = some_time(r, found, 0) if not times or r.random() < 0.5 else times[-1] + r.choice([0, 6, 12, 18, 24, -6, -12]) * 3_600_000 + r.choice([0, 0, 1, -1])
        times.append(min(max(0, time), LAST_TIME))
    side = r.choice([1, 1, 2, 2, 3])
    asked = r.sample(range(17), 2) + [0]
    calm = r.random() < 0.3                 # no number is missing in the quantities
    weather = {}
    for time in times:
        for _ in range(r.choice([0, 1, 1, 2, 2])):
            at = time + r.choice([-HALF_DAY, -HALF_DAY, -HALF_DAY - 1, HALF_DAY, HALF_DAY, HALF_DAY - 1, 0, r.randrange(-HALF_DAY, HALF_DAY)])
            if 0 <= at <= LAST_TIME:
                quantities = [[[E9] * side**2] * 4 for _ in range(17)]
                for k in asked:
                    quantities[k] = [[v if v is not None or not calm else E9 for v in some_corner(r, side)] for _ in range(4)]
                    if not calm and r.random() < 0.22:
                        quantities[k][r.randrange(4)] = [None] * side**2
                if r.random() < 0.06:
                    quantities[r.randrange(17)] = [[None] * side**2] * 4
                weather[at] = quantities
    if r.random() < 0.16 and weather:        # a pixel on the line between two centres, and the corners beside it are missing
        place = r.choice([([0, r.choice([0, E9 // 4])], 'none'), ([r.choice([E9, E9 // 5]), 0], 'none')])
        middle = r.random() < 0.5
        if middle:
            place = [r.choice([E9 // 2, E9 // 4]), r.choice([E9 // 2, E9 // 5])], 'leave'
        for quantities in weather.values():
            for k in asked:
                quantities[k] = [[(None if corner == k % 4 else r.randint(1, 9) * E9)] * side**2 for corner in range(4)] if middle else [[(r.randint(1, 9) * E9 if weight else None)] * side**2 for weight in ((E9 - place[0][0]) * (E9 - place[0][1]), place[0][0] * (E9 - place[0][1]), (E9 - place[0][0]) * place[0][1], place[0][0] * place[0][1])]
    else:
        place = [share(r), share(r)], r.choice(['leave', 'leave', 'none'])
    if full and not weather:
        weather[times[0]] = [[[E9] * side**2] * 4 for _ in range(17)]
    q = {'question': 'trees', 'windows': windows, 'scenes': [[time, some_pixel(r)] for time in times], 'weather': [[at, weather[at]] for at in sorted(weather)], 'side': side, 'place': place[0], 'trees': [], 'short': place[1]}
    q['a'], q['b'] = r.choice([(1, 10**6), (1, 10**6), (1, 10**4), (1, 1), (1, 1), (1, 2), (1, 3), (3, 1)])
    small = q['b'] < 4
    features = [[(1, 1)] * 26]
    for time, pixel in q['scenes']:
        images = [each for t, each in q['weather'] if -HALF_DAY <= t - time < HALF_DAY]
        if images and None not in pixel:
            quantities = [between([corner_of([each[k][i] for each in images]) for i in range(4)], *q['place'], 'leave') if k in asked else (E9, 1) for k in range(17)]
            features.append(features_of(pixel, [v or (E9, 1) for v in quantities]))
    if r.random() < 0.06 and weather and not full:      # a quantity above a limit by 10^-18 of it
        n = r.randrange(1, 9) * E9
        q['place'], q['side'] = r.choice([[1, 0], [0, 1], [3, 0]]), 1
        q['weather'] = [[at, [[[n], [n + 1], [n + 1], [n + 2]]] + [[[E9]] * 4] * 16] for at in sorted(weather)]
        q['scenes'] = [[time, [1, 1, 1, 1, 3, 1, 1, 1]] for time in times]
        q['trees'] = [[[9, n, 1, 2], [r.randrange(1, 9) * E6], [r.randrange(9, 19) * E6]]]
        return q
    if r.random() < 0.13 and weather and not full:      # feature 0, which is 0 for B4 = B5 and 1 for B4 = 0
        for scene in q['scenes']:
            b5 = r.randrange(1, 9)
            scene[1] = [1, 1, 1, r.choice([0, b5]), b5, 1, 1, 1]
        q['trees'] = [[[0, r.choice([0, 1, 1, 30]) * E9, 1, 2], [r.randrange(1, 9) * E6], [r.randrange(9, 19) * E6]]]
        return q
    for _ in range(r.choice([1, 1, 2, 2, 3, 5])):
        tree = grown(r, features[1:] or features, asked, r.choice([0, 1, 2, 2, 3]), lambda: r.randint(-3, 9) if small else r.choice([r.randrange(0, 9) * 500_000, r.randrange(0, 9 * 10**6)]))
        q['trees'].append(text_of(tree) if r.random() < 0.2 else tree)
    return q


# ------------------------------------------------ crops

DYADIC = [(3, 1), (1, 1), (5, 3), (7, 1), (15, 1), (9, 7), (1, 0), (5, 11), (3, 5), (1, 3)]


def as_centre(v, e):
    """The decimal N / 2^e next to a pair, with a smaller e when N would be too large. A number beyond the range of N gives its end."""
    while e > 0 and abs(v[0]) * 2**e > 9 * 10**15 * v[1]:
        e -= 1
    return [min(10**16, max(-10**16, (2 * v[0] * 2**e + v[1]) // (2 * v[1]))), e]


def with_index(top, bottom):
    """p and q with (p - q) / (p + q) = top / bottom."""
    return [top + bottom, 1], [bottom - top, 1]


def some_crop(r, full=False):
    S = r.choice([16, 16, 16, 14, 8, 5])
    n = r.choice([1, 2, 3, 3, 4, 4, 5, 5, 6, 7])
    A = r.randrange(20, 80_000)
    q = {'question': 'crop', 'A': A, 'B': A + S * (n - 1) + r.choice([0, 0, 1, r.randrange(S)]), 'S': S, 'L': r.choice([S, S, 16, 1, 2 * S]), 'end': r.choice(['cut', 'whole']), 'sensors': [some_sensor(r, full) for _ in range(r.choice([1, 2, 3]))], 'images': [],
         'below': r.choice(['none', 'none', 'use']), 'zero': r.choice(['none', 'zero']), 'modis': [], 'before': r.choice([8, 8, 0, 5, 16]), 'after': r.choice([8, 8, 1, 3, 16]), 'quality': r.choice(['median', 'worst']), 'fit_to': r.choice([0, 1, 1, 2, 3, 3]),
         'pairs': r.choice([2, 2, 2, 3]), 'mark': r.choice([0, 3, 3, 5, 5, 6, 8, 9]), 'reach': r.choice([120, 120, S, S, 2 * S, S - 1, 10, 0]), 'single': r.choice(['copy', 'copy', 'none']), 'centres': [], 'leave': [], 'least': 1}
    exact = r.random() < 0.65               # one plain sensor, and an index that ends in the binary system
    if exact and not full:
        q['sensors'] = [{'masks': [], 'p': [], 'q': [], 'limits': None}]
    dates = list(range(A, q['B'] + 1, S))
    for d in dates:
        if r.random() < 0.62:
            for _ in range(r.choice([1, 1, 1, 2, 2, 3])):
                time = r.choice([d * DAY, d * DAY + r.randrange(q['L'] * DAY), d * DAY + r.randrange(q['L'] * DAY), (d + q['L']) * DAY, (d + q['L']) * DAY - 1])
                which = r.randint(1, len(q['sensors']))
                p, w = (r.choice(DYADIC) if exact else (some_number(r), some_number(r))) if r.random() > 0.04 else (r.choice([None, 0]), 0)
                q['images'].append([time, which, [some_quality(r, mask) if r.random() < 0.7 else 0 for mask in q['sensors'][which - 1]['masks']], p, w])
        for _ in range(r.choice([0, 1, 1, 1, 2, 3])):
            at = d + r.choice([0, 0, 0, -q['before'], q['after'], r.randint(-q['before'], q['after'])])
            q['modis'].append([at * DAY + r.choice([0, 0, 0, -1]), r.choice([None, *[r.randrange(1, 10) * 1000 + r.choice([0, 0, 1])] * 11]), r.choice([None, 0, 0, 0, 1, 1, 1, 2, 2, 3])])
    r.shuffle(q['images'])
    r.shuffle(q['modis'])
    if full:
        q['images'] = q['images'] or [[A * DAY, 1, [0] * len(q['sensors'][0]['masks']), 3, 1]]
        q['modis'] = q['modis'] or [[A * DAY, 5000, 0]]
    q['least'] = r.choice([1, 1, max(1, n - 1), n, n])
    q['a'], q['b'] = r.choice([(E6, 1), (E6, 1), (1000, 1), (10, 1), (4, 1), (2, 1), (1, 1), (E9, 7)])
    how = r.random()
    if how < 0.06 and not full:             # an index next to a half of the unit
        k = r.choice([1, 2, 5, 10])
        M = 10**15 // (2 * k) - r.randrange(E6)
        q['images'] = []
        for d in dates:                     # one above it and one below, by nearly the same
            half = 2 * r.randrange(k) + 1
            for m, step in ((M, 1), (M + r.choice([-1, 1]) * r.randrange(1, E6), -1)):
                q['images'].append([d * DAY, 1, [], *with_index(half * m + step, 2 * k * m)])
        q['sensors'], q['a'], q['b'] = [{'masks': [], 'p': [], 'q': [], 'limits': None}], k, 1
    elif how < 0.17 and not full:           # a line through two dates, and a date that it fills with a half of the unit
        wide, first = 8 * r.randrange(3, 999), r.randrange(1000, 9000)
        steps = [0, 8] + [r.choice([1, 2, 3, 4, 5, 6, 7, 3, 5, 14, 21, -6]) for _ in range(r.choice([1, 2, 3]))]
        q.update(S=16, L=16, B=A + 16 * (len(steps) - 1), end='whole', before=0, after=1, pairs=2, fit_to=3, sensors=[{'masks': [], 'p': [], 'q': [], 'limits': None}], a=r.choice([4, 8, 16, 32, E9]), b=1, least=1, mark=0)
        q['images'] = [[(A + 16 * i) * DAY, 1, [], *r.choice([(3, 1), (1, 1), (5, 3), (7, 1), (9, 7), (15, 1)])] for i in range(2)]
        q['modis'] = [[(A + 16 * i) * DAY, first + wide // 8 * step, 0] for i, step in enumerate(steps)]
        if q['a'] == E9:
            q['modis'].append([(A + 16 * r.randrange(len(steps))) * DAY, first + r.randrange(wide), 0])
    elif how < 0.24 and not full:           # a long gap between two dates, filled from both sides or by a line without a quality
        q.update(S=16, L=16, B=A + 16 * r.randint(3, 6), end='whole', before=0, after=1, pairs=2, fit_to=3, sensors=[{'masks': [], 'p': [], 'q': [], 'limits': None}], least=1, mark=r.choice([3, 5]), reach=120)
        dates = list(range(A, q['B'] + 1, 16))
        q['images'] = [[d * DAY, 1, [], *r.choice(DYADIC[:7])] for d in (dates[0], dates[-1])]
        q['modis'] = [[d * DAY, r.randrange(1000, 9000), None] for d in dates]
        if r.random() < 0.6:                # the qualities come from images without a value
            q['modis'] += [[d * DAY, None, r.choice([0, 1, 1])] for d in dates]
            if r.random() < 0.6:            # and lie between two
                q['modis'] += [[d * DAY, None, r.choice([1, 2])] for d in dates]
                q['quality'], q['mark'] = 'median', r.choice([3, 5, 6, 8, 9])
    elif how < 0.28 and not full:           # bands at the limits
        q['sensors'] = [{'masks': [], 'p': [], 'q': [], 'limits': [3, 5, 1]}]
        for image in q['images']:
            image[1:] = [1, [], *r.choice([(5, 3), (5, 4), (3, 5), (4, 4), (6, 3)])]
    q['c'], q['d'] = r.choice([(E6, 1), (E6, 1), (10, 1), (8, 1), (32, 1), (1000, 3), (E9, 1)])
    raw = []
    answer_of_crop({**q, 'centres': []}, raw)
    series = [v or (r.randrange(-2, 9), 8) for v in raw]
    kinds = [1, 2, 3, 8, 8, 9, 12]
    q['leave'] = r.choice([[], [12], [12, 0], [8, 12]])
    how = r.random()
    if how < 0.3:                           # two or more that are as near as each other
        steps = [r.choice([0, 1, -1, 2]) for _ in series]
        e = r.choice([3, 4])
        for _ in range(r.choice([2, 2, 3])):
            sides = [r.choice([-1, 1]) for _ in series]
            q['centres'].append([r.choice(kinds), [as_centre(plus(v, (side * step, 2**e)), r.choice([e + 4, 20])) for v, step, side in zip(series, steps, sides)]])
    elif how < 0.5:                         # the first is farther by the square of a very small number
        near = [as_centre(v, 45) for v in series]
        k = r.randrange(len(series))
        near[k] = as_centre(plus(series[k], (r.choice([-1, 1]), r.choice([2, 4, 8]))), 45)
        far = [list(v) for v in near]
        m = r.randrange(len(series))
        far[m][0] += r.choice([-1, 1]) * 2**r.randrange(13, 19) if m != k else 0
        q['centres'] = [[r.choice([8, 3]), far], [r.choice([9, 2]), near]]
    elif how < 0.68:                        # one on each side, at a few ten-millionths
        k = r.randrange(len(series))
        for kind, off in zip(r.sample([8, 9], 2), r.sample([-5, -4, -3, -2, 2, 3, 4, 5], 2)):
            near = [as_centre(v, 45) for v in series]
            near[k] = as_centre(plus(series[k], (off, 10**7)), 45)
            q['centres'].append([kind, near])
    for _ in range(r.choice([0, 0, 1, 2]) if how < 0.68 else r.choice([0, 1, 2, 3, 4])):
        q['centres'].append([r.choice(kinds), [r.choice([None, *[as_centre(plus(v, (r.randint(-4, 4), 16)), r.choice([5, 20]))] * 9, r.choice([0, 1])]) for v in series]])
    if full and not q['centres']:
        q['centres'].append([8, [[1, 1]] * len(series)])
    if how < 0.68 and r.random() < 0.3 and not full:
        r.shuffle(q['centres'])
    return q


# ------------------------------------------------ slopes

def ends_of(x, limit=E9):
    """Two fractions next to a decimal number, one on each side of it or the number itself, with both parts at most `limit`."""
    h0, h1, k0, k1, rest = 0, 1, 1, 0, x
    found = []
    while True:
        whole = int(rest)
        h0, h1, k0, k1 = h1, whole * h1 + h0, k1, whole * k1 + k0
        if h1 > limit or k1 > limit:
            break
        found.append((h1, k1))
        if rest == whole or len(found) > 40:
            break
        rest = 1 / (rest - whole)
    return [each for each in found if each[0] > 0]


def some_heights(r, most=300):
    own = r.randrange(0, 2000)
    return [own] + [own + r.randint(-most, most) for _ in range(4)]


REAL = {'per': 1_200, 'degree': 111_195_052, 'top': 1, 'under': 3}


def some_row(r, per=None, near=None):
    """A grid and a row in it: at both edges, next to the equator or to the latitude `near`, and anywhere."""
    per = per or r.choice([1, 2, 3, r.randrange(5, 4000, 2), 1_200, 1_200, 1_200, 3_600])
    edge = r.choice([60, 60, 60, -59, 0, 1, r.randrange(-59, 61), r.randrange(-59, 61)])
    rows = (edge + 60) * per
    if near is not None:
        edge = r.randint(max(near, -59), 60)
        return {'per': per, 'edge': edge, 'row': max(0, min((edge + 60) * per - 1, (edge - near) * per - r.randrange(2)))}
    row = r.choice([0, rows - 1, edge * per - r.randrange(2), *[r.randrange(rows) for _ in range(5)]])
    return {'per': per, 'edge': edge, 'row': max(0, min(rows - 1, row))}


def some_slope(r, turn=0, full=False):
    q = {'heights': some_heights(r), **REAL, **some_row(r, 1_200)}
    way = turn % 8
    if way in (0, 1, 2):                    # a limit next to the slope, on both sides
        if r.random() < 0.5:
            q.update(some_row(r), degree=r.choice([111_195_052, 2_500, 111_319_491, r.randrange(1, 112_000_001)]))
        with localcontext() as c:
            c.prec = 90
            cos2 = square_of_cos(centre(q), 70)
            _, west, east, south, north = q['heights']
            s = Decimal(2 * q['degree']) / (1000 * q['per'])
            t = ((east - west)**2 / cos2 + (north - south)**2) / s**2
            near = ends_of(t)[-r.choice([1, 2, 2, 3, 5, 6]):][:1] if t else []
            if near:
                q['top'], q['under'] = near[0]
    elif way == 3:                          # a row next to 0, 30, 45 or 60 degrees, and a limit that is met exactly there
        near = r.choice([0, 30, -30, 45, -45, 60, -60])
        q.update(some_row(r, near=near))
        four = {0: 4, 30: 3, 45: 2, 60: 1}[abs(near)]
        q['heights'] = some_heights(r, 40)
        _, west, east, south, north = q['heights']
        s = r.randint(1, min(200, 224_000 // q['per']))
        q['degree'] = 500 * s * q['per']
        top, under = low((4 * (east - west)**2 + four * (north - south)**2, four * s * s))
        if r.random() < 0.3:
            top, under = top * 1000 + r.choice([-1, 1]), under * 1000
        q['top'], q['under'] = max(1, top), under
    elif way == 4:                          # only from south to north
        q.update(some_row(r))
        s, k = r.randint(1, min(300, 224_000 // q['per'])), r.randint(1, 5)
        q['heights'][2] = q['heights'][1]
        q['degree'] = 500 * s * q['per']
        y = abs(q['heights'][4] - q['heights'][3]) + r.choice([0, 0, 1, -1])
        q['top'], q['under'] = low((max(1, y * y) * k, s * s * k))
        if r.random() < 0.3:                # one unit beside it
            more = E9 // max(q['top'], q['under'])
            q['top'], q['under'] = max(1, q['top'] * more - r.choice([-1, 1])), q['under'] * more
            q['top'] = min(E9, q['top'])
    elif way == 5:                          # the real limit, with heights next to it
        _, west, east, south, north = q['heights']
        c = math.cos(math.radians(degrees(q)))
        s = 2 * q['degree'] / (1000 * q['per'])
        y = r.randint(-100, 100)
        x = round(c * math.sqrt(max(0, s * s / 3 - y * y))) + r.choice([-1, 0, 0, 1])
        q['heights'][1:] = [west, west + r.choice([-1, 1]) * x, south, south + y]
    elif way == 6:
        q['heights'][r.randrange(5)] = None
        if r.random() < 0.4:
            q['heights'][0] = None
    if r.random() < 0.02:
        q.update(some_row(r, r.choice([1, E6])), degree=r.choice([1, 112_000_000]), top=r.choice([1, E9]), under=r.choice([1, E9]), heights=[r.choice([-1000, 10_000]) for _ in range(5)])
    if full:
        q['heights'] = some_heights(r)
    return {'question': 'slope', **q}


def near_32_bits(r):
    """A slope below 30 degrees by less than a millionth: found by the length of a degree."""
    q = {'heights': None, **REAL, **some_row(r, 1_200)}
    x, y = r.randint(40, 105), r.randint(-95, 95)
    with localcontext() as c:
        c.prec = 40
        degree = int((3 * (x * x / square_of_cos(centre(q), 40) + y * y)).sqrt() * 500 * q['per'])
    west, south = r.randrange(100, 900), r.randrange(100, 900)
    q.update(heights=[500, west, west + r.choice([-1, 1]) * x, south, south + y], degree=degree + r.choice([0, 1, 1, 2]))
    return q if q['degree'] <= 112_000_000 else None


def some_label(r, turn=0, full=False):
    q = {**some_slope(r, r.choice([5, 5, 5, 6, 7])), 'question': 'label'}
    if turn % 4 == 0:
        q.update(near_32_bits(r) or near_32_bits(r) or {})
    if full:
        q['heights'] = some_heights(r)
    q.update(start=r.choice([5, 5, 5, 5, 6, 6, 7, 0, None]), y=r.choice([1970, 2017, 2022, 2198, r.randrange(1970, 2200)]), zone=r.choice([0, 0, 330, -720, 840]), cloud=r.choice([10**7, 10**7, 10**7, 0, 10**8, 5]), scenes=[])
    first, last = date(q['y'], 7, 1).toordinal() - EPOCH, date(q['y'] + 1, 6, 30).toordinal() - EPOCH
    for _ in range(max(full, r.choice([0, 1, 1, 2, 3, 4]))):
        time = some_time(r, [(first, last)] * 3 + [(last, last + 1), (first - 100, first)], q['zone'])
        share_of = r.choice([None, q['cloud'], q['cloud'] + 1, *[max(0, q['cloud'] - 1)] * 5, *[0] * 5])
        qa = r.choice([None, 1024, 2048, 3072, 1023, 4096, *[0] * 9])
        aim = r.choice([150_000, 150_000, 300_000, 300_000, r.randrange(-200_000, 800_000), 0])
        half = r.choice([E6, 1000, 10**7, 10**7])
        b8, b4 = half + half * aim // E6 + r.choice([0, 0, -1, 1, -3, -5]), half - half * aim // E6
        b3 = r.choice([None, b4, 0, r.randrange(0, 2 * half)])
        if r.random() < 0.26:       # a half of a millionth
            odd = r.choice([299_999, 599_999, -r.randrange(1, E6, 2), -r.randrange(1, E6, 2), r.randrange(1, E6, 2)])
            b3, b4, b8 = r.choice([None, 0]), 2 * E6 - odd, 2 * E6 + odd
        if r.random() < 0.22:
            b3, b4, b8 = r.choice([(0, 0, 0), (0, 0, 0), (0, 0, 0), (1, -1, 3), (2, -1, 4), (3, 1, None), (-1, 5, 2), (2, None, 2), (1_000, 1_000_001, 999_998), (3, 1, 0), (1, 3_999_999, 4_000_001), (4_000_001, 1, 3_999_999)])
        q['scenes'].append([time, min(share_of, 10**8) if share_of is not None else None, qa, b3, b4, b8])
    return q


# ================================================ questions that are refused
# A fault is (name, what it is, how it is put into a question). One of the windows has `way`: two of them can only
# stand in one question when the way is the same.

ONE = {'way': 'one', 'from': 100, 'to': 131}
MONTHS = {'way': 'months', 'y': 2016, 'm': 6, 'n': 2}
YEAR = {'way': 'year', 'y': 2016}
STEPS = {'way': 'steps', 'A': 100, 'B': 131, 'S': 16, 'L': 16, 'end': 'cut'}


def put(name, v):
    def act(q, r):
        q[name] = v
    return act


def in_windows_of(way, **change):
    def act(q, r):
        if not q.get('windows are faulty'):
            q['windows'], q['windows are faulty'] = dict(way), True
        steps = q['windows'].get('B', 0) - q['windows'].get('A', 0)
        q['windows'].update({name: v(steps) if callable(v) else v for name, v in change.items()})
    act.way = way['way']
    return act


def in_sensor(change):
    def act(q, r):
        change(r.choice(q['sensors']))
    return act


def in_line(band, place, v):
    return in_sensor(lambda sensor: sensor[band][-1].__setitem__(place, v))


def in_limits(place, v):
    return in_sensor(lambda sensor: sensor['limits'].__setitem__(place, v))


def in_one_of(name, place, v):
    """In one image or map: the member `place`, or with None any member of its last list."""
    def act(q, r):
        one = r.choice(q[name])
        if place is None:
            one[-1][r.randrange(len(one[-1]))] = v
        else:
            one[place] = v
    return act


def in_quality(v):
    def act(q, r):
        qualities = r.choice(q['images'])[2]
        qualities[r.randrange(len(qualities))] = v
    return act


def five_masks(q, r):
    which = r.randrange(len(q['sensors']))
    more = 5 - len(q['sensors'][which]['masks'])
    q['sensors'][which]['masks'] += [1] * more
    for image in q['images']:
        if image[1] == which + 1:
            image[2] += [0] * more


def four_lines(band):
    return in_sensor(lambda sensor: sensor[band].extend(['forth', 1, 0, 1] for _ in range(4 - len(sensor[band]))))


def repeated(name, count):
    def act(q, r):
        q[name] = [q[name][i % len(q[name])] for i in range(count)]
    return act


OF_WINDOW = [('Window', what, in_windows_of(way, **change)) for what, way, change in (
    ('`from` -1', ONE, {'from': -1}), ('`to` after the last day', ONE, {'to': LAST_DAY + 1}), ('`from` after the last day', ONE, {'from': LAST_DAY + 1, 'to': LAST_DAY + 2}), ('`to` before `from`', ONE, {'to': 99}),
    ('year 1969', MONTHS, {'y': 1969}), ('year 2200', MONTHS, {'y': 2200}), ('month 0', MONTHS, {'m': 0}), ('month 13', MONTHS, {'m': 13}), ('December 2199', MONTHS, {'y': 2199, 'm': 12}),
    ('July 1969', YEAR, {'y': 1969}), ('July 2199', YEAR, {'y': 2199}), ('July 2200', YEAR, {'y': 2200}),
    ('A -1', STEPS, {'A': -1}), ('A after the last day', STEPS, {'A': LAST_DAY + 1, 'B': lambda steps: LAST_DAY + 1 + steps}), ('B after the last day', STEPS, {'B': LAST_DAY + 1}), ('B before A', STEPS, {'B': 99}), ('S 0', STEPS, {'S': 0}), ('S 367', STEPS, {'S': 367}),
    ('B after the last day and no window ends there', STEPS, {'A': LAST_DAY - 5, 'B': LAST_DAY + 1, 'L': 1}), ('L 0', STEPS, {'L': 0}), ('L 367', STEPS, {'L': 367}), ('the last window ends after the last day', STEPS, {'A': lambda steps: LAST_DAY - 3 - steps, 'B': LAST_DAY - 3, 'L': 30, 'end': 'whole'}))]
OF_NUMBER = [('Size', what, in_windows_of(way, **change)) for what, way, change in (
    ('no month', MONTHS, {'n': 0}), ('-1 months', MONTHS, {'n': -1}), ('1,001 months', MONTHS, {'n': 1001}), ('1,001 steps', STEPS, {'A': 100, 'B': 1100, 'S': 1}), ('1,001 steps, some left out', STEPS, {'A': 100, 'B': 1100, 'S': 1, 'end': 'fit'}))]
SCALE = [('Scale', f'{name} {v}', put(name, v)) for name in ('a', 'b') for v in (0, E9 + 1)]
HUGE, E12, E13 = 10**16 + 1, 10**12, 10**13


FAULTS_OF_IMAGES = OF_WINDOW + [('Zone', 'zone -721', put('zone', -721)), ('Zone', 'zone 841', put('zone', 841))] + OF_NUMBER + [
    ('Size', 'no sensor', put('sensors', [])), ('Size', '9 sensors', lambda q, r: q.update(sensors=json.loads(json.dumps((q['sensors'] * 9)[:9])))), ('Size', '5 masks', five_masks), ('Size', '4 lines for p', four_lines('p')),
    ('Size', '4 lines for q', four_lines('q')), ('Size', '10,001 images', repeated('images', 10_001)),
    ('Sensor', 'mask -1', in_sensor(lambda sensor: sensor['masks'].__setitem__(0, -1))), ('Sensor', 'mask 65,536', in_sensor(lambda sensor: sensor['masks'].__setitem__(-1, 65_536))),
    ('Sensor', 'm 0', in_line('p', 1, 0)), ('Sensor', 'm too large', in_line('q', 1, E9 + 1)), ('Sensor', 'c too small', in_line('p', 2, -E12 - 1)), ('Sensor', 'c too large', in_line('q', 2, E12 + 1)),
    ('Sensor', 'd 0', in_line('q', 3, 0)), ('Sensor', 'd too large', in_line('p', 3, E9 + 1)), ('Sensor', '`lo` too small', in_limits(0, -E12 - 1)), ('Sensor', '`hi` too large', in_limits(1, E12 + 1)),
    ('Sensor', '`under` 0', in_limits(2, 0)), ('Sensor', '`under` too large', in_limits(2, E9 + 1)), ('Sensor', '`lo` above `hi`', in_limits(0, 10**6)), ('Sensor', 'sensor 0', in_one_of('images', 1, 0)), ('Sensor', 'a sensor after the last', in_one_of('images', 1, 10)),
    ('Sensor', 'sensor 0 and five quality numbers', lambda q, r: q['images'].append([5, 0, [0, None, 1, 2, 3], 1, 1])), ('Sensor', 'a sensor after the last and no quality number', lambda q, r: q['images'].append([5, 10, [], 1, 1])),
    ('Time', 'time -1', in_one_of('images', 0, -1)), ('Time', 'time too late', in_one_of('images', 0, LAST_TIME + 1)), ('Quality', 'quality -1', in_quality(-1)), ('Quality', 'quality 65,536', in_quality(65_536)),
    ('Value', 'p too large', in_one_of('images', 3, HUGE)), ('Value', 'q too small', in_one_of('images', 4, -HUGE)), ('Value', 'N too large', in_one_of('images', 4, [HUGE, 3])), ('Value', 'N too small', in_one_of('images', 3, [-HUGE, 149])),
    ('Value', 'e -1', in_one_of('images', 3, [1, -1])), ('Value', 'e 150', in_one_of('images', 4, [1, 150])),
    ('Value', 'e -1 and N missing', in_one_of('images', 4, [None, -1])), ('Value', 'e 150 and N missing', in_one_of('images', 3, [None, 150]))] + SCALE


def in_first_of(name, change):
    """The list `name` as it is, with a change of one member."""
    def act(q, r):
        change(r.choice(q[name]))
    return act


def in_quantities(v):
    def act(q, r):
        corner = r.choice(r.choice(r.choice(q['weather'])[1]))
        corner[r.randrange(len(corner))] = v
    return act


def other_side(side):
    def act(q, r):
        q['side'] = side
        for _, quantities in q['weather']:
            for corners in quantities:
                corners[:] = [(each * 25)[:side * side] for each in corners]
    return act


def in_trees(*trees):
    def act(q, r):
        q['trees'] = list(trees) + [[[5]]]
    return act


LEAF_TEXT = '1) root 1 1 5 (1) *\n'
FAULTS_OF_TREES = OF_WINDOW + OF_NUMBER + [
    ('Size', '401 scenes', repeated('scenes', 401)), ('Size', '`side` 0', other_side(0)), ('Size', '`side` 5', other_side(5)),
    ('Scene', 'a number of -1', in_one_of('scenes', None, -1)), ('Scene', 'a number of 65,536', in_one_of('scenes', None, 65_536)),
    ('Time', 'a scene at -1', in_one_of('scenes', 0, -1)), ('Time', 'a scene too late', in_one_of('scenes', 0, LAST_TIME + 1)), ('Time', 'weather at -1', lambda q, r: q['weather'][0].__setitem__(0, -1)), ('Time', 'weather too late', lambda q, r: q['weather'][-1].__setitem__(0, LAST_TIME + 1)),
    ('Time', 'two weather images at one time', lambda q, r: q['weather'].append(q['weather'][-1])), ('Time', 'weather not in order', lambda q, r: q['weather'].append([0, q['weather'][-1][1]])),
    ('Weather', 'a number too large', in_quantities(10**18 + 1)), ('Weather', 'a number too small', in_quantities(-10**18 - 1)),
    ('Place', '`right` -1', put('place', [-1, 5])), ('Place', '`right` too large', put('place', [E9 + 1, 5])), ('Place', '`up` -1', put('place', [5, -1])), ('Place', '`up` too large', put('place', [5, E9 + 1])),
    ('Tree', 'no tree', put('trees', [])), ('Tree', '1,001 trees', put('trees', [[[5]]] * 1001)), ('Tree', 'a tree without a node', in_trees([])), ('Tree', 'a node named twice', in_trees([[2, 0, 1, 1], [1]])), ('Tree', 'a node that nobody names', in_trees([[1], [2]])),
    ('Tree', 'a loop beside the tree', in_trees([[1], [2, 0, 1, 2], [3]])), ('Tree', 'a node that is not there', in_trees([[2, 0, 1, 3], [1], [2]])), ('Tree', 'a leaf too large', in_trees([[E9 + 1]])), ('Tree', 'a leaf too small', in_trees([[-E9 - 1]])),
    ('Tree', 'feature 26', in_trees([[26, 0, 1, 2], [1], [2]])), ('Tree', 'feature -1', in_trees([[-1, 0, 1, 2], [1], [2]])), ('Tree', 'a limit too large', in_trees([[2, 10**18 + 1, 1, 2], [1], [2]])),
    ('Tree', 'a text without its last newline', in_trees(LEAF_TEXT[:-1])), ('Tree', 'a text with a comment', in_trees('#\n' + LEAF_TEXT)), ('Tree', 'a text with an unknown name', in_trees('1) root 9 9 9 (9)\n  2) EVI <= 1 1 1 1 *\n  3) EVI > 1 1 1 1 *\n'))] + SCALE


def in_dates(**change):
    def act(q, r):
        q.update(change)
    return act


def many_dates(q, r):
    q.update(A=100, B=500, S=1)


FROM_IMAGES = [fault for fault in FAULTS_OF_IMAGES if fault[0] in ('Size', 'Sensor', 'Time', 'Quality', 'Value') and not hasattr(fault[2], 'way')]
FAULTS_OF_CROP = [('Dates', what, in_dates(**change)) for what, change in (
    ('A -1', {'A': -1}), ('A after the last day', {'A': LAST_DAY + 1, 'B': LAST_DAY + 1}), ('B after the last day', {'A': LAST_DAY - 5, 'B': LAST_DAY + 1}), ('B before A', {'A': 90, 'B': 89}), ('S 0', {'S': 0}), ('S 367', {'S': 367}), ('L 0', {'L': 0}), ('L 367', {'L': 367}),
    ('`before` -1', {'before': -1}), ('`before` 367', {'before': 367}), ('`after` -1', {'after': -1}), ('`after` 367', {'after': 367}))] + [
    ('Size', '401 dates', many_dates), ('Size', '10,001 MODIS images', repeated('modis', 10_001)), ('Size', '1,001 centres', repeated('centres', 1001)), ('Size', '257 classes in `leave`', put('leave', [7] * 257))] + [
    ('Size of the images', *fault[1:]) if fault[0] == 'Size' else fault for fault in FROM_IMAGES] + [
    ('Time of MODIS', 'MODIS at -1', in_one_of('modis', 0, -1)), ('Time of MODIS', 'MODIS too late', in_one_of('modis', 0, LAST_TIME + 1)),
    ('Value of MODIS or a centre', 'MODIS too large', in_one_of('modis', 1, E9 + 1)), ('Value of MODIS or a centre', 'MODIS too small', in_one_of('modis', 1, -E9 - 1))] + [
    ('Value of MODIS or a centre', f'{what} of a centre', in_one_of('centres', None, v)) for what, v in (('a number too large', HUGE), ('a number too small', -HUGE), ('N too large', [HUGE, 5]), ('e -1', [1, -1]), ('e 150', [1, 150]), ('e 150 without N', [None, 150]))] + [
    ('Quality of MODIS', 'a quality of -1', in_one_of('modis', 2, -1)), ('Quality of MODIS', 'a quality of 4', in_one_of('modis', 2, 4)), ('Quality of MODIS', '`fit to` -1', put('fit_to', -1)), ('Quality of MODIS', '`fit to` 4', put('fit_to', 4)),
    ('Class', 'class -1 of a centre', in_one_of('centres', 0, -1)), ('Class', 'class 256 of a centre', in_one_of('centres', 0, 256)), ('Class', 'class -1 in `leave`', put('leave', [3, -1])), ('Class', 'class 256 in `leave`', put('leave', [256])),
    ('Mark', '`mark` -1', put('mark', -1)), ('Mark', '`mark` 11', put('mark', 11)), ('Reach', '`reach` -1', put('reach', -1)), ('Reach', '`reach` 401', put('reach', 401)),
    ('Least', '`pairs` 1', put('pairs', 1)), ('Least', '`pairs` 401', put('pairs', 401)), ('Least', '`least` 0', put('least', 0)), ('Least', '`least` above the number of dates', put('least', 'all and one'))] + SCALE + [
    ('Scale', f'{name} {v}', put(name, v)) for name in ('c', 'd') for v in (0, E9 + 1)]


def in_heights(v):
    def act(q, r):
        q['heights'][r.randrange(5)] = v
    return act


FAULTS_OF_SLOPE = [('Height', 'a height of -1,001', in_heights(-1001)), ('Height', 'a height of 10,001', in_heights(10_001)),
                   ('Grid', '`per` 0', put('per', 0)), ('Grid', '`per` too large', put('per', E6 + 1)), ('Grid', '`degree` 0', put('degree', 0)), ('Grid', '`degree` too large', put('degree', 112_000_001)),
                   ('Latitude', 'north edge -60', put('edge', -60)), ('Latitude', 'north edge -60 and row -1', lambda q, r: q.update(edge=-60, row=-1)), ('Latitude', 'north edge 61', put('edge', 61)), ('Latitude', 'row -1', put('row', -1)), ('Latitude', 'the row after the last', lambda q, r: q.update(row=(q['edge'] + 60) * q['per'])),
                   ('Limit', '`top` 0', put('top', 0)), ('Limit', '`top` too large', put('top', E9 + 1)), ('Limit', '`under` 0', put('under', 0)), ('Limit', '`under` too large', put('under', E9 + 1))]
FAULTS_OF_LABEL = FAULTS_OF_SLOPE + [('Label', '`start` -1', put('start', -1)), ('Label', '`start` 256', put('start', 256)), ('Year', 'year 1969', put('y', 1969)), ('Year', 'year 2200', put('y', 2200)), ('Zone', 'zone -721', put('zone', -721)), ('Zone', 'zone 841', put('zone', 841)),
                   ('Size', '10,001 scenes', repeated('scenes', 10_001)), ('Time', 'time -1', in_one_of('scenes', 0, -1)), ('Time', 'time too late', in_one_of('scenes', 0, LAST_TIME + 1)), ('Value', '`cloud` -1', put('cloud', -1)), ('Value', '`cloud` too large', put('cloud', 10**8 + 1)),
                   ('Value', 'a share of -1', in_one_of('scenes', 1, -1)), ('Value', 'a share too large', in_one_of('scenes', 1, 10**8 + 1)), ('Value', 'QA60 -1', in_one_of('scenes', 2, -1)), ('Value', 'QA60 65,536', in_one_of('scenes', 2, 65_536))] + [
                   ('Value', f'band {name} {what}', in_one_of('scenes', place, v)) for name, place in (('3', 3), ('4', 4), ('8', 5)) for what, v in (('too large', E9 + 1), ('too small', -E9 - 1))]


def name_of(stage):
    """`Time of MODIS` is refused as `Time`."""
    return stage.split(' of ')[0]


def slots(faults):
    """The names in their order. Then each fault alone, and each beside each of the next name; each name, and each two names, at least 21 times."""
    order = list(dict.fromkeys(name for name, _, _ in faults))
    of = {name: [i for i, fault in enumerate(faults) if fault[0] == name] for name in order}

    def fit(i, k):
        first, second = faults[i][1], faults[k][1]
        ways = {getattr(faults[each][2], 'way', None) for each in (i, k)} - {None}
        no_window = first == 'December 2199' and second in ('no month', '-1 months')    # no window, so none ends too late
        few = first in ('B before A', 'S 0', 'S 367', 'B after the last day and no window ends there') and second.startswith('1,001 steps')
        no_dates = second == '401 dates' and first in ('A after the last day', 'B after the last day', 'B before A', 'S 0', 'S 367')
        return len(ways) < 2 and not no_window and not few and not no_dates

    found, names = [], []
    for name, after in zip(order, order[1:]):
        if name_of(name) != name_of(after):
            names.append((name, after))
    for those in [[(i,) for i in of[name]] for name in order] + [[(i, k) for i in of[name] for k in of[after] if fit(i, k)] for name, after in names]:
        found += those * -(-21 // len(those))
    return order, names, found


REFUSALS = {'trees': FAULTS_OF_TREES, 'crop': FAULTS_OF_CROP, 'slope': FAULTS_OF_SLOPE, 'label': FAULTS_OF_LABEL}
SLOTS = {kind: slots(faults) for kind, faults in REFUSALS.items()}
# Each fault alone.
ALONE = {'refused trees': [('trees', i) for i in range(len(FAULTS_OF_TREES))], 'refused crop': [('crop', i) for i in range(len(FAULTS_OF_CROP))],
         'refused slope': [('slope', i) for i in range(len(FAULTS_OF_SLOPE))] + [('label', i) for i in range(len(FAULTS_OF_LABEL))]}
KINDS = list(SLIPS) + list(ALONE)


def name_alone(kind, i):
    return f'{kind}: {REFUSALS[kind][i][0]}, {REFUSALS[kind][i][1]}'


SOME = {'trees': some_trees, 'crop': some_crop, 'slope': some_slope, 'label': some_label}


def refused(r, kind, slot):
    faults = REFUSALS[kind]
    q = json.loads(json.dumps(SOME[kind](r, full=True)))        # no list stands in two places
    for i in reversed(slot):
        faults[i][2](q, r)
    q.pop('windows are faulty', None)
    q = json.loads(json.dumps(q))
    if kind == 'crop':                                          # each centre has a number for each date
        n = max(1, (q['B'] - q['A']) // q['S'] + 1) if q['S'] > 0 else 3
        for centre in q['centres']:
            centre[1] = (sorted(centre[1], key=lambda v: not (type(v) is list and (v[0] is None or v[1] in (-1, 150)) or type(v) is not list and abs(v or 0) > 10**15 or type(v) is list and abs(v[0]) > 10**16)) * n)[:n]
        q['least'] = n + 1 if q['least'] == 'all and one' else min(q['least'], n)
    stages = [faults[i][0] for i in slot]
    return q, [' and '.join(stages) if len(stages) > 1 else stages[0] + ' alone'], {'refused': name_of(stages[0])}, [faults[i][1] for i in slot]


# ================================================ the ends of the ranges, the last of each list, several on one day
# A slip here is a change of the question, or None when it is made inside the second way. The answer to the changed
# question is what a program with this fault would give.

def each_in(name, change):
    """The question with `change` made to each member of a list. A member that becomes None is left out."""
    return lambda q: {**q, name: [new for new in map(change, q[name]) if new is not None]}


def number_in(name, place, old, new=None):
    """In the member `place` of each entry, itself a number or a list of numbers."""
    def change(entry):
        entry = list(entry)
        entry[place] = [new if v == old else v for v in entry[place]] if type(entry[place]) is list else new if entry[place] == old else entry[place]
        return entry
    return each_in(name, change)


def both_bands(old):
    return lambda q: number_in('images', 3, old)(number_in('images', 4, old)(q))


def without_last(name):
    return lambda q: {**q, name: q[name][:-1]}


def one_a_day(name, last=False):
    def change(q):
        found = {}
        for entry in q[name]:
            if last or entry[0] // DAY not in found:
                found[entry[0] // DAY] = entry
        return {**q, name: list(found.values())}
    return change


def in_weather(change):
    """`change(k, corners)` for each quantity k of each image."""
    return each_in('weather', lambda entry: [entry[0], [change(k, corners) for k, corners in enumerate(entry[1])]])


def quantity_before(k):
    return each_in('weather', lambda entry: [entry[0], entry[1][:k] + [entry[1][k - 1]] + entry[1][k + 1:]])


def is_put(name, old, new):
    return lambda q: {**q, name: new if q[name] == old else q[name]}


def band_is(i):
    return each_in('scenes', lambda scene: [scene[0], [None if v is None else v // 2 if k == i else v for k, v in enumerate(scene[1])]])


def heights_as(change):
    return lambda q: {**q, 'heights': [None if h is None or change(h) else h for h in q['heights']]}


def without_last_test(q):
    """The last mask of a sensor is not looked at when there is more than one."""
    q = json.loads(json.dumps(q))
    for sensor in q['sensors']:
        if len(sensor['masks']) > 1:
            sensor['masks'][-1] = 0
    for image in q['images']:
        if len(image[2]) > 1:
            image[2][-1] = 0
    return q


def without_last_line(band):
    return each_in('sensors', lambda sensor: {**sensor, band: sensor[band][:-1]})


def drop(name, when):
    return each_in(name, lambda entry: None if when(entry) else entry)


BIG = 10**16
ENDS = {
    'ends of trees': {
        'a stored 65,535 is missing': number_in('scenes', 1, 65_535), 'a stored 0 is missing': number_in('scenes', 1, 0), 'a stored 65,535 is 0': number_in('scenes', 1, 65_535, 0),
        'the mean of each day first': None, '`none` is not asked for the last quantity': None, '`none` is not asked for the first quantity': None, 'a missing corner with the weight 0 counts': None, 'a corner with the weight 0 stands for the others': None,
        'only the first number of a corner in the quantities 10 to 25': in_weather(lambda k, corners: [[corner[0]] * len(corner) for corner in corners] if k else corners),
        'only the first number of a corner in the last quantity': in_weather(lambda k, corners: [[corner[0]] * len(corner) for corner in corners] if k == 16 else corners),
        'the last number of a corner is left out': in_weather(lambda k, corners: [corner[:-1] + [None] if len(corner) > 1 else corner for corner in corners]),
        'a weather number of 0 is missing': in_weather(lambda k, corners: [[None if v == 0 else v for v in corner] for corner in corners]), 'a weather number below 0 is missing': in_weather(lambda k, corners: [[None if v is not None and v < 0 else v for v in corner] for corner in corners]),
        'a weather number of 10^18 is missing': in_weather(lambda k, corners: [[None if v == 10**18 else v for v in corner] for corner in corners]), 'a weather number of -10^18 is missing': in_weather(lambda k, corners: [[None if v == -10**18 else v for v in corner] for corner in corners]),
        'the last scene is left out': without_last('scenes'), 'the last weather image is left out': without_last('weather'), 'the first weather image is left out': lambda q: {**q, 'weather': q['weather'][1:]}, 'the last tree is left out': lambda q: {**q, 'trees': q['trees'][:-1] or q['trees']},
        'one scene for each day': one_a_day('scenes'), 'one weather image for each day': one_a_day('weather'), 'the last weather image of each day': one_a_day('weather', True), 'the scenes of one time count once': lambda q: {**q, 'scenes': list({time: [time, pixel] for time, pixel in q['scenes']}.values())},
        'a scene at time 0 is left out': drop('scenes', lambda entry: entry[0] == 0), 'a weather image at time 0 is left out': drop('weather', lambda entry: entry[0] == 0),
        **{f'half of {name}': band_is(i) for i, name in enumerate(('B1', 'B2', 'B3', 'B4', 'B5', 'B6', 'B7', 'T'))}, **{f'quantity {k + 9} is the one before': quantity_before(k) for k in range(1, 17)}},
    'ends of crop': {
        'a quality number of 65,535 is missing': number_in('images', 2, 65_535), 'a quality number of 0 is missing': number_in('images', 2, 0), 'a band of 0 is missing': both_bands(0), 'a band of 10^16 is missing': both_bands(BIG), 'an index of 0 is missing': None, 'an index of 1 is missing': None, 'an index of -1 is missing': None,
        'a filled 0 is missing': None, 'a distance of 0 is none': None, 'an own value is dropped with `mark` 10': None, 'a MODIS value of 0 is missing': number_in('modis', 1, 0), 'a MODIS value of 10^9 is missing': number_in('modis', 1, E9), 'a MODIS value of -10^9 is missing': number_in('modis', 1, -E9),
        'a MODIS value below 0 is missing': each_in('modis', lambda entry: [entry[0], None if entry[1] is not None and entry[1] < 0 else entry[1], entry[2]]), 'a MODIS quality of 0 is missing': number_in('modis', 2, 0), 'a MODIS quality of 3 is 2': number_in('modis', 2, 3, 2), 'a MODIS image without a quality is left out': drop('modis', lambda entry: entry[2] is None),
        'a 0 of a centre is missing': number_in('centres', 1, 0), 'a 10^16 of a centre is missing': number_in('centres', 1, BIG), 'a centre of class 0 is left out': drop('centres', lambda entry: entry[0] == 0), 'a centre of class 255 is left out': drop('centres', lambda entry: entry[0] == 255),
        '`fit to` 0 is 3': is_put('fit_to', 0, 3), '`fit to` 3 is 2': is_put('fit_to', 3, 2), '`reach` 0 is no limit': is_put('reach', 0, 400), '`before` 0 is 8': is_put('before', 0, 8), '`after` 0 is 1': is_put('after', 0, 1), '`mark` 10 is 0': is_put('mark', 10, 0),
        'the last image is left out': without_last('images'), 'the last MODIS image is left out': without_last('modis'), 'the last centre is left out': without_last('centres'), 'the last class of `leave` is left out': without_last('leave'), 'the last sensor has no image': drop('images', lambda entry: entry[1] == 8),
        'the last mask is not looked at': without_last_test, 'the last line of p is not used': without_last_line('p'), 'the last line of q is not used': without_last_line('q'), 'an image at time 0 is left out': drop('images', lambda entry: entry[0] == 0), 'a MODIS image at time 0 is left out': drop('modis', lambda entry: entry[0] == 0),
        'one image for each day': one_a_day('images'), 'the last image of each day': one_a_day('images', True), 'the mean of the images of each day first': None, 'one MODIS image for each day': one_a_day('modis'), 'the last MODIS image of each day': one_a_day('modis', True), 'the mean of the MODIS images of each day first': None},
    'ends of label': {
        'a height of 0 is missing': heights_as(lambda h: h == 0), 'a height below 0 is missing': heights_as(lambda h: h < 0), 'a height of -1,000 is missing': heights_as(lambda h: h == -1000), 'a height of 10,000 is missing': heights_as(lambda h: h == 10_000), 'a height below 0 is 0': lambda q: {**q, 'heights': [h and max(h, 0) for h in q['heights']]},
        'a latitude in the south is 0': None, 'a north edge of 0 is 60': is_put('edge', 0, 60), 'row 0 is row 1': lambda q: {**q, 'row': q['row'] or min(1, (q['edge'] + 60) * q['per'] - 1)}, 'the last row is the one before': lambda q: {**q, 'row': max(0, min(q['row'], (q['edge'] + 60) * q['per'] - 2))}, '`start` 0 is missing': is_put('start', 0, None), '`start` 255 is missing': is_put('start', 255, None),
        'a band of 0 is missing': each_in('scenes', lambda scene: scene[:3] + [v or None for v in scene[3:]]), 'a band of 10^9 is missing': each_in('scenes', lambda scene: scene[:3] + [None if v == E9 else v for v in scene[3:]]), 'a share of 0 is missing': number_in('scenes', 1, 0), 'a QA60 of 0 is missing': number_in('scenes', 2, 0),
        'a QA60 with another bit is not clear': each_in('scenes', lambda scene: [*scene[:2], scene[2] and 3_072, *scene[3:]]), '`cloud` 10^8 is 10^7': is_put('cloud', 10**8, 10**7), 'the largest index of 0 is missing': None, 'an index below 0 is missing': None, 'an index of 1 is missing': None, 'an index of -1 is missing': None,
        'the last scene is left out': without_last('scenes'), 'the first scene is left out': lambda q: {**q, 'scenes': q['scenes'][1:]}, 'one scene for each day': one_a_day('scenes'), 'the last scene of each day': one_a_day('scenes', True), 'the mean of the scenes of each day first': None,
        'the year is cut at day 84,005': drop('scenes', lambda scene: scene[0] >= (LAST_DAY + 1) * DAY)},
}
SLIPS.update({kind: list(slips) for kind, slips in ENDS.items()})


def ends_of_trees(r):
    start = r.choice([0, 0, r.randrange(3, 80_000), r.randrange(3, 80_000), r.randrange(3, 80_000)])
    times = []
    for _ in range(r.choice([1, 2, 2, 3])):
        times.append(r.choice([0, times[-1] if times else 0]) if not start and r.random() < 0.6 else (start + r.randrange(3)) * DAY + r.choice([5, 6, 10, 14, 18]) * 3_600_000)
    if len(times) > 1 and r.random() < 0.3:
        times[-1] = times[-2] + r.choice([0, 3_600_000])
    side = r.choice([1, 2, 2, 3])
    asked = r.sample(range(17), 5)
    special = r.random()
    if special < 0.2:
        asked[0] = r.choice([0, 16])
    steps = {time + r.randrange(-12, 12) * 3_600_000 for time in times for _ in range(r.choice([1, 3, 4, 5]))} | ({0} if not start else set())
    unit = r.choice([E9, E9, 1, 10**17])

    def number():
        return r.choice([0, 10**18, -10**18, *[r.randint(1, 9) * unit for _ in range(6)], -r.randint(1, 9) * unit])

    weather = [[time, [[[None if r.random() < 0.05 else number() for _ in range(side * side)] for _ in range(4)] if k in asked else [[7] * side**2] * 4 for k in range(17)]] for time in sorted(steps) if time >= 0]
    place, short = [share(r), share(r)], r.choice(['leave', 'leave', 'none'])
    if special < 0.3:                       # one corner of one quantity has no number
        corner = r.randrange(4)
        k = asked[0]
        if special < 0.2:
            place, short = [r.randint(1, E9 - 1), r.randint(1, E9 - 1)], 'none'
        else:
            place, short = [E9 * (1 - corner % 2), r.choice([E9 // 3, E9 // 2])], r.choice(['none', 'none', 'leave'])
        if r.random() < 0.5 or special < 0.2:
            for _, quantities in weather:
                for each in quantities:
                    each[:] = [[7 if v is None else v for v in numbers] for numbers in each]
        for _, quantities in weather:
            missing = [corner ^ 1, corner ^ 3] if special >= 0.2 and short == 'leave' else [corner]
            for i in missing:                   # with `leave`, only the corners with the weight 0 have a number
                quantities[k][i] = [None] * side**2
    scenes = [[time, [r.choice([0, 0, 65_535, 65_535, *[r.randrange(1, 65_535) for _ in range(5)], r.randrange(1, 9)]) for _ in range(8)]] for time in times]
    features = []
    for time, pixel in scenes:
        images = [each for t, each in weather if -HALF_DAY <= t - time < HALF_DAY]
        if images:
            features.append(features_of(pixel, [between([corner_of([each[k][i] for each in images]) for i in range(4)], *place, 'leave') or (E9, 1) for k in range(17)]))
    trees = []
    for _ in range(r.choice([2, 3, 3, 4])):
        nodes = [None]
        for own in range(3):                # three questions, one below the other
            some = r.choice(features or [[(1, 1)] * 26])
            feature = r.choice([*range(1, 9), *[k + 9 for k in asked] * 2])
            limit = some[feature][0] * E9 // some[feature][1] + r.choice([-1, 0, 0, 1, 1])
            nodes[-1] = [feature, max(-10**18, min(10**18, limit)), len(nodes), len(nodes) + 1]
            nodes += [[r.randrange(1, 10**7)], None] if r.random() < 0.5 else [None, [r.randrange(1, 10**7)]]
            if nodes[-1] is not None:       # the next question is at the last place: the two children change places
                nodes[-2], nodes[-1] = nodes[-1], None
                nodes[-3][2], nodes[-3][3] = nodes[-3][3], nodes[-3][2]
        nodes[-1] = [r.randrange(1, 10**7)]
        trees.append(nodes)
    return {'question': 'trees', 'windows': {'way': 'one', 'from': start, 'to': start + r.choice([1, 3, 3, 31])}, 'scenes': scenes, 'weather': weather, 'side': side, 'place': place, 'trees': trees, 'short': short, 'a': 1, 'b': r.choice([1, 1, 1000])}


def ends_of_crop(r):
    A = r.choice([0, 0, LAST_DAY - 48, r.randrange(20, 80_000)])
    n = 4 if A == LAST_DAY - 48 else r.choice([2, 3, 4, 5])
    dates = [A + 16 * i for i in range(n)]
    lines = [[r.choice(['forth', 'back']), r.choice([1, 2]), r.choice([0, 0, 1]), r.choice([1, 2, 3])] for _ in range(3)]
    sensors = [{'masks': [r.choice([1, 2, 65_535, 0]) for _ in range(r.choice([0, 2, 4]))], 'p': lines[:r.choice([0, 0, 1, 3])], 'q': lines[:r.choice([0, 0, 2])], 'limits': None} for _ in range(8)]
    q = {'question': 'crop', 'A': A, 'B': dates[-1] + r.choice([0, 0 if dates[-1] == LAST_DAY else 5]), 'S': 16, 'L': r.choice([16, 1, 366]) if r.random() < 0.4 else 16, 'end': 'whole', 'sensors': sensors, 'images': [], 'below': r.choice(['none', 'use']), 'zero': r.choice(['none', 'zero']), 'modis': [],
         'before': r.choice([0, 0, 8, 366]) if r.random() < 0.5 else 0, 'after': r.choice([0, 1, 1, 1, 8]), 'quality': r.choice(['median', 'worst']), 'fit_to': r.choice([0, 0, 1, 2, 2, 3, 3]), 'pairs': 2, 'mark': r.choice([0, 0, 3, 5, 10]), 'reach': r.choice([0, 0, 16, 400, 400]), 'single': 'copy', 'centres': [],
         'leave': r.choice([[], [0], [255], [7, 0], [3, 255], [255, 8]]), 'least': r.choice([1, 1, n]), 'a': r.choice([E6, 1000, 8]), 'b': 1}
    for d in dates:
        if r.random() < 0.65:
            for day in r.choice([[d], [d, d], [d, d, d + 1], [d, d, d, d + 2, d + 3]]):
                which = r.choice([1, 2, 8, 8])
                p, w = r.choice([(3, 1), (1, 1), (1, 1), (1, 0), (1, 0), (0, 1), (5, 3), (7, 1), (BIG, 1), (BIG, BIG), (1, 3), (3, BIG)])
                clear = r.random() < 0.75
                q['images'].append([day * DAY + r.choice([0, 0, r.randrange(DAY)]), which, [65_535 & ~mask if clear and r.random() < 0.3 or mask == 0 and r.random() < 0.6 else 0 if clear else r.choice([0, 1, 65_535]) for mask in sensors[which - 1]['masks']], p, w])
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            q['modis'].append([d * DAY + r.choice([0, 0, r.randrange(DAY)]), r.choice([0, 0, E9, -E9, 5000, 3000, -2000, 1]), r.choice([0, 0, 1, 2, 3, 3, 3, None])])
        if r.random() < 0.2:
            q['modis'].append([max(0, d + r.choice([1, -4])) * DAY, r.choice([0, 7000]), 0])
    q['c'], q['d'] = r.choice([(E6, 1), (8, 1)])
    raw = []
    answer_of_crop({**q, 'centres': []}, raw)
    for i in range(r.choice([1, 2, 3, 4])):
        same_as = r.random() < 0.3
        q['centres'].append([r.choice([0, 0, 255, 255, 8, 7]), [0 if v == (0, 1) and r.random() < 0.8 else as_centre(plus(v or (0, 1), (0 if same_as else r.choice([-1, 0, 1, 2]), 8)), 30) if r.random() < 0.85 else r.choice([0, 0, BIG, 1]) for v in raw]])
    return q


def ends_of_label(r):
    q = {**some_slope(r, r.choice([5, 5, 7])), 'question': 'label'}
    how = r.random()
    if how < 0.75:                          # heights at the ends, and a limit on one side of the slope
        few = r.choice([[0, 1, 50, 100], [-1000, -990, -900, -950], [10_000, 9_990, 9_900, 9_950], [-60, -20, 0, 30], [-1000, 10_000, 0, 5]])
        q['heights'] = [r.choice(few) for _ in range(5)]
        q.update(some_row(r, r.choice([1, 2, 3, 5, 1_200])))
        if r.random() < 0.5:                # the first or the last row, of few
            per, edge = r.choice([1, 2, 3]), r.choice([60, 60, 50, 20])
            q.update(per=per, edge=edge, row=r.choice([0, (edge + 60) * per - 1]))
        q['degree'] = 500 * q['per'] * r.choice([20, 90])
        _, west, east, south, north = q['heights']
        c = math.cos(math.radians(degrees(q)))
        t = (((east - west) / c)**2 + (north - south)**2) / (2 * q['degree'] / (1000 * q['per']))**2 * r.choice([0.6, 0.9, 0.999, 1.001, 1.1, 1.5])
        q['top'], q['under'] = max(1, min(E9, round(t * E6))), E6
    q.update(start=r.choice([5, 5, 5, 6, 0, 255]), y=r.choice([1970, 2199, 2199, 2022]), zone=r.choice([0, -720, 840]), cloud=r.choice([10**8, 10**8, 10**7, 1]), scenes=[])
    first = date(q['y'], 7, 1).toordinal() - EPOCH
    day = first
    for i in range(r.choice([1, 2, 3, 4, 5])):
        if not i or r.random() < 0.5:
            day = first + r.randrange(1, 363)
        b3, b4, b8 = r.choice([(5, 1, 1), (0, 1, 3), (1, 0, 5), (E9, E9, E9), (0, 3, 1), (3, E9, 1), (1, 1, E9), (1, 3, 0), (2, 17, 23), (4, 3, 5), (9, 7, 9), (3, 2, 2), (0, 9, 5)])
        q['scenes'].append([day * DAY + r.randrange(DAY // 2), r.choice([0, 0, 0, q['cloud'] - 1, 10**7 - 1, 10**8, None]), r.choice([0, 0, 0, 1023, 4096, 62_463, 65_535, None]), b3, b4, b8])
    return q


# ------------------------------------------------ large ones

def three_hours(count):
    """Weather every three hours from day 0 on."""
    return [[i * DAY // 8, [[[i % 7 * E9]] * 4] + [[[E9]] * 4] * 16] for i in range(count)]


def large_trees(count, weather, **more):
    return {'question': 'trees', 'windows': {'way': 'steps', 'A': 0, 'B': 620, 'S': 31, 'L': 31, 'end': 'cut'}, 'scenes': [[(i * 7919 % 625) * DAY + i * 60_000, [1, 1, 1, 1, 1 + i % 5, 1, 1, 1]] for i in range(count)], 'weather': three_hours(weather), 'side': 1, 'place': [E9 // 4, E9 // 2],
            'trees': [[[9, 3 * E9, 1, 2], [1_000_000], [2, E9 // 2, 3, 4], [2_250_000], [3_500_001]]], 'short': 'leave', 'a': 1, 'b': 1, **more}


def large_crop(dates=5, images=3, modis=5, centres=3, leave=1):
    return {'question': 'crop', 'A': 0, 'B': 16 * (dates - 1), 'S': 16, 'L': 16, 'end': 'whole', 'sensors': [{'masks': [], 'p': [], 'q': [], 'limits': None}], 'images': [[i * 7919 % (8 * dates) * 2 * DAY + i, 1, [], 1 + i % 7, 1 + i % 3] for i in range(images)], 'below': 'none', 'zero': 'none',
            'modis': [[i * 7907 % (16 * dates) * DAY, i % 9 * 1000, i % 4] for i in range(modis)], 'before': 8, 'after': 8, 'quality': 'median', 'fit_to': 3, 'pairs': 2, 'mark': 3, 'reach': 400, 'single': 'copy', 'centres': [[i % 200, [[(i * 31 + k) % 64, 7] for k in range(dates)]] for i in range(centres)],
            'leave': [201 + i % 50 for i in range(leave)], 'least': 1, 'a': E6, 'b': 1, 'c': E6, 'd': 1}


def large_label(scenes):
    return {'question': 'label', 'heights': [0, 0, 103, 0, 22], **REAL, 'edge': 60, 'row': 59_552, 'start': 5, 'y': 1970, 'zone': 0, 'cloud': 10**7, 'scenes': [[(200 + i % 300) * DAY, i % 11 * 10**6, 0, 5, 900 - i % 100, 1000 + i % 100] for i in range(scenes)]}


ONE_TREE = [[[1, 0, 1, 1], [5]]]
LARGE = [('400 scenes and 5,000 weather images', lambda: large_trees(400, 5000), None), ('401 scenes', lambda: large_trees(401, 5000), 'Size'), ('5,001 weather images', lambda: large_trees(400, 5001), 'Size'),
         ('5,001 weather images and a wrong window', lambda: large_trees(1, 5001, windows={'way': 'one', 'from': 5, 'to': 4}), 'Window'), ('5,001 weather images and a wrong band', lambda: large_trees(1, 5001, scenes=[[0, [65_536] * 8]]), 'Size'), ('5,000 weather images and a wrong tree', lambda: large_trees(2, 5000, trees=ONE_TREE), 'Tree'),
         ('400 dates', lambda: large_crop(400, 900, 900), None), ('10,000 images', lambda: large_crop(images=10_000), None), ('10,000 MODIS images', lambda: large_crop(modis=10_000), None), ('1,000 centres and 256 classes in `leave`', lambda: large_crop(centres=1000, leave=256), None), ('10,000 scenes for a label', lambda: large_label(10_000), None)]
KINDS += [*ENDS, 'large']
SOME.update({'ends of trees': ends_of_trees, 'ends of crop': ends_of_crop, 'ends of label': ends_of_label})
SECOND_WAY.update({'ends of trees': answer_of_trees, 'ends of crop': answer_of_crop, 'ends of label': answer_of_label})


# A start of each kind with a greenness on both sides of the two limits, with each `steep`, and with a slope that a
# program with coarse bounds would not decide. The last kind has the member `within`, which no question of the rule has.

STARTS, NEAR = 'starts', 'not decided'
GREENS = [None, 149_999, 150_000, 299_999, 300_000]
SLIPS[NEAR] = [f'start {start}, `green` {green}' for start in (5, 6, 'of another kind', None) for green in GREENS]
SLIPS[STARTS] = [f'{name}, steep {steep}' for name in SLIPS[NEAR] for steep in (0, 1, None)]
KINDS += [STARTS, NEAR]


def kind_of_start(q, answer):
    """Which start stands with which greenness."""
    return f"start {q['start'] if q['start'] in (5, 6, None) else 'of another kind'}, `green` {answer['green']}"


def some_start(r, turn, near=False):
    slopes, wanted = some_slope(r, 0), (0, 1, None)[turn // 20 % 3]
    while not near and steepness(slopes) != wanted:
        slopes = some_slope(r, 5 if wanted is not None else 6)
    first = date(2022, 7, 1).toordinal() - EPOCH
    start = [5, 6, r.choice([0, 1, 4, 7, 8, 12, 254, 255]), None][turn % 4]
    q = {**slopes, 'question': 'label', 'start': start, 'y': 2022, 'zone': 0, 'cloud': 10**7, 'scenes': []}
    top = GREENS[turn // 4 % 5]
    for green in [] if top is None else r.choice([[top], [top, top - 1], [r.randrange(-E6, top), top]]):
        q['scenes'].append([(first + r.randrange(364)) * DAY, 0, 0, r.choice([None, 0, E6]), E6 - green, E6 + green])
    if near:
        q['within'] = r.choice([6, 9, 12, 15, 18])
    return q


# ================================================ all together

def made(seed=1, count=2000, kind='trees'):
    """(question, cases, answer), all from this file."""
    asked = 0
    for turn in range(count):
        r = random.Random(f'{seed} {kind} {turn}')
        if kind in ALONE:
            of, i = ALONE[kind][turn % len(ALONE[kind])]
            question, _, answer, _ = refused(r, of, (i,))
            yield question, [name_alone(of, i)], answer
            continue
        if kind == 'large':
            if turn < len(LARGE):
                name, question, refusal = LARGE[turn]
                question = json.loads(json.dumps(question()))
                yield question, [name], {'refused': refusal} if refusal else SECOND_WAY[question['question']](question)
            continue
        if kind in ENDS:
            question = json.loads(json.dumps(SOME[kind](r)))
            answer = SECOND_WAY[kind](question)
            cases = []
            for name, change in ENDS[kind].items():
                SLIP[0] = None if change else name
                if SECOND_WAY[kind](change(question) if change else question) != answer:
                    cases.append(name)
            SLIP[0] = None
            yield question, cases, answer
            continue
        if kind in (STARTS, NEAR):
            question = json.loads(json.dumps(some_start(r, turn, kind == NEAR)))
            answer = answer_of_label(question)
            case = kind_of_start(question, answer)
            yield question, [f"{case}, steep {answer['steep']}"] if kind == STARTS else [case] if answer['reason'] == 5 else [], answer
            continue
        number = turn // 7 * 3 + turn % 7
        if turn % 7 < 3 and number < len(SLOTS[kind][2]):
            yield refused(r, kind, SLOTS[kind][2][number])[:3]
            continue
        question = SOME[kind](r, asked) if kind in ('slope', 'label') else SOME[kind](r)
        question = json.loads(json.dumps(question))
        asked += 1
        answer = SECOND_WAY[kind](question)
        cases = []
        for name in SLIPS[kind]:
            SLIP[0] = name
            if SECOND_WAY[kind](question) != answer:
                cases.append(name)
        SLIP[0] = None
        yield question, cases, answer


def questions(seed, count, answer, kind='trees'):
    """(question, answer(question), cases) for any function. Nothing is compared."""
    for question, cases, _ in made(seed, count, kind):
        yield question, answer(question), cases


def main():
    words = [word for word in sys.argv[1:] if not word.startswith('--')]
    seed, count = int(words[0]) if words else 1, int(words[1]) if len(words) > 1 else 2000
    kinds = [words[2]] if len(words) > 2 else KINDS
    if '--write' in sys.argv:
        for kind in kinds if len(words) > 2 else kinds[:-1]:
            for question, _, answer in made(seed, count, kind):
                print(json.dumps([question, answer]))
        return 0
    import image_chains_2
    bad = 0
    for kind in kinds:
        seen, reached, different = Counter(), Counter(), 0
        for question, cases, answer in made(seed, count, kind):
            seen.update(cases)
            reached['refused' if 'refused' in answer else 'answered'] += 1
            if image_chains_2.answer(question) != answer:
                different += 1
                if different < 3:
                    print('DIFFERENT', json.dumps(question)[:1500], image_chains_2.answer(question), answer)
        order, two, _ = SLOTS.get(kind, ([], [], []))
        wanted = SLIPS.get(kind, []) + [name_alone(*each) for each in ALONE.get(kind, [])] + [name + ' alone' for name in order] + [' and '.join(each) for each in two]
        seldom = [name for name in wanted if seen[name] * 2000 < 20 * count]
        if kind == 'large':
            wanted = [name for name, _, _ in LARGE]
            seldom = [name for name in wanted if not seen[name] and count >= len(LARGE)]
        print(f'{kind}, seed {seed}: {dict(reached)}, {different} different, {len(wanted)} cases, the rarest {min((seen[name], name) for name in wanted)}', flush=True)
        for name in wanted:
            if name in seldom or '--cases' in sys.argv:
                print(f'  {seen[name]:5} {name}' + ('   TOO SELDOM' if name in seldom else ''))
        bad += different + len(seldom)
    return bad > 0


if __name__ == '__main__':
    sys.exit(main())
