"""From pixels to watersheds, and from weeks to causes of a drought: a plain program for
experiments/coverage/drought/rule_2.md, with a function for each section.

The words take *in the outline* from rule_1.md, so it comes from rule_1.py here, with the
area of an outline and the rounding. An outline is [part, ...], a part [ring, ...], a ring
[(x, y), ...], with whole numbers. A missing figure is None, but where the words give a code.
"""
from collections import Counter
from fractions import Fraction
from math import ceil, floor

from rule_1 import (area_of, corners_of, edges_of, in_outline, nearest, note, one_of,
                    refuse_unless, whole)

FAR = 10**23


def check_corners(outlines):
    refuse_unless(all(whole(x, -FAR, FAR) and whole(y, -FAR, FAR)
                      for outline in outlines for x, y in corners_of(outline)), 'Corner')


def all_edges(outline):
    return [edge for part in outline for ring in part for edge in edges_of(ring)]


def side_ok(s):
    return whole(s, 2, 10**20) and s % 2 == 0


# ---------------------------------------------------------------- section 2

def enters(edge, west, south, east, north):
    """Whether the edge has a point strictly within the square. The point at t from 0 to 1 is
    p + t (q - p). Each side of the square is a strict limit for t."""
    (x1, y1), (x2, y2) = edge
    lows, highs = [], []
    for start, step in ((x1 - west, x2 - x1), (east - x1, x1 - x2),
                        (y1 - south, y2 - y1), (north - y1, y1 - y2)):
        # start + t step > 0
        if step == 0:
            if start <= 0:
                return False
        elif step > 0:
            lows.append(Fraction(-start, step))
        else:
            highs.append(Fraction(-start, step))
    return (all(low < 1 for low in lows) and all(high > 0 for high in highs)
            and all(low < high for low in lows for high in highs))


def pixels_of(x0, y0, s, down, across, watersheds, claim='each'):
    """For each watershed (places, touched), and its area in hundredths of a square metre."""
    one_of(claim, 'each', 'last')
    refuse_unless(side_ok(s) and whole(down, 1, 100_000) and whole(across, 1, 100_000)
                  and whole(x0, -FAR, FAR) and whole(y0, -FAR, FAR), 'Grid')
    check_corners(watersheds)
    refuse_unless(1 <= len(watersheds) <= 1_000_000, 'List')

    def around(outline):
        """The pixels of the grid that meet the box around the outline."""
        corners = corners_of(outline)
        if not corners:
            return []
        xs, ys = [x for x, _ in corners], [y for _, y in corners]
        rows = range(max(0, (y0 - max(ys)) // s - 1), min(down, (y0 - min(ys)) // s + 2))
        cols = range(max(0, (min(xs) - x0) // s - 1), min(across, (max(xs) - x0) // s + 2))
        return [(r, c) for r in rows for c in cols]

    inside = [{(r, c) for r, c in around(outline)
               if in_outline(x0 + c * s + s // 2, y0 - r * s - s // 2, outline)}
              for outline in watersheds]
    kept, taken = [], set()
    for mine in reversed(inside):
        note('pixels: a pixel in two watersheds', bool(mine & taken))
        kept.append(mine - taken if claim == 'last' else mine)
        taken |= mine
    kept.reverse()
    answer = []
    for outline, mine, by_centre in zip(watersheds, kept, inside):
        touched = 0
        if not mine:
            edges = all_edges(outline)
            mine = by_centre | {(r, c) for r, c in around(outline) if any(
                enters(edge, x0 + c * s, y0 - (r + 1) * s, x0 + (c + 1) * s, y0 - r * s)
                for edge in edges)}
            touched = int(bool(mine))
            note('pixels: touched', touched)
            note('pixels: touched, as a later one took its centres', touched and by_centre)
            note('pixels: none', not touched)
        else:
            note('pixels: inside')
        answer.append((sorted(r * across + c for r, c in mine), touched))
    return {'watersheds': answer, 'areas': [area_on_plane(o) for o in watersheds]}


def area_on_plane(outline):
    """10^-30 square metres to the nearest hundredth of a square metre."""
    return nearest(area_of(outline) / 10**28)


# ---------------------------------------------------------------- section 3

def turned(v, turn):
    return {'nearest': nearest, 'down': floor, 'up': ceil}[turn](v)


def figures(figure, G, group, value, second=None, weight=None, times=1, turn='nearest'):
    """`figure` is mean, ratio or median. The answer has the exact figure of each group, and
    the number that is given out. `weight` None is a weight of 1 for each."""
    one_of(figure, 'mean', 'ratio', 'median')
    one_of(turn, 'nearest', 'down', 'up')
    n = len(group)
    weight = [1] * n if weight is None else weight
    refuse_unless(n <= 10_000_000 and whole(G, 1, 1_000_000), 'Size')
    refuse_unless(all(whole(g, 1, G) for g in group), 'Group')
    refuse_unless(all(whole(w, 1, 1_000_000) for w in weight), 'Weight')
    values = list(value) + (list(second) if figure == 'ratio' else [])
    refuse_unless(all(v is None or whole(v, -10**12, 10**12) for v in values), 'Value')
    refuse_unless(whole(times, 1, 1_000_000), 'Times')
    assert len(value) == n == len(weight) and (figure != 'ratio' or len(second) == n)
    exact, given = [], []
    for g in range(1, G + 1):
        members = [i for i in range(n) if group[i] == g and value[i] is not None]
        if figure == 'ratio':
            members = [i for i in members if second[i] is not None]
        v = None
        if not members:
            note('figure: missing, no member')
        elif figure == 'mean':
            v = Fraction(sum(weight[i] * value[i] for i in members),
                         sum(weight[i] for i in members))
        elif figure == 'ratio':
            below = sum(second[i] for i in members)
            note('ratio: the second sum is 0', below == 0)
            note('ratio: the second sum is below 0', below < 0)
            if below > 0:
                v = Fraction(sum(value[i] for i in members), below)
        else:
            H = sum(weight[i] for i in members)
            for v in sorted({value[i] for i in members}):
                reached = 2 * sum(weight[i] for i in members if value[i] <= v)
                if reached >= H:
                    note('median: exactly half', reached == H)
                    break
        exact.append(v)
        given.append(v if v is None or figure == 'median' else turned(times * v, turn))
    return {'exact': exact, 'given': given}


# ---------------------------------------------------------------- section 4

KINDS = {'int16': (-32_767, 32_767, -32_768), 'uint16': (0, 65_534, 65_535)}


def stored(v, scale, kind, half='even', limit=None, side='below'):
    """The stored number, the word, and with a limit whether storing moves v across it."""
    one_of(kind, *KINDS)
    one_of(half, 'even', 'up')
    one_of(side, 'below', 'upto')
    refuse_unless(whole(scale, 1, 1_000_000), 'Scale')
    lowest, highest, missing = KINDS[kind]
    if v is None:
        note('stored: missing')
        return {'stored': missing, 'word': 'missing', 'moved': None if limit is None else 0}
    exact = Fraction(v) * scale
    k = floor(exact + Fraction(1, 2))
    if exact.denominator == 2:
        note('stored: exactly a half')
        if half == 'even' and k % 2:
            k -= 1
    word = 'kept'
    if k < lowest:
        k, word = lowest, 'low'
    elif k > highest:
        k, word = highest, 'high'
    note('stored: kept, though v is beyond the limit',
         word == 'kept' and not lowest <= exact <= highest)
    moved = None
    if limit is not None:
        back = Fraction(k, scale)
        note('stored: v is the limit', v == limit)
        note('stored: the number is the limit', back == limit)
        if side == 'below':
            moved = int((v < limit) != (back < limit))
        else:
            moved = int((v <= limit) != (back <= limit))
        note('stored: moved', moved)
        note('stored: moved by a lowest or highest number', moved and word != 'kept')
    return {'stored': k, 'word': word, 'moved': moved}


def read_back(number, scale, kind):
    return None if number == KINDS[kind][2] else Fraction(number, scale)


# ---------------------------------------------------------------- section 5

def near_square(edge, west, south, east, north, reach):
    """Whether the edge is at most `reach` from the closed square. If they do not meet, the
    nearest two points are an end of the edge and a point of the square, or a corner of the
    square and a point of the edge."""
    if meets(edge, west, south, east, north):
        return True
    for x, y in edge:
        dx, dy = max(west - x, x - east, 0), max(south - y, y - north, 0)
        if dx * dx + dy * dy <= reach * reach:
            note('mask: exactly at the reach', dx * dx + dy * dy == reach * reach)
            return True
    (x1, y1), (x2, y2) = edge
    dx, dy = x2 - x1, y2 - y1
    length2 = dx * dx + dy * dy
    for x, y in ((west, south), (east, south), (west, north), (east, north)):
        along = (x - x1) * dx + (y - y1) * dy
        if 0 < along < length2:           # else an end of the edge is the nearest
            off = (x - x1) * dy - (y - y1) * dx
            if off * off <= reach * reach * length2:
                note('mask: a corner of the square near the inside of an edge')
                return True
    return False


def meets(edge, west, south, east, north):
    """Whether the edge has a point in the square, sides included."""
    (x1, y1), (x2, y2) = edge
    low, high = Fraction(0), Fraction(1)
    for start, step in ((x1 - west, x2 - x1), (east - x1, x1 - x2),
                        (y1 - south, y2 - y1), (north - y1, y1 - y2)):
        # start + t step >= 0
        if step == 0:
            if start < 0:
                return False
        elif step > 0:
            low = max(low, Fraction(-start, step))
        else:
            high = min(high, Fraction(-start, step))
    return low <= high


def mask_of(outline, reach, x0, y0, s):
    """A square that holds a point of the outline either has its centre in the outline, or the
    way from the centre to that point meets an edge within the square. A point of the outline
    that is nearest to a square without one is on an edge. So the centre and the edges are
    enough."""
    refuse_unless(side_ok(s) and whole(x0, -FAR, FAR) and whole(y0, -FAR, FAR), 'Grid')
    check_corners([outline])
    refuse_unless(whole(reach, 0, 10**20), 'Reach')
    corners = corners_of(outline)
    refuse_unless(corners, 'No outline')
    xs, ys = [x for x, _ in corners], [y for _, y in corners]
    col = (min(xs) - reach - x0) // s
    row = (y0 - max(ys) - reach) // s
    across = -((x0 - max(xs) - reach) // s) - col
    down = -((min(ys) - reach - y0) // s) - row
    refuse_unless(down <= 100_000 and across <= 100_000, 'Size')
    note('mask: a part without pixels', down == 0 or across == 0)
    note('mask: a part that begins below 0', row < 0 or col < 0)
    edges = all_edges(outline)
    mask = []
    for r in range(row, row + down):
        for c in range(col, col + across):
            west, north = x0 + c * s, y0 - r * s
            by_edge = any(near_square(edge, west, north - s, west + s, north, reach)
                          for edge in edges)
            within = not by_edge and in_outline(west + s // 2, north - s // 2, outline)
            note('mask: within, far from all edges', within)
            note('mask: not near enough', not by_edge and not within)
            mask.append(int(by_edge or within))
    return {'row': row, 'col': col, 'down': down, 'across': across, 'mask': mask}


# ---------------------------------------------------------------- section 6

def map_from_tiles(size, tiles, row0, col0, down, across, mask, gap):
    """`tiles` is a list of (h, v, made, rows of values)."""
    refuse_unless(whole(size, 1, 10_000) and whole(down, 1, 100_000)
                  and whole(across, 1, 100_000) and whole(row0, -10**9, 10**9)
                  and whole(col0, -10**9, 10**9), 'Size')
    refuse_unless(len(mask) == down * across and all(whole(v, 0, 1) for v in mask), 'Mask')
    refuse_unless(whole(gap, -2**31, 2**31 - 1) and all(
        all(whole(n, -10**18, 10**18) for n in (h, v, made))
        and len(rows) == size and all(len(row) == size for row in rows)
        and all(whole(x, -2**31, 2**31 - 1) for row in rows for x in row)
        for h, v, made, rows in tiles), 'Tile')
    counts = {}
    for h, v, made, rows in tiles:
        if (h, v) in counts:
            note('tiles: a later one that is newer', made > counts[h, v][0])
            note('tiles: a later one that is older', made < counts[h, v][0])
            note('tiles: two made at the same time', made == counts[h, v][0])
        if (h, v) not in counts or made > counts[h, v][0]:
            counts[h, v] = made, rows
    values, missing = [], set()
    for k in range(down * across):
        R, C = row0 + k // across, col0 + k % across
        v, h = R // size, C // size
        note('tiles: a place below 0', R < 0 or C < 0)
        if not mask[k]:
            note('tiles: outside the mask')
            values.append(gap)
        elif (h, v) not in counts:
            missing.add((h, v))
            values.append(gap)
        else:
            values.append(counts[h, v][1][R - v * size][C - h * size])
            note('tiles: a value that is the gap', values[-1] == gap)
    note('tiles: several missing', len(missing) > 1)
    return {'values': values, 'missing': sorted(missing)}


# ---------------------------------------------------------------- section 7

def weeks_of_classes(labels, onset, crop, empty='missing'):
    """None without an onset. With crop 0 only `weeks`."""
    one_of(empty, 'missing', 'zero')
    refuse_unless(len(labels) == 25 and all(whole(v, 0, 3) for v in labels), 'Labels')
    refuse_unless(onset == -1 or whole(onset, 19, 43), 'Onset')
    refuse_unless(whole(crop, 0, 1), 'Crop')
    if onset == -1:
        note('weeks: no onset')
        return None
    if crop == 0:
        note('weeks: no cropland')
        return {'weeks': 44 - onset}
    count = labels[onset - 19:]
    note('weeks: a label before the onset', any(labels[:onset - 19]))
    strong = []
    for k in range(4):
        at_least = [v for v in count if v >= k]
        if at_least:
            strong.append(nearest(Fraction(1000 * sum(at_least), len(at_least))))
        else:
            note('weeks: no week of a class')
            strong.append(None if empty == 'missing' else 0)
    return {'weeks': len(count), 'in class': [count.count(k) for k in range(4)],
            'how often': [sum(v >= k for v in count) for k in range(4)], 'how strong': strong}


# ---------------------------------------------------------------- section 8

def class_of_index(index, v, limits):
    """The class from 1, or None when v is missing."""
    one_of(index, 'VCI', 'MAI', 'SPI')
    one_of(limits, 'script', 'manual')
    if index == 'SPI':
        if not -100_000 <= v <= 100_000:
            return None
        return 1 + sum(v <= top for top in (2000, 1500, 1000, 0, -1000, -1500, -2000))
    most = 100_000 if index == 'MAI' and limits == 'manual' else 10_000
    if not 0 <= v <= most:
        note('index: MAI above 100 percent is missing', index == 'MAI' and 10_000 < v <= 100_000)
        return None
    if index == 'VCI' and limits == 'manual':
        return 1 + (v < 6000) + (v < 4000)
    first, second = {('VCI', 'script'): (6000, 4000), ('MAI', 'script'): (5000, 2500),
                     ('MAI', 'manual'): (7500, 5000)}[index, limits]
    return 1 + (v <= first) + (v <= second)


def most_frequent(index, values, limits='manual', empty='missing'):
    """(class, number of its values)."""
    one_of(empty, 'missing', 'worst')
    refuse_unless(1 <= len(values) <= 60, 'Windows')
    count = Counter(class_of_index(index, v, limits) for v in values)
    note('index: a missing value', count[None] > 0)
    del count[None]
    if not count:
        note('index: no value')
        return (0 if empty == 'missing' else 8 if index == 'SPI' else 3), 0
    most = max(count.values())
    best = [k for k in count if count[k] == most]
    note('index: equal classes', len(best) > 1)
    return max(best), most


def windows_with_a_one(flags):
    """*Trigger windows* and *dry windows*."""
    return sum(flags)


def class_of_sown(percent):
    """Of the area sown in percent of the usual one, exact, or None."""
    if percent is None or percent > 50:
        return 1
    return 2 if percent > Fraction(333, 10) else 3


# ---------------------------------------------------------------- section 9

# (dry, scanty, spi) in the order of the words
TRIGGERS = [(0, 0, 1), (1, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 0), (0, 1, 1), (0, 1, 0)]
LEVELS = [1, 0, 2]        # moderate, normal, severe
MISSING_SPI = -1_000_000


def level_of_vci(v):
    return 0 if v == -1 else 2 if v < 4000 else 1 if v < 6000 else 0


def level_of_mai(v):
    return 0 if v == -1 else 2 if v <= 5000 else 1 if v <= 7500 else 0


def level_of_sown(sown, usual):
    if sown == -1 or usual in (-1, 0):
        note('sown: missing, or a usual area of 0')
        return 0
    note('sown: exactly three quarters', 4 * sown == 3 * usual)
    note('sown: exactly 85 percent', 20 * sown == 17 * usual)
    return 2 if 4 * sown <= 3 * usual else 1 if 20 * sown < 17 * usual else 0


def class_of_window(levels):
    if levels.count(2) >= 2 and 0 not in levels:
        return 3
    return 2 if 3 - levels.count(0) >= 2 else 1


def causes(onset, crop, dry, scanty, spi, vci, mai, sown, usual, least=6, top=3):
    """'not known', or the drought weeks and more. A cause is (class, (dry, scanty, spi),
    (VCI, MAI, area sown))."""
    refuse_unless(all(len(x) == 22 for x in (dry, scanty, spi, vci, mai)), 'Windows')
    refuse_unless(onset == -1 or whole(onset, 19, 43), 'Onset')
    refuse_unless(all(whole(v, 0, 1) for v in [crop, *dry, *scanty]), 'Flag')
    refuse_unless(all(v == MISSING_SPI or whole(v, -100_000, 100_000) for v in spi)
                  and all(whole(v, -1, 10_000) for v in vci)
                  and all(whole(v, -1, 100_000) for v in mai)
                  and whole(sown, -1, 10**17) and whole(usual, -1, 10**17), 'Value')
    refuse_unless(whole(least, 0, 25), 'Least')
    refuse_unless(whole(top, 1, 22), 'Top')
    if onset == -1 or crop == 0:
        note('causes: not known')
        return 'not known'
    area = level_of_sown(sown, usual)
    counted = {}          # start week: cause
    for k in range(22):
        triggers = dry[k], scanty[k], int(spi[k] != MISSING_SPI and spi[k] < -1500)
        note('causes: SPI is -1,500', spi[k] == -1500)
        if any(triggers) and 19 + k < onset:
            note('causes: a trigger before the onset')
        elif any(triggers):
            levels = level_of_vci(vci[k]), level_of_mai(mai[k]), area
            counted[19 + k] = class_of_window(levels), triggers, levels
            note('causes: two severe levels and a normal one',
                 levels.count(2) == 2 and 0 in levels)
    labels = [max([counted[start][0] for start in range(week - 3, week + 1) if start in counted],
                  default=0) for week in range(19, 44)]
    weeks = sum(label >= 2 for label in labels[onset - 19:])
    answer = {'labels': labels, 'drought weeks': weeks, 'drought year': int(weeks >= least)}
    note('causes: exactly the least', weeks == least)
    if weeks < least:
        note('causes: no drought year')
        return answer

    def order(item):
        (cls, triggers, levels), windows = item
        return -windows, -cls, TRIGGERS.index(triggers), [LEVELS.index(v) for v in levels]
    for name, classes in (('moderate and severe', (2, 3)), ('mild', (1,))):
        count = Counter(cause for cause in counted.values() if cause[0] in classes)
        items = sorted(count.items(), key=order)
        note('causes: an empty list', not items)
        note('causes: more than top', len(items) > top)
        for (a, na), (b, nb) in zip(items, items[1:]):
            if na == nb:
                note('causes: settled by class', a[0] != b[0])
                note('causes: settled by triggers', a[0] == b[0] and a[1] != b[1])
                note('causes: settled by VCI', a[:2] == b[:2] and a[2][0] != b[2][0])
                note('causes: settled by MAI', a[:2] == b[:2] and a[2][0] == b[2][0])
        answer[name] = {'list': items[:top], 'windows': sum(count.values()),
                        'different': len(items)}
    return answer


def as_text(cause):
    cls, triggers, levels = cause
    names = [name for name, on in zip(('dry spell', 'scanty rain', 'SPI'), triggers) if on]
    words = ('normal', 'moderate', 'severe')
    return (f"{('mild', 'moderate', 'severe')[cls - 1]}: {' + '.join(names)}; "
            + ', '.join(f'{name} {words[v]}'
                        for name, v in zip(('VCI', 'MAI', 'area sown'), levels)))
