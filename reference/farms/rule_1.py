"""The outline of a tehsil, its farms and their crops: a plain program for
experiments/coverage/farms/rule_1.md, with a function for each section.

Whole numbers are int, quotients are Fraction, and nothing is ever a float. A missing number is
M = -10^18, as in the words. Every function that can refuse raises Refused with the reason of
the words. A name of an argument that the words do not have is a ValueError.
"""
from collections import Counter
from datetime import date, timedelta
from fractions import Fraction

M = -10**18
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
    if value not in allowed:
        raise ValueError(f'{value!r} is not one of {allowed}')


# ---------------------------------------------------------------- section 1

DAY = 86_400


def whole(v, low, high):
    return type(v) is int and low <= v <= high


def whole_or_missing(v, low, high):
    return whole(v, low, high) or (type(v) is int and v == M)


def day_number(when):
    """The days from 1 January 1970 to a date."""
    return (when - date(1970, 1, 1)).days


def date_of(day):
    return date(1970, 1, 1) + timedelta(days=day)


# ---------------------------------------------------------------- section 2

MOST_WIDTH = 10**12
MOST_X = 180 * 10**15
MOST_Y = 90 * 10**15


def edges_of(ring):
    """Each corner with the next one, and the last with the first."""
    return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]


def is_on(point, edge):
    (x, y), ((x1, y1), (x2, y2)) = point, edge
    in_line = (x2 - x1) * (y - y1) == (y2 - y1) * (x - x1)
    return in_line and min(x1, x2) <= x <= max(x1, x2) and min(y1, y2) <= y <= max(y1, y2)


def crosses(point, edge):
    """Whether the ray from the point to the east crosses the edge. The point is on no edge."""
    (x, y), ((x1, y1), (x2, y2)) = point, edge
    if (y1 > y) == (y2 > y):
        return False
    note('tehsil: a ray through a corner', y in (y1, y2))
    return x1 + Fraction((y - y1) * (x2 - x1), y2 - y1) > x


def is_in_ring(point, ring):
    return sum(crosses(point, edge) for edge in edges_of(ring)) % 2 == 1


def is_in_part(point, part):
    return sum(is_in_ring(point, ring) for ring in part) % 2 == 1


def is_land(point, watersheds):
    if any(is_on(point, edge) for shed in watersheds for part in shed for ring in part
           for edge in edges_of(ring)):
        note('tehsil: a point on an edge')
        return True
    return any(is_in_part(point, part) for shed in watersheds for part in shed)


def blocked_heights(edge, x, t):
    """For squares with their centre at this x: the centres (x, y) whose square meets the edge
    are those with low <= y <= high. None if there are none."""
    (x1, y1), (x2, y2) = sorted(edge)
    if x2 < x - t or x1 > x + t:
        return None
    if x1 == x2:
        heights = [y1, y2]
    else:                 # the ends of the piece of the edge that lies between the two sides
        heights = [y1 + Fraction((y2 - y1) * (at - x1)) / (x2 - x1)
                   for at in (max(x1, x - t), min(x2, x + t))]
    return min(heights) - t, max(heights) + t


def lines_of(edge, t):
    """The lines y = a * x + b on which `low` and `high` of blocked_heights lie."""
    (x1, y1), (x2, y2) = sorted(edge)
    lines = [(0, min(y1, y2) - t), (0, max(y1, y2) + t)]
    if x1 != x2 and y1 != y2:
        a = Fraction(y2 - y1, x2 - x1)
        side = t if a > 0 else -t
        lines += [(a, y1 - a * (x1 + side) - t), (a, y1 - a * (x1 - side) + t)]
    return lines


def some_free_square(point, watersheds, t):
    """Whether a free square contains the point, which is not on the land.

    A square that meets no edge is all land or all not land. It contains the point, so it is
    not land. So a square with the point in it is free exactly when it meets no edge.

    The centres of the squares with the point in it are the box from px - t to px + t and from
    py - t to py + t. The free centres in it have only such free centres around them, as the
    squares and the edges have their borders. So if there is one there is a strip of them, and
    it need not be looked for at the places of x where the lines above begin, end or cross.
    Between two such places next to each other nothing changes, so one x is enough."""
    if t == 0:
        return True
    px, py = point
    edges = [e for shed in watersheds for part in shed for ring in part for e in edges_of(ring)
             if min(e[0][0], e[1][0]) <= px + 2 * t and max(e[0][0], e[1][0]) >= px - 2 * t
             and min(e[0][1], e[1][1]) <= py + 2 * t and max(e[0][1], e[1][1]) >= py - 2 * t]
    places = {px - t, px + t}
    for (x1, _), (x2, _) in edges:
        places |= {x1 - t, x1 + t, x2 - t, x2 + t}
    lines = sorted({(0, py - t), (0, py + t)} | {line for e in edges for line in lines_of(e, t)})
    for i, (a, b) in enumerate(lines):
        for c, d in lines[i + 1:]:
            if a != c:
                places.add(Fraction(d - b) / (a - c))
    places = sorted(x for x in places if px - t <= x <= px + t)
    for before, after in zip(places, places[1:]):
        x = Fraction(before + after, 2)
        blocked = sorted(h for h in (blocked_heights(e, x, t) for e in edges) if h)
        reached = py - t              # all heights from py - t to here are blocked
        for low, high in blocked:
            if low > reached:
                break
            note('tehsil: blocks that only touch', low == reached > py - t)
            reached = max(reached, high)
        if reached < py + t:
            return True
    return False


def tehsil(watersheds, t, points):
    """1 on the land, 2 in a gap that is closed, 0 outside, for each point."""
    refuse_unless(whole(t, 0, MOST_WIDTH), 'Width')
    refuse_unless(len(watersheds) > 0, 'Empty')
    refuse_unless(all(len(shed) > 0 for shed in watersheds)
                  and all(len(part) > 0 for shed in watersheds for part in shed)
                  and all(len(ring) >= 3 for shed in watersheds for part in shed for ring in part), 'Shape')

    def on_earth(corner):
        return whole(corner[0], -MOST_X, MOST_X) and whole(corner[1], -MOST_Y, MOST_Y)
    refuse_unless(all(on_earth(c) for shed in watersheds for part in shed for ring in part for c in ring), 'Corner')
    refuse_unless(all(on_earth(p) for p in points), 'Point')
    answer = []
    for point in points:
        if is_land(point, watersheds):
            answer.append(1)
        elif some_free_square(point, watersheds, t):
            answer.append(0)
        else:
            answer.append(2)
    return answer


# ---------------------------------------------------------------- section 3

def larger_first(v):
    """A key to sort by: the larger number first, and a missing one after every number."""
    return (1, 0) if v == M else (0, -v)


def farms(records, cut, blank):
    """records: (farm, inside, when, sure, area)."""
    one_of(cut, 0, 1)
    one_of(blank, 'drop', 'one')
    refuse_unless(all(whole(r[0], 0, 10**9) for r in records), 'Farm')
    refuse_unless(all(whole(r[1], 0, 1) for r in records), 'Inside')
    refuse_unless(all(whole_or_missing(r[2], -10**12, 10**12) and whole_or_missing(r[3], 0, 10**18)
                      and whole_or_missing(r[4], 0, 10**18) for r in records), 'Value')
    left = [i for i in range(len(records)) if cut == 0 or records[i][1] == 1]
    left_out = 0
    if blank == 'drop':
        left_out = sum(records[i][0] == 0 for i in left)
        left = [i for i in left if records[i][0] != 0]
    of_farm = {}
    for i in left:
        of_farm.setdefault(records[i][0], []).append(i)
    kept = [0] * len(records)
    for places in of_farm.values():
        def order(i):
            _, _, when, sure, area = records[i]
            return larger_first(when), larger_first(sure), larger_first(area), i
        first, *others = sorted(places, key=order)
        kept[first] = 1
        for i in others[:1]:
            same = [records[first][f] == records[i][f] for f in (2, 3, 4)]
            note('farms: settled by when', not same[0])
            note('farms: settled by sure', same[0] and not same[1])
            note('farms: settled by area', all(same[:2]) and not same[2])
            note('farms: settled by the place', all(same))
            note('farms: a number before a missing one',
                 any(records[i][f] == M != records[first][f] for f in (2, 3, 4)))
            note('farms: two missing ones are equal', records[first][2] == M == records[i][2])
    return {'kept': kept, 'twice': sum(len(p) > 1 for p in of_farm.values()), 'left_out': left_out}


# ---------------------------------------------------------------- section 4

FIRST_TIME = -2_208_988_800
LAST_TIME = 4_102_444_799
MOST_SHIFT = 50_400
# The times are of 1900 to 2099, so 1899 is the first crop year that is met and 2099 the last.
# One more on each side shows that none is forgotten.
JULY = {y: day_number(date(y, 7, 1)) for y in range(1898, 2102)}


def begin_of(year, shift):
    return JULY[year] * DAY - shift


def is_time(v):
    return whole(v, FIRST_TIME, LAST_TIME)


def year_and_overlap(start, end, shift):
    """The crop year with the largest overlap, the earlier among equals. None if there is none."""
    if end <= start:
        note('crop year: no year')
        return None
    overlaps = {y: min(end, begin_of(y + 1, shift)) - max(start, begin_of(y, shift)) for y in range(1898, 2101)}
    most = max(overlaps.values())
    years = [y for y in overlaps if overlaps[y] == most]
    note('crop year: equal overlaps', len(years) > 1)
    note('crop year: a period in more than two years', sum(v > 0 for v in overlaps.values()) > 2)
    note('crop year: the year before 1900', years[0] == 1899)
    note('crop year: the leap year is longer', most == 366 * DAY)
    return years[0], most


def crop_year(start, end, shift):
    """(year, overlap), or None when there is no year."""
    refuse_unless(is_time(start) and is_time(end), 'Time')
    refuse_unless(whole(shift, -MOST_SHIFT, MOST_SHIFT), 'Shift')
    return year_and_overlap(start, end, shift)


# ---------------------------------------------------------------- section 5

def crops(predictions, shift, first):
    """predictions: (farm, start, end, c1, c2, c3, s1, s2, s3).
    Lines: (farm, year, place from 1, c1, c2, c3, s1, s2, s3, first day, last day, overlap, how many)."""
    one_of(first, 'long', 'sure')
    refuse_unless(whole(shift, -MOST_SHIFT, MOST_SHIFT), 'Shift')
    refuse_unless(all(whole(p[0], 0, 10**9) for p in predictions), 'Farm')
    refuse_unless(all(is_time(p[1]) and is_time(p[2]) for p in predictions), 'Time')
    refuse_unless(all(whole(c, 0, 10**9) for p in predictions for c in p[3:6]), 'Crop')
    refuse_unless(all(whole_or_missing(s, 0, 10**18) for p in predictions for s in p[6:9]), 'Sure')
    groups = {}
    for place, (farm, start, end, c1, _, _, s1, _, _) in enumerate(predictions, 1):
        note('crops: farm 0', farm == 0)
        note('crops: no first crop', c1 == 0)
        note('crops: end is start', end == start)
        note('crops: end before start', end < start)
        if farm != 0 and c1 != 0 and end > start:
            year, overlap = year_and_overlap(start, end, shift)
            if first == 'long':
                order = -overlap, larger_first(s1), start, place
            else:
                order = larger_first(s1), -overlap, start, place
            groups.setdefault((farm, year), []).append((order, overlap))
    lines = []
    for (farm, year), group in sorted(groups.items()):
        group.sort()
        order, overlap = group[0]
        if len(group) > 1:
            same = [a == b for a, b in zip(order, group[1][0])]
            note('crops: settled by the first number', not same[0])
            note('crops: settled by the second number', same[0] and not same[1])
            note('crops: settled by the start', all(same[:2]) and not same[2])
            note('crops: settled by the place', all(same[:3]))
            note('crops: a sureness before a missing one', group[1][0][:2].count((1, 0)) > order[:2].count((1, 0)))
        chosen = predictions[order[3] - 1]
        days = [(time + shift) // DAY for time in chosen[1:3]]
        note('crops: ends at midnight', (chosen[2] + shift) % DAY == 0)
        lines.append((farm, year, order[3], *chosen[3:9], *days, overlap, len(group)))
    return lines


# ---------------------------------------------------------------- section 6

FIRST_DAY = -25_567
LAST_DAY = 47_481


def windows(first, last):
    refuse_unless(whole(first, FIRST_DAY, LAST_DAY) and whole(last, FIRST_DAY, LAST_DAY), 'Day')
    made, s = [], first
    while s + 364 <= last:
        made.append((s, s + 364, date_of(s).year))
        s += 364
    note('windows: ends on the last day', bool(made) and s == last)
    note('windows: one day too short', s + 364 == last + 1)
    note('windows: last before first', last < first)
    note('windows: two in one calendar year', len({w[2] for w in made}) < len(made))
    dates = sorted({begin + 14 * i for begin, _, _ in made for i in range(27)})
    return {'windows': made, 'reached': s, 'dates': dates}
