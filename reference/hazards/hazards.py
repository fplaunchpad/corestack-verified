"""How rain, fire, wind and drought stress a forest: the rule in words, step by step.

Everything is a whole number or an exact fraction. No root is taken and no real number is
rounded by a machine: 1000 z is compared through its signed square (see `signed_square`), so
there is no error to bound.

    pixel(index, tree, green, way=..., ...)   sections 2, 3 and 5
    areas(end, watersheds, pixels)            section 4
    balance(years, rain, pet)                 section 7
    fire(frp, days, blank)                    section 8

Inputs and outputs are plain numbers, lists and dicts. Year 1 is at place 0 of a list. `Refused`
is raised where the rule refuses, with every reason that holds, in `reasons`.
"""
from fractions import Fraction

M = -1_000_000_000_000                     # missing
EVENT, NORMAL, NEITHER, UNKNOWN = 'event', 'normal', 'neither', 'unknown'


class Refused(Exception):
    def __init__(self, reasons):
        super().__init__('; '.join(reasons))
        self.reasons = reasons


def rounded(a, b):
    """R(a, b): the largest whole number that is at most a / b + 1/2, for b > 0."""
    return (2 * a + b) // (2 * b)


def within(v, low, high):
    return isinstance(v, int) and low <= v <= high


def all_within(values, low, high):
    return all(v == M or within(v, low, high) for v in values)


def refuse_if(*checks):
    """Each check is a reason and whether it holds."""
    reasons = [reason for reason, holds in checks if holds]
    if reasons:
        raise Refused(reasons)


# ---------------------------------------------------------------- section 2: what is refused
def limits_of_edge(way):
    return {0: (1, 10_000), 3: (1, 100_000_000)}.get(way, (-100_000_000, 100_000_000))


def check_pixel(index, tree, green, way, edge, spread, start, stop, end, reach, fill, latest, always, least):
    Y = len(index)
    refuse_if(('way', not within(way, 0, 3)))               # the other ranges depend on it
    refuse_if(
        ('number of years', not 1 <= Y <= 60),
        ('length of tree', len(tree) != Y),
        ('length of green', len(green) != Y + 1),
        ('value of index', not all_within(index, *((0, 10_000_000) if way == 0 else (-100_000_000, 100_000_000)))),
        ('value of tree', not all_within(tree, 0, 1)),
        ('value of green', not all_within(green, 0, 1_000_000)),
        ('edge', not within(edge, *limits_of_edge(way))),
        ('spread', not within(spread, 0, 1)),
        ('start', not within(start, 1, Y)),
        ('stop', not within(stop, 1, Y)),
        ('start after stop', start > stop),
        ('end', not within(end, 1, Y)),
        ('reach', not within(reach, 0, 10)),
        ('fill', not within(fill, 0, 1)),
        ('latest', not within(latest, 0, 1)),
        ('always', not within(always, 0, 1)),
        ('least', not within(least, 1, 60)))


# ---------------------------------------------------------------- step 1: the kind of a year
def signed_square(t):
    """t |t|. It grows with t, so two numbers stand in the same order as their signed squares."""
    return t * abs(t)


def squares_of_z(index, spread, start, stop):
    """The signed square of 1000 z for each year, an exact fraction. None where there is no z."""
    base = [x for x in index[start - 1:stop] if x != M]
    n, S, Q = len(base), sum(base), sum(x * x for x in base)
    D = n * Q - S * S
    if n == 0 or D == 0:
        return [None] * len(index)
    # z is (n x - S) times a root. This is the number under the root.
    under = Fraction(n - 1, n * D) if spread else Fraction(1, D)
    return [None if x == M else signed_square(1000 * (n * x - S)) * under for x in index]


def rounded_root(square):
    """R(t) for the real number t with this signed square: the largest whole number k with
    k - 1/2 at most t. It is found by halving between a number that is low enough and one that is not."""
    def low_enough(k):
        return signed_square(k - Fraction(1, 2)) <= square
    low, high = -1, 1
    while not low_enough(low):
        low *= 2
    while low_enough(high):
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if low_enough(middle):
            low = middle
        else:
            high = middle
    return low


def two_sided(value, limit):
    return EVENT if value > limit else NORMAL if -limit < value < limit else NEITHER


def kinds_and_z(index, way, edge, spread, start, stop):
    """The kind of each year, and R(1000 z) or M."""
    if way == 0:
        squares = squares_of_z(index, spread, start, stop)
        return ([UNKNOWN if q is None else two_sided(q, signed_square(edge)) for q in squares],
                [M if q is None else rounded_root(q) for q in squares])
    kinds = []
    for x in index:
        if x == M:
            kinds.append(UNKNOWN)
        elif way == 1:
            kinds.append(EVENT if x > edge else NORMAL)
        elif way == 2:
            kinds.append(EVENT if x < edge else NORMAL)
        else:
            kinds.append(two_sided(x, edge))
    return kinds, [M] * len(index)


# ---------------------------------------------------------------- steps 2 and 3: the forest
def forest_years(tree, end, reach, fill):
    """1 or 0 for the years 1 to `end`."""
    given = {year for year in range(1, end + 1) if tree[year - 1] == 1}
    result = []
    for year in range(1, end + 1):
        before = any(year - k in given for k in range(1, reach + 1))
        after = any(year + k in given for k in range(1, reach + 1))
        filled = (before and after) if fill else (before or after)
        result.append(int(year in given or filled))
    return result


def forest_period(forest, latest):
    """Length, first year and last year, or three times 0."""
    last = len(forest)
    if latest:
        last = max((year for year, f in enumerate(forest, 1) if f), default=0)
    if last == 0 or not forest[last - 1]:
        return [0, 0, 0]
    first = last
    while first > 1 and forest[first - 2]:
        first -= 1
    return [last - first + 1, first, last]


# ---------------------------------------------------------------- step 4: normal greenness
def normal_greenness(kinds, green, period, start, stop, always):
    """The sum S and the number c of the normal years."""
    _, first, last = period
    values = [green[year - 1] for year in range(start, stop + 1)
              if kinds[year - 1] == NORMAL and green[year - 1] != M
              and (always or first <= year <= last)]
    return sum(values), len(values)


# ---------------------------------------------------------------- step 6: the figures of an event
def band(g, S, c):
    """0 below 95% of S / c, 1 below 100%, 2 below 105%, else 3."""
    if 100 * g * c < 95 * S:
        return 0
    if g * c < S:
        return 1
    return 2 if 100 * g * c < 105 * S else 3


def figures(g, h, S, c):
    """Resistance, resilience and their classes."""
    d, u = g * c - S, h * c - S
    resistance = (1 if d >= 0 else -1) * rounded(1000 * S, max(abs(d), c))
    resistance_class = band(g, S, c) + 1
    if resistance_class > 1:
        return resistance, M, resistance_class, 0
    resilience = (1 if u >= 0 else -1) * rounded(1000 * max(abs(d), c), max(abs(u), c))
    if band(h, S, c) == 0:
        return resistance, resilience, 1, 1 if h <= g else 2
    return resistance, resilience, 1, band(h, S, c) + 2


# ---------------------------------------------------------------- steps 5 and 7, section 5
def mean_classes(states, resistance_classes, resilience_classes):
    ones = [a for s, a in zip(states, resistance_classes) if s == 4]
    twos = [b for s, b in zip(states, resilience_classes) if s == 4 and b != 0]
    if not ones:
        return [M, M]
    return [rounded(sum(ones), len(ones)), rounded(sum(twos), len(twos)) if twos else 0]


def pixel(index, tree, green, *, way, edge, spread, start, stop, end, reach, fill, latest, always, least):
    check_pixel(index, tree, green, way, edge, spread, start, stop, end, reach, fill, latest, always, least)
    kinds, z = kinds_and_z(index, way, edge, spread, start, stop)
    forest = forest_years(tree, end, reach, fill)
    period = forest_period(forest, latest)
    S, c = normal_greenness(kinds, green, period, start, stop, always)
    has_baseline = c >= least and S != 0
    states, rows = [], []
    for year in range(1, end + 1):
        g, h = green[year - 1], green[year]
        if not period[1] <= year <= period[2]:
            state = 0
        elif kinds[year - 1] == UNKNOWN:
            state = 1
        elif kinds[year - 1] in (NORMAL, NEITHER):
            state = 2
        elif not has_baseline or g == M or h == M:
            state = 3
        else:
            state = 4
        states.append(state)
        rows.append(figures(g, h, S, c) if state == 4 else (M, M, M, M))
    resistance, resilience, resistance_class, resilience_class = map(list, zip(*rows))
    return {'z': z, 'forest': forest, 'period': period,
            'baseline': rounded(S, c) if has_baseline else M, 'normal_years': c,
            'state': states, 'resistance': resistance, 'resilience': resilience,
            'resistance_class': resistance_class, 'resilience_class': resilience_class,
            'means': mean_classes(states, resistance_class, resilience_class)}


# ---------------------------------------------------------------- section 4: areas of a watershed
def possible(state, one, two):
    """Whether steps 5 and 6 can give this state with these two classes."""
    if state == 4:
        return (one == 1 and within(two, 1, 5)) or (within(one, 2, 4) and two == 0)
    return within(state, 0, 3) and one == two == M


def areas(end, watersheds, pixels):
    """Each pixel is (watershed or 0, area in cm2, states, resistance classes, resilience classes).
    For each watershed: for each year, m2 of the resistance classes 1 to 4, the resilience classes
    1 to 5 and the states 0 to 4."""
    refuse_if(('end', not within(end, 1, 60)), ('number of watersheds', not within(watersheds, 1, 1_000_000)))
    refuse_if(
        ('watershed of a pixel', not all(within(p[0], 0, watersheds) for p in pixels)),
        ('area of a pixel', not all(within(p[1], 1, 100_000_000_000) for p in pixels)),
        ('area in all', sum(p[1] for p in pixels) > 10**18),
        ('years of a pixel', not all(len(years) == end for p in pixels for years in p[2:])),
        ('result of a pixel', not all(possible(*year) for p in pixels for year in zip(*p[2:]))))
    sums = {}
    for watershed, area, *results in pixels:
        if watershed == 0:
            continue
        if watershed not in sums:
            sums[watershed] = [[[0] * 4, [0] * 5, [0] * 5] for _ in range(end)]
        for (ones, twos, by_state), state, one, two in zip(sums[watershed], *results):
            by_state[state] += area
            if state == 4:
                ones[one - 1] += area
                if two != 0:
                    twos[two - 1] += area
    names = 'resistance', 'resilience', 'state'
    without = {name: [[M] * n for _ in range(end)] for name, n in zip(names, (4, 5, 5))}
    return [{name: [[rounded(a, 10_000) for a in year[place]] for year in sums[w]] for place, name in enumerate(names)}
            if w in sums else without for w in range(1, watersheds + 1)]


# ---------------------------------------------------------------- section 7: rain minus PET
def place(first, year, month):
    """The place of a month in the lists, counted from 1."""
    return 12 * (year - first) + month


def balance(years, rain, pet):
    """In um for each month, for `years` years and the six months after them."""
    refuse_if(('number of years', not within(years, 1, 60)))
    refuse_if(
        ('length of rain', len(rain) != 12 * years + 6),
        ('length of PET', len(pet) != 12 * years + 6),
        ('value of rain', not all_within(rain, 0, 10_000_000)),
        ('value of PET', not all_within(pet, 0, 10_000_000)))
    return [M if r == M or p == M else r - p for r, p in zip(rain, pet)]


# ---------------------------------------------------------------- section 8: the fire figures
def fire(frp, days, blank):
    refuse_if(
        ('number of years', not 1 <= len(frp) <= 60),
        ('lists of different lengths', len(frp) != len(days)),
        ('value of FRP', not all_within(frp, 0, 10_000_000)),
        ('value of days', not all_within(days, 0, 366)),
        ('blank', not within(blank, 0, 1)))

    def mean(values, factor):
        present = [v for v in values if v != M]
        if not present:
            return M
        return rounded(factor * sum(present), len(values) if blank else len(present))
    return {'mean': mean(frp, 100), 'largest': max(frp), 'days': mean(days, 1000)}
