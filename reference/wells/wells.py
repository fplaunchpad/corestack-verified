"""From hourly rain to the change of wells: a plain program for
experiments/coverage/evapotranspiration/rule_1.md, one function for each step.

Every number is a Python int. M marks a missing value. Lists of days, cells and
pixels count from 0, except where the rule gives 0 a meaning: the `id` and the
`cell` of a pixel count from 1.
"""
from collections import Counter
from datetime import date, timedelta

M = -1_000_000_000_000
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name):
    seen[name] += 1


class Refused(Exception):
    """The input is refused; the text says why."""


def refuse_unless(ok, why):
    if not ok:
        raise Refused(why)


# ---------------------------------------------------------------- section 1

def R(a, b):
    """a / b to the nearest whole number, a half up. floor(a/b + 1/2)."""
    assert b > 0
    if (2 * a) % (2 * b) == b:
        note('R: a half')
        if a < 0:
            note('R: a half below 0')
    return (2 * a + b) // (2 * b)


def plus(values):
    values = list(values)
    if M in values:
        return M
    return sum(values)


ARGS = dict(need=24, begin=0, strict=0, gaps=0, low=1, gap=0, weight=0, each=0,
            part=5000, n=5)

RANGES = dict(need=(1, 24), begin=(-23, 23), strict=(0, 1), gaps=(0, 1), low=(0, 1),
              gap=(0, 1), weight=(0, 1), each=(0, 1), part=(0, 10_000), n=(1, 20))


def whole(x):
    return isinstance(x, int) and not isinstance(x, bool)


def between(x, low, high):
    return whole(x) and low <= x <= high


def value(x, low, high):
    return whole(x) and (x == M or low <= x <= high)


def check_args(args):
    refuse_unless(set(args) == set(RANGES), 'arguments: wrong names')
    for name, (low, high) in RANGES.items():
        refuse_unless(between(args[name], low, high), 'argument ' + name)


# ---------------------------------------------------------------- step 1

def day_rain(hours, d, cell, need, begin):
    """Rain of one cell on day d. `hours` maps an hour to the rates of all cells."""
    s = c = 0
    for h in range(24 * d + begin, 24 * d + begin + 24):
        if h in hours and hours[h][cell] != M:
            s += hours[h][cell]
            c += 1
    if c < need:
        note('step 1: too few hours')
        return M
    if c < 24:
        note('step 1: scaled up')
    else:
        note('step 1: all 24 hours')
    return R(24 * s, c)


# ---------------------------------------------------------------- step 2

def archive(have, rain, marked, grid, want, area, strict):
    """Is a stored archive usable? rain[i][cell] belongs to day have[i].
    grid: west, north, dx, dy, nx, ny.  area: west, south, east, north."""
    refuse_unless(all(whole(v) for v in list(grid) + list(area)), 'archive: grid')
    west, north, dx, dy, nx, ny = grid
    refuse_unless(all(abs(v) <= 2 * 10**9 for v in [west, north] + list(area)),
                  'archive: an edge')
    refuse_unless(between(dx, 1, 10**9) and between(dy, 1, 10**9), 'archive: dx or dy')
    refuse_unless(between(nx, 1, 10**6) and between(ny, 1, 10**6), 'archive: nx or ny')
    refuse_unless(len(have) <= 20_000 and len(want) <= 20_000, 'archive: too many days')
    refuse_unless(len(rain) == len(have), 'archive: number of days')
    refuse_unless(all(len(row) == nx * ny for row in rain), 'archive: number of cells')
    refuse_unless(all(value(v, 0, 10_000_000) for row in rain for v in row),
                  'archive: a value')
    a_west, a_south, a_east, a_north = area
    refuse_unless(a_west <= a_east and a_south <= a_north, 'archive: area turned round')
    if have != want or not want:
        note('step 2: days')
        return 'days'
    if not marked:
        for row in rain:
            if not any(v != M and v > 0 for v in row):
                note('step 2: dry')
                return 'dry'
    if strict == 1 and any(M in row for row in rain):
        note('step 2: gap')
        return 'gap'
    if (west > a_west or north - ny * dy > a_south
            or west + nx * dx < a_east or north < a_north):
        note('step 2: area')
        return 'area'
    note('step 2: usable')
    return 'usable'


# ---------------------------------------------------------------- step 3

def watershed_mean(w, ids, values, missing_is_zero):
    """Mean over the pixels with id w. values[p] is the value of pixel p."""
    mine = [v for i, v in zip(ids, values) if i == w]
    if missing_is_zero:
        mine = [0 if v == M else v for v in mine]
    present = [v for v in mine if v != M]
    if not present:
        note('step 3: no value')
        return M
    if len(present) < len(mine):
        note('step 3: some left out')
    return R(sum(present), len(present))


def rain_of_pixels(cells, rain_of_cells):
    """The value of the cell of each pixel, M for a pixel beyond the rain."""
    return [M if c == 0 else rain_of_cells[c - 1] for c in cells]


# ---------------------------------------------------------------- step 4

def part_of_et(columns, weights, zone, gap, weight):
    """One part. columns[k][cell] has the weight weights[k]; what is missing is M.
    zone: {'centre': [cells], 'touched': [[cell, share], ...]}"""
    def total(cell):
        pairs = [(col[cell], wt) for col, wt in zip(columns, weights)]
        present = [(v, wt) for v, wt in pairs if v != M]
        if not present:
            return M
        if len(present) < len(pairs):
            note('step 4: a cell with a gap')
            if gap == 1:
                return M
        return sum(v * wt for v, wt in present)

    centre = [(total(c), 1) for c in zone['centre']]
    centre = [(t, f) for t, f in centre if t != M]
    touched = [(total(c), share if weight == 1 else 1) for c, share in zone['touched']]
    touched = [(t, f) for t, f in touched if t != M]
    if centre:
        note('step 4: centre')
        use = centre
    elif touched:
        if zone['centre']:
            note('step 4: touched, no centre has data')
        else:
            note('step 4: touched, no centre')
        use = touched
    else:
        note('step 4: no cell')
        return M
    S = sum(t * f for t, f in use)
    w = sum(f for _, f in use)
    return R(86_400 * S, 10**9 * w)


def et(first, last, daily, monthly, daily_zone, monthly_zone, covered, all_covered,
       low, gap, weight, each):
    """ET of one watershed from the date `first` up to, and without, `last`.
    daily: {date: grid}, monthly: {(year, month): grid}."""
    assert first < last
    allowed = covered if each == 1 else all_covered
    daily_days, month_days = [], Counter()
    day = first
    while day < last:
        if allowed and day in daily:
            daily_days.append(day)
        else:
            month_days[(day.year, day.month)] += 1
        day += timedelta(days=1)
    parts = []
    if daily_days:
        columns = [[M if v < 0 else v for v in daily[d]] for d in daily_days]
        parts.append(part_of_et(columns, [1] * len(columns), daily_zone, gap, weight))
    if month_days:
        if any(m not in monthly for m in month_days):
            note('step 4: a month without a grid')
            return M
        negative = 0 if low == 1 else M
        columns = [[v if v == M or v >= 0 else negative for v in monthly[m]]
                   for m in month_days]
        parts.append(part_of_et(columns, list(month_days.values()), monthly_zone,
                                gap, weight))
    if len(parts) == 2:
        note('step 4: two parts')
    elif daily_days:
        note('step 4: daily only')
    else:
        note('step 4: monthly only')
    return plus(parts)


# ---------------------------------------------------------------- steps 5 to 7

def balance(P, Q, E):
    if (P != M and P > 100_000_000) or (Q != M and Q > 100_000_000):
        note('step 5: P or Q too large')
        if M in (P, Q, E):
            note('step 5: P or Q too large, another one missing')
        raise Refused('P or Q above 100,000,000')
    if M in (P, Q, E):
        note('step 5: missing')
        return M
    note('step 5: change')
    return P - Q - E


def well_depth(change, yield_, known, part):
    if change == M:
        note('step 6: no change')
        return M
    if yield_ == M or known == M:
        note('step 6: yield or known missing')
        return M
    if yield_ == 0:
        note('step 6: yield 0')
        return M
    if known < part:
        note('step 6: known too small')
        return M
    if known == part:
        note('step 6: known equal to part')
    depth = R(10**9 * change, yield_)
    if abs(depth) > 10**10:
        note('step 6: beyond 10 km')
        return M
    if abs(depth) == 10**10:
        note('step 6: exactly 10 km')
    note('step 6: depth')
    return depth


def net_change(depths, n):
    out = [plus(depths[i:i + n]) for i in range(len(depths) - n + 1)]
    if not out:
        note('step 7: fewer than n years')
    for v in out:
        if v == M:
            note('step 7: missing')
        else:
            note('step 7: figure')
    return out


# ---------------------------------------------------------------- the whole

def years_of(day0, D):
    """The first days of the hydrological years and the day after the last."""
    refuse_unless(1900 <= day0.year <= 2100, 'year of day 0')
    refuse_unless(day0.month == 7 and day0.day == 1, 'day 0 is not 1 July')
    starts = [day0]
    while whole(D) and (starts[-1] - day0).days < D and len(starts) <= 40:
        starts.append(date(starts[-1].year + 1, 7, 1))
    refuse_unless(whole(D) and D > 0 and (starts[-1] - day0).days == D,
                  'D is not 1 to 40 whole years')
    return starts


def check_zones(zones, W, cells, name):
    refuse_unless(len(zones) == W, name + ': number of watersheds')
    for z in zones:
        touched = [c for c, _ in z['touched']]
        shares = [s for _, s in z['touched']]
        for cs in (z['centre'], touched):
            refuse_unless(len(cs) <= 1_000_000, name + ': too many cells')
            refuse_unless(all(between(c, 0, cells - 1) for c in cs), name + ': cell')
            refuse_unless(len(set(cs)) == len(cs), name + ': a cell twice')
        refuse_unless(set(z['centre']) <= set(touched), name + ': centre not touched')
        refuse_unless(all(between(s, 1, 1_000_000) for s in shares), name + ': share')
        refuse_unless(sum(shares) <= 1_000_000, name + ': sum of shares')


def check_grids(grids, cells, name):
    refuse_unless(between(cells, 1, 1_000_000), name + ': cells of a grid')
    keys = [tuple(k) for k, _ in grids]
    refuse_unless(len(set(keys)) == len(keys), name + ': twice')
    for _, g in grids:
        refuse_unless(len(g) == cells, name + ': number of cells')
        refuse_unless(all(value(v, -200_000_000, 200_000_000) for v in g), name + ': value')


def check(inp, args):
    """Everything that section 2 says about the inputs."""
    check_args(args)
    try:
        day0 = date(*inp['day0'])
        [date(*k) for k, _ in inp['daily']]
        [date(k[0], k[1], 1) for k, _ in inp['monthly']]
    except (ValueError, TypeError):
        raise Refused('a date')
    years_of(day0, inp['D'])
    C, W = inp['C'], inp['W']
    refuse_unless(between(C, 1, 1_000_000), 'C')
    refuse_unless(between(W, 1, 100_000), 'W')
    hs = [h for h, _ in inp['hours']]
    refuse_unless(all(whole(h) for h in hs), 'an hour')
    refuse_unless(len(set(hs)) == len(hs), 'an hour twice')
    for _, rates in inp['hours']:
        refuse_unless(len(rates) == C, 'number of rates')
        refuse_unless(all(value(v, 0, 400_000) for v in rates), 'a rate')
    refuse_unless(all(between(i, 0, W) for i, _ in inp['pixels']), 'id of a pixel')
    refuse_unless(all(between(c, 0, C) for _, c in inp['pixels']), 'cell of a pixel')
    refuse_unless(len(inp['runoff']) == inp['D'], 'runoff: number of days')
    for row in inp['runoff']:
        refuse_unless(len(row) == len(inp['pixels']), 'runoff: number of pixels')
        refuse_unless(all(value(v, 0, 10_000_000) for v in row), 'runoff: value')
    check_grids(inp['daily'], inp['daily_cells'], 'daily ET')
    check_grids(inp['monthly'], inp['monthly_cells'], 'monthly ET')
    check_zones(inp['daily_zones'], W, inp['daily_cells'], 'daily zones')
    check_zones(inp['monthly_zones'], W, inp['monthly_cells'], 'monthly zones')
    refuse_unless(len(inp['covered']) == W
                  and all(v in (True, False) for v in inp['covered']), 'covered')
    refuse_unless(len(inp['yield']) == W
                  and all(value(v, 0, 10**9) for v in inp['yield']), 'yield')
    refuse_unless(len(inp['known']) == W
                  and all(value(v, 0, 10_000) for v in inp['known']), 'known')


def whole_rule(inp, **changed):
    """Steps 1 and 3 to 7. Gives {'refused': why} or the figures, each list by
    watershed first and then by day or year.

    inp: day0 [y, m, d]; D; C; hours [[h, rates], ...]; W; pixels [[id, cell], ...];
    runoff [day][pixel]; daily [[[y, m, d], grid], ...]; monthly [[[y, m], grid], ...];
    daily_cells, monthly_cells (cells of one grid); daily_zones, monthly_zones, one zone
    for each watershed; covered; yield; known."""
    args = dict(ARGS, **changed)
    try:
        check(inp, args)
        return figures(inp, args)
    except Refused as e:
        note('refused')
        return {'refused': str(e)}


def figures(inp, a):
    D, W = inp['D'], inp['W']
    starts = years_of(date(*inp['day0']), D)
    hours = {h: rates for h, rates in inp['hours']}
    ids = [i for i, _ in inp['pixels']]
    cells = [c for _, c in inp['pixels']]
    rain = [[] for _ in range(W)]
    runoff = [[] for _ in range(W)]
    for d in range(D):
        of_cells = [day_rain(hours, d, c, a['need'], a['begin']) for c in range(inp['C'])]
        of_pixels = rain_of_pixels(cells, of_cells)
        for w in range(W):
            rain[w].append(watershed_mean(w + 1, ids, of_pixels, a['gaps'] == 1))
            runoff[w].append(watershed_mean(w + 1, ids, inp['runoff'][d], False))
    daily = {date(*k): g for k, g in inp['daily']}
    monthly = {tuple(k): g for k, g in inp['monthly']}
    out = {'rain': rain, 'runoff': runoff, 'P': [], 'Q': [], 'E': [], 'change': [],
           'depth': [], 'net': []}
    for w in range(W):
        P, Q, E = [], [], []
        for first, last in zip(starts, starts[1:]):
            i, j = (first - starts[0]).days, (last - starts[0]).days
            P.append(plus(rain[w][i:j]))
            Q.append(plus(runoff[w][i:j]))
            E.append(et(first, last, daily, monthly, inp['daily_zones'][w],
                        inp['monthly_zones'][w], inp['covered'][w], all(inp['covered']),
                        a['low'], a['gap'], a['weight'], a['each']))
        change = [balance(*pqe) for pqe in zip(P, Q, E)]
        depth = [well_depth(c, inp['yield'][w], inp['known'][w], a['part']) for c in change]
        for name, v in (('P', P), ('Q', Q), ('E', E), ('change', change),
                        ('depth', depth), ('net', net_change(depth, a['n']))):
            out[name].append(v)
    return out
