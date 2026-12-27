"""A second description of the rule in rule.md, in fractions and dates of the calendar. It uses nothing of the first."""
import datetime as dt, math, statistics
from fractions import Fraction as F
import numpy as np
SETTINGS = dict(station=15_000, stations=6, mean=F(500), speed=F(1, 2), margin=5, box=21)
def pairs(wet, days):
    """The days that are wet and have a wet day before them in the record."""
    return [d for a, b, d in zip(wet, wet[1:], days[1:]) if a and b]
def days_of(year): return [dt.date(year, 5, 7) + dt.timedelta(i) for i in range(117)]
def kerala(year, stations):
    """None when there is no such day by 31 August."""
    days = days_of(year); ok = [d for d in pairs([sum(v >= SETTINGS['station'] for v in s) >= SETTINGS['stations'] for s in stations], days) if d >= dt.date(year, 5, 22)]
    return min(ok, default=None)
def found(year, wet, earliest):
    """The day, and whether it has no rain. `earliest` is a day of the calendar, or later than the last."""
    after = [d for d in pairs(wet, days_of(year)) if d >= earliest]
    return (min(after), False) if after else (min(earliest, dt.date(year, 8, 31)), True)
def usual_and_onset(row, wet, kerala_days, years, seasons):
    """`wet`: for each year a list of the days of a cell in row `row`."""
    north = max(F(0), (50 - F(2 * row + 1, 40) - 10) / SETTINGS['speed'])
    lags = {y: (found(y, w, k + dt.timedelta(math.ceil(north)))[0] - k).days for y, w, k in zip(years, wet, kerala_days)}; out = []
    for s in seasons:
        usual = statistics.median([F(lags[y]) for y in years if y < s]); k = kerala_days[years.index(s)]
        out.append(found(s, wet[years.index(s)], k + dt.timedelta(math.ceil(max(north, usual - SETTINGS['margin'], F(0))))))
    return out
def week(d):
    """The standard week: 7 days each from 1 January, the ninth has 29 February too, and the last ends with the year."""
    n = d.timetuple().tm_yday - (1 if d.month > 2 and d.replace(day=1, month=3).timetuple().tm_yday == 61 else 0)
    return min(52, (n - 1) // 7 + 1)
def boxes(r):
    """The sum over the box of each cell of the part, for each year and day: [year, day, row, column]."""
    down, across = r['part'][2:]; a = np.array(r['rain'], np.int64).reshape(-1, 117, down + 20, across + 20)
    return np.stack([np.stack([a[:, :, i:i + 21, j:j + 21].sum((2, 3)) for j in range(across)], -1) for i in range(down)], 2)
def by_cell(r):
    """For each cell of the part the onset of each season, or None when a year has no Kerala date; and the Kerala dates."""
    row, _, down, across = r['part']; years = list(range(1981, r['last'] + 1)); seasons = range(r['first_season'], r['last'] + 1)
    st = np.array(r['stations']).reshape(-1, 117, 12); ks = [kerala(y, st[j].tolist()) for j, y in enumerate(years)]
    if None in ks: return None, ks
    wet = boxes(r) >= int(SETTINGS['mean'] * 441)
    return [usual_and_onset(row + i, wet[:, :, i, j].tolist(), ks, years, seasons) for i in range(down) for j in range(across)], ks
def exact_cells(r):
    """For run year j of the record the (day from 7 May, no rain) of each cell, None before the first season."""
    per, _ = by_cell(r); first = r['first_season'] - 1981
    return [None] * first + [[((c[s][0] - dt.date(c[s][0].year, 5, 7)).days, c[s][1]) for c in per] for s in range(r['last'] - r['first_season'] + 1)]
def watersheds(r, cells):
    """What data.answers gives, for good input: None when a year has no Kerala date."""
    per, ks = by_cell(r)
    if per is None: return [None] * len(cells)
    out = []
    for places in cells:
        l = []
        for s in range(r['last'] - r['first_season'] + 1):
            got = [per[p][s] for p in places]; days = sorted(d for d, _ in got); d = days[(len(days) + 1) // 2 - 1]; on = [dry for e, dry in got if e == d]; n = lambda d: d.timetuple().tm_yday
            l.append(dict(year=d.year, kerala=n(ks[r['first_season'] - 1981 + s]), day=n(d), week=week(d), mark=3 if all(on) else 2 if any(on) else 1, on=len(on), on_dry=sum(on), dry=sum(q for _, q in got)))
        out.append(l)
    return out
