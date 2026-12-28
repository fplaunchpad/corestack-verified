"""The rule of rule_1.md in Python, in whole numbers. A date is a datetime.date."""
import datetime as dt

M = -10**12


def R(a, b): return (2 * a + b) // (2 * b)


def day_rain(hours, day, cell, need=24, begin=0):
    """hours: {hour number from 00 UTC of day 0: rates of the cells}"""
    x = [hours[h][cell] for h in range(24 * day + begin, 24 * day + begin + 24) if h in hours]
    x = [v for v in x if v != M]
    return R(24 * sum(x), len(x)) if len(x) >= need else M


def archive(rain, have, want, marked, grid, area, strict=0):
    """0 usable; 1 days; 2 a day without rain; 3 a gap; 4 the area. grid: west, north, dx, dy, nx, ny; area: W, S, E, N"""
    if have != want or not want: return 1
    if not marked and any(max((v for v in d if v != M), default=0) <= 0 for d in rain): return 2
    if strict and any(M in d for d in rain): return 3
    w, n, dx, dy, nx, ny = grid
    return 0 if w <= area[0] and n - dy * ny <= area[1] and w + dx * nx >= area[2] and n >= area[3] else 4


def daily_mean(ids, values, w, gaps=0):
    x = [v for i, v in zip(ids, values) if i == w]
    x = [0 if v == M else v for v in x] if gaps else [v for v in x if v != M]
    return R(sum(x), len(x)) if x else M


def plus(x):
    x = list(x)
    return M if M in x else sum(x)


def cell_sum(parts, cell, low, gap):
    """parts: (grid, days). low: 1, a negative flux is 0; 0, it is no data."""
    s = known = 0
    for g, n in parts:
        v = g[cell]
        if v != M and v < 0: v = 0 if low else M
        if v == M:
            if gap: return M
            continue
        known = 1; s += v * n
    return s if known else M


def zone(value, centre, touched, share=None):
    for cells in (centre, touched):
        k = [c for c in cells if value(c) != M]
        if k:
            w = [share[c] if share and cells is touched else 1 for c in k]
            return sum(value(c) * a for c, a in zip(k, w)), sum(w)
    return None


def depth(z): return M if z is None else R(86400 * z[0], z[1] * 10**9)


def period_et(first, last, daily, monthly, dplace, mplace, use_daily, low=1, gap=0):
    """first <= day < last. daily: {date: grid}; monthly: {(y, m): grid}; places: (centre, touched, share)"""
    ds = [first + dt.timedelta(k) for k in range((last - first).days)]
    here = [d for d in ds if use_daily and d in daily]
    rest = [d for d in ds if not (use_daily and d in daily)]
    out = []
    if here: out.append(depth(zone(lambda c: cell_sum([(daily[d], 1) for d in here], c, 0, gap), *dplace)))
    if rest:
        ms = sorted({(d.year, d.month) for d in rest})
        if any(m not in monthly for m in ms): return M
        parts = [(monthly[m], sum((d.year, d.month) == m for d in rest)) for m in ms]
        out.append(depth(zone(lambda c: cell_sum(parts, c, low, gap), *mplace)))
    return plus(out)


def change(p, q, e): return M if M in (p, q, e) else p - q - e


def well(change_, y, known, part=5000):
    return M if M in (change_, y, known) or y <= 0 or known < part else R(10**9 * change_, y)


def net(wells, i, n=5): return plus(wells[i:i + n]) if i + n <= len(wells) else M
