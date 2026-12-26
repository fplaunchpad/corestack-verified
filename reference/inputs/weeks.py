"""Standard weeks, windows of four weeks, and the 8-day MODIS composites in them (see spec/Envspec/Weeks.lean)."""
import datetime as dt
DAY = dt.timedelta(days=1)
STARTS = list(range(19, 41))           # windows whose four weeks lie in weeks 19 to 43

def start(year, w):                    # week 53 stands for the next 1 January
    if w > 52: return dt.date(year + 1, 1, 1)
    return dt.date(year, 1, 1) + 7 * (w - 1) * DAY if w <= 9 else dt.date(year, 3, 5) + 7 * (w - 10) * DAY
def week_of(day):
    return next(w for w in range(52, 0, -1) if start(day.year, w) <= day)
def window(year, w):                   # first day, and the day after the last
    return start(year, w), start(year, w + 4)
def composites(year):                  # each with the day after its last
    s = [dt.date(year, 1, 1) + 8 * k * DAY for k in range(46)]
    return list(zip(s, s[1:] + [dt.date(year + 1, 1, 1)]))
def overlap(a, b):
    return max(0, (min(a[1], b[1]) - max(a[0], b[0])).days)
def season(year):                      # composites that touch weeks 19 to 43
    span = (start(year, 19), start(year, 44))
    return [c for c in composites(year) if overlap(c, span)]
