"""The rule of ../rule_1.md in exact numbers. The author of the second program should not open it."""
from fractions import Fraction as F
import calendar

M, NONE = -1, -1_000_000          # missing rain, missing deviation
FIRST, DAYS = 1981, 117           # first year of the rain record; 7 May (day 0) to 31 August (day 116)
REGIONS = {1: (2_500, 3, 3), 2: (5_000, 4, 0), 3: (1_000, 3, 3), 4: (500, 2, 5), 5: (500, 8, 5), 6: (1_000, 3, 3), 7: (None, 3, 0)}
#            limit in micrometres, speed in quarter degrees a day, margin in days
RAIN, NO_TEST, FALLBACK = 1, 2, 3


class Refused(Exception): pass


def need(ok, why):
    if not ok: raise Refused(why)


def near(v): return (2 * F(v) + 1).__floor__() // 2


# ---- section 2: points in outlines, regions

def in_ring(ring, x, y):
    n = 0
    for (ax, ay), (bx, by) in zip(ring, ring[1:] + ring[:1]):
        if (ay > y) != (by > y) and ax + F(y - ay) * (bx - ax) / (by - ay) > x: n += 1
    return n % 2 == 1


def in_outline(parts, x, y): return any(sum(in_ring(r, x, y) for r in p) % 2 for p in parts)


def centre(row, col): return F(2 * col + 1, 40) - 180, 50 - F(2 * row + 1, 40)


def regions(part, tehsils, mainland, land):
    row, col, down, across = part
    need(0 <= row and 0 <= col and 1 <= down <= 1000 and 1 <= across <= 1000 and row + down <= 4000 and col + across <= 7200, 'Place')
    need(len(land) == down * across, 'Land')
    need(all(0 <= k <= 7 for k, _ in tehsils), 'Code')
    direct = []
    for r in range(down):
        for c in range(across):
            x, y = centre(row + r, col + c)
            here = [k for k, o in tehsils if k and in_outline(o, x, y)]
            direct.append(here[-1] if here else 0)
    known = [(k // across, k % across, v) for k, v in enumerate(direct) if v]
    need(known, 'No region')
    out, inside = [], []
    for k, v in enumerate(direct):
        r, c = divmod(k, across)
        if not v: v = min(((r - a) ** 2 + (c - b) ** 2, a, b, q) for a, b, q in known)[3]
        out.append(v if land[k] else 0)
        inside.append(bool(land[k]) and any(in_outline(o, *centre(row + r, col + c)) for o in mainland))
    return out, inside


# ---- section 3: onset of a cell

def pair(wet, start):
    return next((d for d in range(max(start, 1), DAYS) if wet(d) and wet(d - 1)), None)


def kerala(stations):
    return pair(lambda d: sum(v >= 15_000 for v in stations[d]) >= 6, 15)


def up(v): return -((-F(v)).__floor__())


class Onset:
    """rain[y][d][cell], stations[y][d][12], both from the first year; region and inside of section 2."""
    def __init__(self, part, region, inside, rain, stations, table=REGIONS):
        self.row, self.col, self.down, self.across = part
        self.region, self.inside, self.rain, self.stations, self.table = region, inside, rain, stations, table
        self.box = {}
        self.kerala = [kerala(s) for s in stations]
        need(None not in self.kerala, 'Kerala')
        self.memo = {}

    def members(self, k):
        if k not in self.box:
            r, c = divmod(k, self.across)
            self.box[k] = [a * self.across + b for a in range(max(0, r - 10), min(self.down, r + 11))
                           for b in range(max(0, c - 10), min(self.across, c + 11)) if self.inside[a * self.across + b]]
        return self.box[k]

    def search(self, y, k, earliest):
        limit, _, _ = self.table[self.region[k]]
        if limit is None: return min(earliest, 116), NO_TEST
        if earliest > 116: return 116, FALLBACK
        box = self.members(k)
        def wet(d): return bool(box) and sum(max(self.rain[y][d][b], 0) for b in box) >= limit * len(box)
        d = pair(wet, earliest)
        return (earliest, FALLBACK) if d is None else (d, RAIN)

    def travel(self, k):
        fortieths = 2000 - (2 * (self.row + k // self.across) + 1)
        return max(F(0), F(fortieths - 400, 10 * self.table[self.region[k]][1]))

    def lag(self, y, k):
        if (y, k) not in self.memo:
            self.memo[y, k] = self.search(y, k, up(self.kerala[y] + self.travel(k)))[0] - self.kerala[y]
        return self.memo[y, k]

    def usual(self, y, k):
        v = sorted(self.lag(z, k) for z in range(y)); n = len(v)
        return F(0) if n == 0 else F(v[(n - 1) // 2] + v[n // 2], 2)

    def onset(self, y, k):
        """y counts from 0 for the first year. None for a cell without region."""
        if self.region[k] == 0: return None
        margin = self.table[self.region[k]][2]
        e = up(self.kerala[y] + max(self.travel(k), self.usual(y, k) - margin, 0))
        d, mark = self.search(y, k, e)
        return dict(day=d, week=19 + d // 7, mark=mark, earliest=e)


# ---- section 4 and 5: deviation of the rain and its class

def deviation(season, past, weights, mean='totals', gaps='skip'):
    """season[cell][28 days], past[year][cell][28 days], pixels of each cell. The exact deviation in percent, or None."""
    n = len(weights)
    need(1 <= n and all(w >= 1 for w in weights), 'Weights')
    need(len(past) >= 1, 'Years')
    def week(days, k):
        v = days[7 * k:7 * k + 7]
        return None if M in v else sum(v)
    now = [[week(season[c], k) for k in range(4)] for c in range(n)]
    usual = []
    for c in range(n):
        row = []
        for k in range(4):
            v = [week(y[c], k) for y in past]
            row.append(None if None in v else F(sum(v), len(v)))
        usual.append(row)
    if mean == 'ratios':
        q = [(w, (sum(a) - sum(b)) / F(sum(b))) for w, a, b in zip(weights, now, usual) if None not in a and None not in b and sum(b) > 0]
        if gaps == 'strict' and len(q) < n: return None
        return 100 * sum(w * v for w, v in q) / sum(w for w, _ in q) if q else None
    def over(table, k):
        v = [(w, t[k]) for w, t in zip(weights, table) if t[k] is not None]
        if not v or gaps == 'strict' and len(v) < n: return None
        return F(sum(w * a for w, a in v)) / sum(w for w, _ in v)
    t, u = [over(now, k) for k in range(4)], [over(usual, k) for k in range(4)]
    if None in t or None in u or sum(u) == 0: return None
    return 100 * (sum(t) - sum(u)) / F(sum(u))


def shown(q): return NONE if q is None else near(100 * q)


def rain_class(q, limits='manual'):
    if q is None: return -1
    if q >= -19: return 0
    return 2 if (q <= -60 if limits == 'manual' else q < -59) else 1


# ---- section 6: onset of a zone

BOXES = [tuple(F(v) for v in b.split()) + (p,) for b, p in (
    ('69.17606600131256 26.132493256032653 82.09598787631256 37.50688033728282', 75),
    ('67.68192537631256 18.36801791110178 76.00956209506256 26.148475498372616', 75),
    ('76.0413365622055 18.346936996159776 82.0398717184555 26.089074629747927', 69),
    ('82.15028471689531 18.390939094394867 99.33290190439531 30.784246603238188', 65),
    ('72.28204341674216 7.596336766662568 84.43292232299216 18.348999397274717', 50))]


def clip(ring, axis, at, keep_above):
    out = []
    for a, b in zip(ring, ring[1:] + ring[:1]):
        ia, ib = ((a[axis] - at) * (1 if keep_above else -1) >= 0, (b[axis] - at) * (1 if keep_above else -1) >= 0)
        if ia: out.append(a)
        if ia != ib:
            t = F(at - a[axis]) / (b[axis] - a[axis])
            out.append(tuple(a[i] + t * (b[i] - a[i]) for i in (0, 1)))
    return out


def area(ring): return abs(sum(F(a[0] * b[1] - b[0] * a[1]) for a, b in zip(ring, ring[1:] + ring[:1]))) / 2 if ring else F(0)


def shared(parts, box):
    """Only for rings that do not cross, holes inside their part, and parts that do not overlap."""
    x0, y0, x1, y1 = box[:4]; s = F(0)
    for p in parts:
        for i, r in enumerate(p):
            for axis, at, above in ((0, x0, True), (0, x1, False), (1, y0, True), (1, y1, False)): r = clip(r, axis, at, above) if r else r
            s += area(r) if i == 0 else -area(r)
    return s


def zone(parts, pick='first', boxes=BOXES):
    a = [shared(parts, b) for b in boxes]
    need(max(a) > 0, 'No zone')
    return (next(i for i, v in enumerate(a) if v > 0) if pick == 'first' else a.index(max(a))), a


def percentile(values, p, rank):
    v = sorted(values); n = len(v)
    if rank == 'step': return v[max(up(F(p * n, 100)), 1) - 1]
    h = F(p * (n - 1), 100); i = h.__floor__()
    return v[i] if i == n - 1 else v[i] + (h - i) * (v[i + 1] - v[i])


def zone_onset(rain, p, bins='eight', rank='line', own=1, day='before'):
    """rain: a list for each year from the first to the season, with 365 or 366 numbers."""
    need(0 <= p <= 100, 'Percent')
    use = rain if own else rain[:-1]
    need(len(use) >= 1, 'Years')
    for k, y in enumerate(rain): need(len(y) == 365 + calendar.isleap(FIRST + k), 'Days')
    need(all(v >= 0 for y in rain for v in y), 'Values')
    low = lambda i: max(1, 7 * i) if bins == 'eight' else 7 * i + 1
    week = [sum(sum(y[low(i) - 1:7 * i + 7]) for y in use) for i in range(52)]
    t = percentile(week, p, rank)
    i = next((i for i in range(18, 52) if week[i] >= t), None); passed = i is not None
    i = 18 if i is None else i
    x = rain[-1][7 * i:7 * i + 6]
    j = next((j for j in range(5) if x[j + 1] > x[j]), None); rose = j is not None
    j = 0 if j is None else j
    return dict(week=i, day=7 * i + 1 + j + (1 if rose and day == 'on' else 0), passed=passed, rose=rose, limit=t)
