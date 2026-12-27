"""The rule of rule.md once more, in exact fractions. Written from the text, and slow on purpose."""
import datetime as dt, functools
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import floor, ceil
LOW, HIGH = F(66807201, 10**9), F(66807202, 10**9)       # around N(-1.5)
getcontext().prec = 60
half_up = lambda x: floor(x + F(1, 2))

def day(year, w):                                        # first day of a standard week, week 53 is the next year
    a = dt.date(year, 1, 1)
    if w > 52: return (dt.date(year + 1, 1, 1) - a).days + 1
    b = a + dt.timedelta(days=7 * (w - 1)) if w < 10 else dt.date(year, 3, 5) + dt.timedelta(days=7 * (w - 10))
    return (b - a).days + 1
def days_of(year, w, weeks): return range(day(year, w), day(year, w + weeks))
def composite(d): return (d - 1) // 8
def at(images, i, p): return images[i][p] if images[i] else None

def index(n, b):
    if not (0 <= n <= 16000 and 0 <= b <= 16000) or n + b == 0: return None
    return half_up(F(10000 * (n - b), n + b))
def clear_state(q): return q != 65535 and q & 3 in (0, 3) and not q & 4 and not q & 1024

def green(x, clear, first, year, s, p):
    """Value of a year, and whether it is cloudy."""
    span = set(days_of(year, s, 4)); seen = []
    for k in range(15, 38):
        if len(span & set(range(8 * k + 1, 8 * k + 9))) < 4: continue
        i = 23 * (year - first) + k - 15; v = at(x, i, p)
        if v is not None and -10000 <= v <= 10000: seen.append((at(clear, i, p) == 1, v))
    good = [v for c, v in seen if c]
    return (max(good), False) if good else (max(v for _, v in seen), True) if seen else (None, True)
def condition(x, r, year, s, p, cloudy_years, least):
    all_ = {y: green(x, r['clear'], r['first_green'], y, s, p) for y in range(r['first_green'], year + 1)}
    v = all_[year][0]; past = [a for a, c in all_.values() if a is not None and (cloudy_years or not c)]
    if v is None or len(past) < least or min(past, default=0) == max(past, default=0): return None
    return min(F(1), max(F(0), F(v - min(past), max(past) - min(past))))
def vci(r, t, s):
    out = []
    for p in t['crop']:
        both = [c for x in ('ndvi', 'ndwi') if (c := condition(r[x], r, t['year'], s, p, t['cloudy_years'], t['least'])) is not None]
        if both: out.append(min(both))
    return floor(sum(out) / len(out) * 10000) if out else -1
def mai(r, t, s):
    e = q = 0; year = t['year']
    for p in t['crop']:
        a, b = ([at(r[x], 23 * (year - r['first_water']) + composite(d) - 15, p) for d in days_of(year, s, 4)] for x in ('et', 'pet'))
        if any(v is None or not 0 <= v <= 32700 for v in a + b) or sum(b) == 0: continue
        e += sum(a); q += sum(b)
    return min(100000, ceil(F(10000 * e, q))) if q else -1
def fallen(r, cells, year, w, weeks):
    v = [at(r['rain'], 366 * (year - r['first_rain']) + d - 1, c) for c in cells for d in days_of(year, w, weeks)]
    return None if any(x is None or not 0 <= x <= 2000000 for x in v) else sum(v)
def ln_gamma(a):
    """ln of the gamma function: the series of Stirling at a + 40, with its first terms, and the way back."""
    b = a + 40; c = [D(1) / 12, D(-1) / 360, D(1) / 1260, D(-1) / 1680, D(1) / 1188, D(-691) / 360360, D(1) / 156, D(-3617) / 122400]
    pi = D('3.14159265358979323846264338327950288419716939937510'); down = D(1)
    for i in range(40): down *= a + i
    return (b - D('.5')) * b.ln() - b + (2 * pi).ln() / 2 + sum(k / b ** (2 * i + 1) for i, k in enumerate(c)) - down.ln()
@functools.lru_cache(None)
def gamma(wet, x):
    """The gamma distribution with the shape of Thom and the mean of `wet`, at x: the power series, to over 20 digits."""
    n = len(wet); m = D(sum(wet)) / n; g = m.ln() - sum(D(v).ln() for v in wet) / n; a = (1 + (1 + 4 * g / 3).sqrt()) / (4 * g)
    if a > 100000: return None                             # the program gives up
    y = a * x / m; term = total = D(1); i = 0
    if y > a + 40 * a.sqrt() + 200: return D(1)
    while term > D('1e-30') * total or i < y: i += 1; term *= y / (a + i); total += term
    return (a * y.ln() - y - ln_gamma(a) - a.ln()).exp() * total
def spi(r, t, s):
    """In thousandths as handed over: only the side of -1.5. -1,000,000 is missing, -2,000,000 not decided."""
    past = [fallen(r, t['cells'], y, s, 4) for y in range(r['first_rain'], t['year'])]; x = fallen(r, t['cells'], t['year'], s, 4)
    if x is None or None in past: return -10**6
    wet = [v for v in past if v > 0]; q = F(len(past) - len(wet), len(past))
    if len(wet) < 3 or len(set(wet)) == 1: return -10**6
    if x == 0 or q >= HIGH: return -1501 if q < LOW else -1500
    g = gamma(tuple(wet), x)
    if g is None: return -2 * 10**6
    h = q + (1 - q) * F(g); assert not LOW <= h < HIGH; return -1501 if h < LOW else -1500

def classes(g, t):
    """The class of each week after ../drought/README.md: 0 none, 1 mild, 2 moderate, 3 severe."""
    r, n = g['rain'], g['normal']; share = F(t['sown'], t['usual']) if t['sown'] >= 0 and t['usual'] > 0 else 1
    def window(w):
        if not 0 <= t['onset'] <= w: return 0
        four = range(w, w + 4); known = all(r[i] >= 0 and n[i] >= 0 for i in four); a, b = sum(r[i] for i in four), sum(n[i] for i in four)
        if not (known and (all(2 * r[i] < n[i] for i in four) or b > 0 and F(a, b) <= F(2, 5)) or g['spi'][w] == -1501): return 0
        v, m = g['vci'][w], g['mai'][w]
        levels = sorted((0 if v < 0 or v >= 6000 else 1 if v >= 4000 else 2, 0 if m < 0 or m > 7500 else 1 if m > 5000 else 2, 0 if share >= F(85, 100) else 1 if share > F(3, 4) else 2))
        return 3 if levels[0] >= 1 and levels[1] == 2 else 2 if levels[1] >= 1 else 1
    k = [window(w) for w in range(22)]; return [max(k[max(0, w - 3):w + 1]) for w in range(25)]

def good(r, t):
    year = t['year']; span = lambda first: year - first + 1
    if not (1900 <= year <= 2100 and 1900 <= r['first_green'] <= year and 1900 <= r['first_water'] <= year and 1900 <= r['first_rain'] < year): return False
    for names, first, each, size in ((('ndvi', 'ndwi', 'clear'), 'first_green', 23, 'green_pixels'), (('et', 'pet'), 'first_water', 23, 'water_pixels'), (('rain',), 'first_rain', 366, 'rain_cells')):
        for n in names:
            if len(r[n]) != each * span(r[first]) or any(len(i) not in (0, r[size]) for i in r[n]): return False
    n = r['green_pixels']; m = r['rain_cells']
    return (0 < n == r['water_pixels'] and 0 < m and all(0 <= p < n for p in t['crop']) and len(t['cells']) > 0 and all(0 <= c < m for c in t['cells'])
        and t['least'] >= 1 and -1 <= t['onset'] <= 24 and all(-1 <= t[k] <= 10**17 for k in ('sown', 'usual')))

def season(r, t):
    """Rain, normal, VCI, MAI, SPI and the classes, or None when refused."""
    if not good(r, t): return None
    year = t['year']; mean = lambda s, n: -1 if s is None else half_up(F(s, n))
    rain = [mean(fallen(r, t['cells'], year, w, 1), len(t['cells'])) for w in range(19, 44)]; normal = []
    for w in range(19, 44):
        past = [fallen(r, t['cells'], y, w, 1) for y in range(r['first_rain'], year)]
        normal.append(-1 if None in past else mean(sum(past), len(past) * len(t['cells'])))
    g = dict(rain=rain, normal=normal, vci=[vci(r, t, w) for w in range(19, 41)], mai=[mai(r, t, w) for w in range(19, 41)],
        spi=[spi(r, t, w) for w in range(19, 41)])
    return dict(g, labels=classes(g, t))
