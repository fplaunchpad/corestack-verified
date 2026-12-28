"""The rule of rule_2.md in Python, in whole numbers. Fractions and decimals are exact or bounded."""
import calendar
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 60
M = -10**12
TABLE = {1: (962, -800, 831, 650, 4600), 2: (1268, -800, 909, 800, 3100), 3: (1086, -800, 1044, 650, 2300),
         4: (1165, -600, 994, 650, 1650), 5: (1051, -700, 950, 650, 2400), 6: (1281, -800, 861, 650, 4700),
         7: (841, -800, 880, 650, 4800), 8: (1239, -800, 1139, 650, 3200), 9: (1206, -800, 1139, 650, 3100),
         12: (1044, -800, 1202, 650, 4300), 14: (1044, -800, 1202, 650, 4300)}
GRASS = (860, -800, 1202, 650, 5300)


def R(a, b): return (2 * a + b) // (2 * b)


def place(month): return (month - 7) % 12 + 1


def fill(x):
    r = []
    for i, v in enumerate(x):
        near = [x[j] for j in (i - 1, i + 1) if 0 <= j < len(x) and x[j] != M]
        r.append(v if v != M else R(sum(near), len(near)) if near else M)
    return r


def mean(x, least):
    k = [v for v in x if v != M]
    return R(sum(k), len(k)) if len(k) >= least else M


def days(year, i):
    m = (6 + i) % 12 + 1
    return calendar.monthrange(year if m >= 7 else year + 1, m)[1]


def total(x, year, least):
    k = [v for v in x if v != M]
    if len(k) == 12: return sum(v * days(year, i) for i, v in enumerate(x))
    return R(365 * sum(k), len(k)) if len(k) >= least else M


def line(kind, land):
    if kind == M: return None
    if land == 1 and (kind not in TABLE and kind != 10): return None
    return TABLE.get(kind, GRASS)


def clamp(x): return max(F(0), min(F(1), x))


def vapour(t):
    """611.2 exp(17.67 c / (c + 243.5)) in Pa for c = t/1000 - 273.15, as a fraction, to 50 digits."""
    c = Decimal(t) / 1000 - Decimal('273.15')
    return F((Decimal('17.67') * c / (c + Decimal('243.5'))).exp() * Decimal('611.2'))


def gpp_exact(sun, warm, cold, damp, press, ndvi, row):
    e, lo, hi, wet, dry = row
    q = F(damp, 10**8)
    vpd = max(F(0), vapour(warm) - press * q / (F(622, 1000) + F(378, 1000) * q))
    light = F(max(sun, 0), 1000) * F(864, 10000) * F(45, 100)
    leaf = clamp(F(124, 100) * F(ndvi, 10**6) - F(168, 1000))
    ft = clamp((F(cold - 273150, 1000) - F(lo, 100)) / F(hi - lo, 100))
    fv = clamp((dry - vpd) / (dry - wet))
    return light * leaf * F(e, 1000) * ft * fv * 10**6


def gpp(weather, ndvi, row):
    if row is None or ndvi == M or M in weather: return M
    x = gpp_exact(*weather, ndvi, row)
    return R(x.numerator, x.denominator)


def ratio(a, b, k): return R(k * a, b) if a != M and b != M and b > 0 else M


def year(y, aet, pet, ndvi, weather, kind, land=0, again=1, least=1, months=1):
    """aet, pet: 12 numbers, July first. ndvi, weather: 14, June first."""
    row = line(kind, land)
    g = [gpp(w, n, row) for w, n in zip(weather, fill(ndvi))]
    g = (fill(g) if again else g)[1:13]
    more = fill if again else list
    mai = more([ratio(a, p, 10**6) for a, p in zip(aet, pet)])
    wue = more([ratio(c, a, 1000) for c, a in zip(g, aet)])
    rwdi = [M if v == M else max(0, 10**6 - v) for v in mai]
    return dict(aet_total=total(aet, y, months), pet_total=total(pet, y, months), gpp=g, mai=mai, rwdi=rwdi, wue=wue,
                **{n + '_mean': mean(v, least) for n, v in dict(gpp=g, mai=mai, rwdi=rwdi, wue=wue).items()})


def drought(mais, season=(7, 8, 9, 10), limit=500_000, dry=1, need=1, blank=1):
    known = dry_years = 0; means = []
    for m in mais:
        x = [m[place(c) - 1] for c in season]; x = [v for v in x if v != M]
        if len(x) < need: continue
        known += 1
        if sum(v <= limit for v in x) >= dry: means.append(R(sum(x), len(x)))
    n = len(mais) if blank else known
    return (R(1000 * n, len(means)), R(sum(means), len(means))) if means else (M, M)
