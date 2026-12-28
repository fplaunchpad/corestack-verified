"""Water use and drought of a pixel of 30 m: a plain program for
experiments/coverage/evapotranspiration/rule_2.md, one function for each step.

Every input and result is a Python int, M marks a missing value. In between, numbers are
exact fractions. The one real function, exp, is a decimal of 70 digits.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import floor

M = -1_000_000_000_000
DIGITS = 70
HALF = Fraction(1, 2)
seen = Counter()          # how often each branch was reached, for made_up.py


def note(name):
    seen[name] += 1


class Refused(Exception):
    """The input is refused; the text says why."""


def refuse_unless(ok, why):
    if not ok:
        raise Refused(why)


ARGS = dict(again=1, land=0, months=1, least=1, season=[7, 8, 9, 10], limit=500_000,
            dry=1, need=1, blank=1)
RANGES = dict(again=(0, 1), land=(0, 1), months=(1, 12), least=(1, 12),
              limit=(0, 10**9), dry=(1, 12), need=(1, 12), blank=(0, 1))
LISTS = dict(aet=(12, 0, 100_000), pet=(12, 0, 100_000),
             ndvi=(14, -1_000_000, 1_000_000), sun=(14, -100_000, 2_000_000),
             warm=(14, 180_000, 340_000), cold=(14, 180_000, 340_000),
             damp=(14, 0, 10_000_000), press=(14, 40_000, 110_000))


# ---------------------------------------------------------------- section 1

def R(a, b):
    """a / b to the nearest whole number, a half up."""
    assert b > 0
    if (2 * a) % (2 * b) == b:
        note('R: a half')
    return (2 * a + b) // (2 * b)


def clamp(x):
    return min(max(x, 0), 1)


def place(m):
    """The place of calendar month m in the crop year, 1 to 12."""
    return (m - 7) % 12 + 1


# ---------------------------------------------------------------- section 3

def fill(values):
    out = []
    for i, v in enumerate(values):
        if v == M:
            near = [values[j] for j in (i - 1, i + 1)
                    if 0 <= j < len(values) and values[j] != M]
            if len(near) == 2:
                note('fill: two neighbours')
            elif near:
                note('fill: one neighbour')
            else:
                note('fill: stays missing')
            v = R(sum(near), len(near)) if near else M
        out.append(v)
    return out


def annual_mean(values, least):
    present = [v for v in values if v != M]
    if len(present) < least:
        note('mean: missing')
        return M
    note('mean: figure')
    return R(sum(present), len(present))


def leap(y):
    return y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)


def annual_total(rates, y, months):
    present = [v for v in rates if v != M]
    if len(present) == 12:
        if leap(y + 1):
            note('total: whole leap year')
        else:
            note('total: whole year of 365 days')
        days = [31, 31, 30, 31, 30, 31, 31, 29 if leap(y + 1) else 28, 31, 30, 31, 30]
        return sum(v * d for v, d in zip(rates, days))
    if len(present) < months:
        note('total: missing')
        return M
    note('total: from some months')
    return R(365 * sum(present), len(present))


# ---------------------------------------------------------------- step 2

TABLE = {          # e, cold limits, dry limits
    1: (962, -800, 831, 650, 4600), 2: (1268, -800, 909, 800, 3100),
    3: (1086, -800, 1044, 650, 2300), 4: (1165, -600, 994, 650, 1650),
    5: (1051, -700, 950, 650, 2400), 6: (1281, -800, 861, 650, 4700),
    7: (841, -800, 880, 650, 4800), 8: (1239, -800, 1139, 650, 3200),
    9: (1206, -800, 1139, 650, 3100), 10: (860, -800, 1202, 650, 5300),
    12: (1044, -800, 1202, 650, 4300), 14: (1044, -800, 1202, 650, 4300)}


def parameters(kind, land):
    if kind == M:
        note('step 2: no class')
        return None
    if kind in TABLE:
        note('step 2: class of the table')
        return TABLE[kind]
    if land == 1:
        note('step 2: class without plants, none')
        return None
    note('step 2: class without plants, as grassland')
    return TABLE[10]


# ---------------------------------------------------------------- step 3

def saturation(warm):
    """es in Pa, a fraction within a relative 10^-68 of the real number."""
    c = Fraction(warm, 1000) - Fraction('273.15')
    x = Fraction('17.67') * c / (c + Fraction('243.5'))
    with localcontext() as ctx:
        ctx.prec = DIGITS
        power = (Decimal(x.numerator) / Decimal(x.denominator)).exp()
    return Fraction('611.2') * Fraction(power)


def humidity(damp, press):
    """ea in Pa."""
    q = Fraction(damp, 10**8)
    return press * q / (Fraction('0.622') + Fraction('0.378') * q)


def gpp_month(ndvi, sun, warm, cold, damp, press, par):
    """GPP of a month from filled NDVI. Gives (g, G, margin): the rounded number, the
    real number as a fraction, and the distance of G to the nearest half."""
    if par is None or M in (ndvi, sun, warm, cold, damp, press):
        note('step 3: missing')
        return M, None, None
    e, t_low, t_high, v_low, v_high = par
    light = Fraction(max(sun, 0), 1000) * Fraction('0.0864') * Fraction('0.45')
    leaf = clamp(Fraction('1.24') * Fraction(ndvi, 10**6) - Fraction('0.168'))
    t = Fraction(cold, 1000) - Fraction('273.15')
    f_t = clamp((t - Fraction(t_low, 100)) / Fraction(t_high - t_low, 100))
    V = max(saturation(warm) - humidity(damp, press), 0)
    f_v = clamp((v_high - V) / Fraction(v_high - v_low))
    if light == 0:
        note('step 3: no light')
    if leaf == 0:
        note('step 3: leaf 0')
    elif leaf == 1:
        note('step 3: leaf 1')
    if f_t == 0:
        note('step 3: too cold')
    elif f_t == 1:
        note('step 3: warm enough')
    else:
        note('step 3: on the ramp of cold')
    if V == 0:
        note('step 3: air not dry at all')
    if f_v == 0:
        note('step 3: too dry')
    elif f_v == 1:
        note('step 3: moist enough')
    else:
        note('step 3: on the ramp of dryness')
    G = 10**6 * light * leaf * Fraction(e, 1000) * f_t * f_v
    margin = abs(G - floor(G) - HALF)
    if G > 0:
        note('step 3: above 0')
    if margin < Fraction(1, 1000):
        note('step 3: within 0.001 of a half')
    return floor(G + HALF), G, margin


def gpp(year, par, again, given=None):
    """GPP of the 12 months, and what gpp_month says for all 14. `given`: 14 rounded
    values of another program, used in place of these, before the second fill."""
    ndvi = fill(year['ndvi'])
    detail = [gpp_month(ndvi[i], *(year[k][i] for k in
                        ('sun', 'warm', 'cold', 'damp', 'press')), par) for i in range(14)]
    g = [d[0] for d in detail] if given is None else list(given)
    if again == 1:
        g = fill(g)
    return g[1:13], detail


# ---------------------------------------------------------------- steps 4 to 6

def ratio(factor, over, under, again):
    out = []
    for a, b in zip(over, under):
        if a == M or b == M:
            note('ratio: missing')
            out.append(M)
        elif b == 0:
            note('ratio: divisor 0')
            out.append(M)
        else:
            note('ratio: figure')
            out.append(R(factor * a, b))
    return fill(out) if again == 1 else out


def mai(aet, pet, again):
    return ratio(10**6, aet, pet, again)


def rwdi(mai_values):
    return [M if v == M else max(0, 1_000_000 - v) for v in mai_values]


def wue(g, aet, again):
    return ratio(1000, g, aet, again)


# ---------------------------------------------------------------- step 8

def drought(mai_of_years, season, limit, dry, need, blank):
    """(return period, intensity) from the 12 values of step 4 of each year."""
    known, means = 0, []
    for values in mai_of_years:
        present = [values[place(m) - 1] for m in season]
        present = [v for v in present if v != M]
        if len(present) < need:
            note('step 8: unknown year')
            continue
        known += 1
        if limit in present:
            note('step 8: equal to the limit')
        if sum(v <= limit for v in present) >= dry:
            note('step 8: drought year')
            means.append(R(sum(present), len(present)))
        else:
            note('step 8: year without drought')
    D = len(means)
    N = len(mai_of_years) if blank == 1 else known
    if D == 0:
        if known == 0:
            note('step 8: no year known')
        else:
            note('step 8: no drought')
        return M, M
    if known < len(mai_of_years):
        note('step 8: drought and unknown years')
    return R(1000 * N, D), R(sum(means), D)


# ---------------------------------------------------------------- the whole

def between(x, low, high):
    return isinstance(x, int) and not isinstance(x, bool) and low <= x <= high


def check(first, years, a):
    refuse_unless(set(a) == set(ARGS), 'arguments: wrong names')
    for name, (low, high) in RANGES.items():
        refuse_unless(between(a[name], low, high), 'argument ' + name)
    s = a['season']
    refuse_unless(len(s) > 0 and all(between(m, 1, 12) for m in s)
                  and len(set(s)) == len(s), 'argument season')
    refuse_unless(a['dry'] <= len(s), 'dry larger than the season')
    refuse_unless(a['need'] <= len(s), 'need larger than the season')
    refuse_unless(between(first, 1900, 2100), 'first year')
    refuse_unless(1 <= len(years) <= 100, 'number of years')
    for year in years:
        for name, (length, low, high) in LISTS.items():
            refuse_unless(len(year[name]) == length, name + ': length')
            refuse_unless(all(v == M or between(v, low, high) for v in year[name]),
                          name + ': range')
        refuse_unless(year['kind'] == M or between(year['kind'], 0, 255), 'kind: range')


def whole_rule(first, years, given=None, **changed):
    """All steps for the crop years first, first + 1, ... Each year is a dict with the
    lists of section 2 and `kind`. Gives {'refused': why} or the figures. `detail` has
    (g, G, margin) of the 14 months of each year, G and margin as fractions.
    `given`, one list of 14 for each year, is for step 3 as in gpp."""
    a = dict(ARGS, **changed)
    try:
        check(first, years, a)
    except Refused as e:
        note('refused')
        return {'refused': str(e)}
    out = []
    for i, year in enumerate(years):
        g, detail = gpp(year, parameters(year['kind'], a['land']), a['again'],
                        None if given is None else given[i])
        m = mai(year['aet'], year['pet'], a['again'])
        months = {'gpp': g, 'mai': m, 'rwdi': rwdi(m), 'wue': wue(g, year['aet'], a['again'])}
        out.append({'aet': annual_total(year['aet'], first + i, a['months']),
                    'pet': annual_total(year['pet'], first + i, a['months']),
                    'months': months,
                    'means': {k: annual_mean(v, a['least']) for k, v in months.items()},
                    'detail': detail})
    period, strength = drought([y['months']['mai'] for y in out], a['season'], a['limit'],
                               a['dry'], a['need'], a['blank'])
    return {'years': out, 'return period': period, 'intensity': strength}
