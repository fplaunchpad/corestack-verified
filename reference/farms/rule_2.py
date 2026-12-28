"""The water and the drought of a farm: a plain program for
experiments/coverage/farms/rule_2.md, with a function for each section.

Numbers, missing numbers and refusals are as in rule_1.py, from which only these helpers come.
"""
from calendar import monthrange
from fractions import Fraction
from math import floor

from rule_1 import M, Refused, note, one_of, refuse_unless, whole, whole_or_missing  # noqa: F401

HALF = Fraction(1, 2)


# ---------------------------------------------------------------- section 1

def R(a, b):
    """a / b to the nearest whole number, and a half goes up."""
    exact = Fraction(a) / Fraction(b)
    note('R: exactly a half', exact.denominator == 2)
    return floor(exact + HALF)


MONTHS = [7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6]          # by place


def days_of_months(year):
    """The days of the 12 months of a crop year, by place."""
    return [monthrange(year if place <= 6 else year + 1, month)[1] for place, month in enumerate(MONTHS, 1)]


# ---------------------------------------------------------------- section 2

MARK = -9_999_000_000


def one_map(maps, B, P, low, by):
    """maps[map][band][pixel]. `value` and `place` are [band][pixel]."""
    one_of(low, 'mark', 'zero')
    one_of(by, 'band', 'pixel')
    K = len(maps)
    refuse_unless(1 <= K <= 100 and whole(B, 1, 100) and whole(P, 1, 10**8), 'Size')
    refuse_unless(all(len(m) == B and all(len(band) == P for band in m) for m in maps), 'Map')
    refuse_unless(all(whole_or_missing(v, -10**12, 10**12) for m in maps for band in m for v in band), 'Value')

    def there(v):
        note('map: exactly the mark', v == MARK)
        note('map: exactly 0', v == 0)
        return v != M and (v > MARK if low == 'mark' else v >= 0)

    value = [[M] * P for _ in range(B)]
    place = [[0] * P for _ in range(B)]
    for p in range(P):
        for b in range(B):
            if by == 'band':
                good = [k for k in range(K) if there(maps[k][b][p])]
            else:
                good = [k for k in range(K) if any(there(maps[k][other][p]) for other in range(B))]
            note('map: no map has it', not good)
            note('map: a later map', bool(good) and good[0] > 0)
            if good:
                if there(maps[good[0]][b][p]):
                    value[b][p], place[b][p] = maps[good[0]][b][p], good[0] + 1
                else:
                    note('map: a band is missing in the map of the pixel')
                    note('map: a later map has the missing band', any(there(maps[k][b][p]) for k in good[1:]))
    return {'value': value, 'place': place}


# ---------------------------------------------------------------- section 3

K_OF = {1: 2_019_969_684, 5: 10_160_608_479, 9: 7_319_421_837,
        2: 3_440_359_873, 6: 11_200_000_000, 10: 4_859_640_127,
        3: 5_680_578_163, 7: 10_980_030_316, 11: 2_839_391_521,
        4: 8_140_359_873, 8: 9_559_640_127, 12: 1_800_000_000}


def corrected(year, aet, x, gaps):
    """`months`, `year` and `count` are the answer. `W` and `W_year` are the exact values, which
    section 4 uses."""
    one_of(gaps, 'skip', 'empty', 'scale')
    refuse_unless(whole(year, 1900, 2098), 'Year')
    refuse_unless(len(aet) == 12, 'Months')
    refuse_unless(all(whole_or_missing(a, 0, 1_000_000) for a in aet), 'AET')
    refuse_unless(whole_or_missing(x, 0, 30_000), 'Intensity')
    days = days_of_months(year)
    W = [M if a == M or x == M else a * 10**10 + x * K_OF[month] for a, month in zip(aet, MONTHS)]
    with_W = [i for i in range(12) if W[i] != M]
    S = sum(W[i] * days[i] for i in with_W)
    T = sum(days[i] for i in with_W)
    note('corrected: no intensity', x == M)
    note('corrected: a leap year', sum(days) == 366)
    note('corrected: some months missing', 0 < len(with_W) < 12)
    if not with_W:
        note('corrected: no month')
        W_year = M
    elif gaps == 'skip':
        W_year = S
    elif gaps == 'empty':
        W_year = S if len(with_W) == 12 else M
    else:
        W_year = Fraction(S * sum(days), T)
        note('corrected: a year that is not whole', W_year.denominator > 1)
        if W_year.denominator == 1:
            W_year = int(W_year)

    def rounded(w):
        return M if w == M else R(w, 10**10)
    return {'months': [rounded(w) for w in W], 'year': rounded(W_year), 'count': len(with_W),
            'W': W, 'W_year': W_year}


# ---------------------------------------------------------------- section 4

def class_of(ratio):
    note('class: exactly 1/4', ratio == Fraction(1, 4))
    note('class: exactly 1/2', ratio == Fraction(1, 2))
    if ratio <= Fraction(1, 4):
        return 2
    if ratio <= Fraction(1, 2):
        return 1
    return 0


def adequacy(aet, pet, W, W_year, aetyear, petyear, water, annual, decide):
    """W and W_year are the exact values of section 3, in 10^-14 mm. W_year can be a Fraction."""
    one_of(water, 'raw', 'only', 'mixed')
    one_of(annual, 'band', 'corrected')
    one_of(decide, 'exact', 'rounded')
    refuse_unless(len(aet) == len(pet) == len(W) == 12, 'Months')
    refuse_unless(all(whole_or_missing(v, 0, 1_000_000) for v in list(aet) + list(pet)), 'Rate')
    refuse_unless(all(whole_or_missing(v, 0, 5 * 10**16) for v in W), 'Corrected')
    refuse_unless(whole_or_missing(aetyear, 0, 10**9) and whole_or_missing(petyear, 0, 10**9)
                  and (W_year == M or (type(W_year) in (int, Fraction) and 0 <= W_year <= 2 * 10**19)), 'Year')
    mai, classes, above = [], [], 0
    for a, e, w in zip(aet, pet, W):
        raw = M if a == M else a * 10**10
        used = raw if water == 'raw' else w
        if water == 'mixed' and w == M:
            note('adequacy: AET in place of W', a != M)
            used = raw
        note('adequacy: PET 0', e == 0)
        if used == M or e == M or e == 0:
            mai.append(M)
            classes.append(M)
            continue
        ratio = Fraction(used, e * 10**10)
        note('adequacy: a ratio of exactly 1', ratio == 1)
        above += ratio > 1
        ratio = min(ratio, 1)
        m = R(10_000 * ratio, 1)
        mai.append(m)
        classes.append(class_of(ratio if decide == 'exact' else Fraction(m, 10_000)))
        note('adequacy: rounding changes the class', class_of(ratio) != class_of(Fraction(m, 10_000)))
    season = [m for m in mai[:4] if m != M]
    note('adequacy: no month of the season', not season)
    note('adequacy: some months of the season', 0 < len(season) < 4)
    water_of_year = W_year
    if annual == 'band':
        water_of_year = M if aetyear == M else aetyear * 10**10
    note('adequacy: PET of the year 0', petyear == 0)
    if water_of_year == M or petyear == M or petyear == 0:
        year = M
    else:
        q = Fraction(water_of_year) / (petyear * 10**10)
        note('adequacy: the year is cut', q > 1)
        year = R(10_000 * min(q, 1), 1)
    return {'mai': mai, 'class': classes, 'season': R(sum(season), len(season)) if season else M,
            'year': year, 'above': above}


# ---------------------------------------------------------------- sections 5 and 6

def check_years(years):
    refuse_unless(len(years) <= 1000, 'Years')
    refuse_unless(all(len(mai) == 4 and len(classes) == 4 for mai, classes in years), 'Months')
    refuse_unless(all(whole_or_missing(v, 0, 10_000) for mai, _ in years for v in mai)
                  and all(whole_or_missing(c, 0, 2) for _, classes in years for c in classes), 'Value')
    refuse_unless(all((v == M) == (c == M) for mai, classes in years for v, c in zip(mai, classes)), 'Pair')


def years_that_count(years, need):
    """The years with at least `need` months, each with only the months that are there."""
    counted = []
    for mai, classes in years:
        months = [(v, c) for v, c in zip(mai, classes) if v != M]
        note('years: exactly `need` months', len(months) == need)
        note('years: one month too few', len(months) == need - 1)
        if len(months) >= need:
            counted.append(months)
    return counted


def figures(N, chosen):
    """Word, N, D, return period and intensity, when `chosen` are the drought years."""
    D = len(chosen)
    if N == 0:
        note('word: no data')
        return ('no data', N, D, M, M)
    if D == 0:
        note('word: none')
        return ('none', N, D, M, M)
    note('word: drought')
    means = [Fraction(sum(v for v, _ in months), len(months)) for months in chosen]
    return ('drought', N, D, R(100 * N, D), R(sum(means), D))


def droughts(years, need, dry):
    """years: ([MAI of July to October], [class of July to October])."""
    refuse_unless(whole(need, 1, 4), 'Need')
    refuse_unless(whole(dry, 1, 4), 'Dry')
    check_years(years)
    counted = years_that_count(years, need)

    def is_dry(months):
        dry_months = sum(c in (1, 2) for _, c in months)
        note('droughts: exactly `dry` months', dry_months == dry)
        note('droughts: one dry month too few', dry_months == dry - 1)
        note('droughts: fewer months than `dry`', len(months) < dry)
        return dry_months >= dry
    return figures(len(counted), [months for months in counted if is_dry(months)])


def moderate_and_severe(years, need, kind):
    one_of(kind, 'mode', 'worst')
    refuse_unless(whole(need, 1, 4), 'Need')
    check_years(years)
    counted = years_that_count(years, need)

    def type_of(months):
        classes = [c for _, c in months]
        if kind == 'worst':
            return max(classes)
        most = max(classes.count(c) for c in (0, 1, 2))
        among = [c for c in (0, 1, 2) if classes.count(c) == most]
        note('type: 0 and 1 equal', among == [0, 1])
        note('type: 0 and 2 equal', among == [0, 2])
        note('type: 1 and 2 equal', among == [1, 2])
        note('type: all three equal', among == [0, 1, 2])
        return max(among)
    return {name: figures(len(counted), [months for months in counted if type_of(months) == number])
            for name, number in (('moderate', 1), ('severe', 2))}
