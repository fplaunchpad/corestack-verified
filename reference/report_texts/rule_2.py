"""Figures in the texts of the village and planning reports: a plain program for
experiments/coverage/report_texts/rule_2.md, with one function for each of the sections 3 to 15.

A missing number is M, and a missing text or date is None. A layer that is absent is ABSENT, else it
is a list of lines (key, field, ...). A figure is a pair (value, reason). A refusal is the exception
`Refused` with one of the reasons Argument, Size and Range.

Arguments that begin with `most_` are the limits of size of section 16. Their defaults are the
values of the words, and a test can lower them.
"""
import re
from collections import Counter
from datetime import date
from fractions import Fraction

M = -1_000_000_000_000
ABSENT = 'absent'
NO_LAYER, NO_LINE, DIFFER, BLANK, NO_ANSWER, NO_NAME = 1, 2, 3, 4, 5, 6

MOST_LINES = 10_000_000
MOST_TEXT = 1_000
MOST_WATERSHEDS = 100_000
FARTHEST = 20_015_114                     # m
MILLION = 1_000_000
BILLION = 1_000_000_000

seen = Counter()                          # how often the branches that have a name were reached
list_all = False                          # with True a refusal names all the reasons that hold


class Refused(Exception):
    pass


def note(name, reached=True):
    seen[name] += bool(reached)


# ---------------------------------------------------------------- sections 1, 2 and 16

def R(a, b, half=None):
    """The largest whole number that is at most a / b + 1/2. `half`: a name under which halves are
    counted."""
    q = Fraction(a) / b + Fraction(1, 2)
    if half:
        note(half, q.denominator == 1)
    return q.numerator // q.denominator


def clean(text):
    small = ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in text)
    spaced = ''.join(' ' if ord(c) in (45, 95, 9, 10, 13) else c for c in small)
    return ' '.join(word for word in spaced.split(' ') if word)


def outside(v, low, high):
    """Whether v is not a whole number from low to high."""
    return v != v // 1 or not low <= v <= high


def outside_or_known(v, low, high):
    """As `outside`, where v can also be M."""
    return v != M and outside(v, low, high)


def refuse_first(argument, size, range_):
    """The three are asked in this order, and each only when those before do not hold."""
    if list_all:
        raise Refused([name for name, holds in (('Argument', argument), ('Size', size), ('Range', range_)) if holds()])
    if argument():
        raise Refused('Argument')
    if size():
        raise Refused('Size')
    if range_():
        raise Refused('Range')


def never():
    return False


def lines_of(layer):
    return [] if layer == ABSENT else layer


def by_key(layer):
    """The lines of a layer by their key, or ABSENT."""
    if layer == ABSENT:
        return ABSENT
    lines = {}
    for line in layer:
        lines.setdefault(line[0], []).append(line)
    return lines


def cell(lines, key, field):
    """Section 2. `lines` comes from `by_key`, and field 1 is the first one behind the key."""
    if lines == ABSENT:
        note('2 no layer')
        return M, NO_LAYER
    values = [line[field] for line in lines.get(key, [])]
    if not values:
        note('2 no line')
        return M, NO_LINE
    if any(v != values[0] for v in values):
        note('2 differ')
        note('2 differ, one of them blank', M in values)
        return M, DIFFER
    if values[0] == M:
        note('2 blank')
        return M, BLANK
    note('2 two lines that agree', len(values) > 1)
    return values[0], 0


def plain(v):
    """The figure of a plain value."""
    return (M, BLANK) if v == M else (v, 0)


def first_missing(figures):
    """The reason of the first figure that is missing, 0 when all are known."""
    return next((reason for _, reason in figures if reason), 0)


def with_gaps(figures, gaps):
    """Section 2, lists with gaps. Gives the known values, the reason of the figure over the list, k
    and n. When the reason is 0 the figure is made of the known values."""
    known = [v for v, reason in figures if reason == 0]
    k, n = len(known), len(figures)
    if n == 0:
        note('2 a list of gaps with no place')
        return known, NO_ANSWER, k, n
    if gaps == 'strict' and k < n:
        note('2 strict, and not all are missing', k > 0)
        return known, first_missing(figures), k, n
    if k == 0:
        note('2 skip, and all are missing')
        return known, figures[0][1], k, n
    note('2 skip, and some are missing', k < n)
    return known, 0, k, n


def bad_gaps(gaps):
    return gaps not in ('strict', 'skip')


# ---------------------------------------------------------------- section 3

KINDS_OF_WORK = {
    'swc landscape level impact': 1,
    'agri impact hh, community': 2,
    'plantation': 3,
    'irrigation site level impact': 4,
    'irrigation site level non rwh': 5,
    'household livelihood': 6,
    'others hh, community': 7,
}
MONTHS = ['jan', 'feb', 'mar', 'apr', 'may', 'jun', 'jul', 'aug', 'sep', 'oct', 'nov', 'dec']
YEAR_FIRST = re.compile(r'([0-9]{4})([-/])([0-9]{1,2})\2([0-9]{1,2})(?:[ T]|\Z)')
DAY_FIRST = re.compile(r'([0-9]{1,2})-([0-9]{1,2}|[A-Za-z]{3})-([0-9]{4}|[0-9]{2})(?: |\Z)')


def days_in(year, month):
    if month == 2:
        return 29 if year % 4 == 0 and (year % 100 != 0 or year % 400 == 0) else 28
    return 30 if month in (4, 6, 9, 11) else 31


def year_of(stamp):
    if stamp is None:
        note('3 a stamp that is missing')
        return M, BLANK
    stamp = stamp.strip(' ')
    if not stamp:
        note('3 a stamp of nothing but spaces')
        return M, BLANK
    if found := YEAR_FIRST.match(stamp):
        note('3 form a')
        year, month, day = int(found[1]), int(found[3]), int(found[4])
    elif found := DAY_FIRST.match(stamp):
        day, year = int(found[1]), int(found[3])
        if found[2].isdigit():
            note('3 form b')
            month = int(found[2])
        else:
            note('3 form c')
            name = found[2].lower()
            if name not in MONTHS:
                note('3 three letters that are no month')
                return M, NO_NAME
            month = MONTHS.index(name) + 1
        if len(found[3]) == 2:
            note('3 a year of two digits')
            year += 2000
    else:
        note('3 no form fits')
        return M, NO_NAME
    if not 1900 <= year <= 2200 or not 1 <= month <= 12 or not 1 <= day <= days_in(year, month):
        note('3 a form that is no date')
        return M, NO_NAME
    note('3 a 29 February', (month, day) == (2, 29))
    return year, 0


def work_years(works, most_lines=MOST_LINES, most_text=MOST_TEXT):
    """Section 3. works: (stamp, kind). Gives for each the figure of its year, and its kind."""
    refuse_first(
        never,
        lambda: len(works) > most_lines or any(t is not None and len(t) > most_text for work in works for t in work),
        never)
    return [(year_of(stamp), 0 if kind is None else KINDS_OF_WORK.get(clean(kind), 0)) for stamp, kind in works]


# ---------------------------------------------------------------- section 4

def is_no_date(day):
    """Whether a triple (year, month, day) is no date from 1 January 1900 to 31 December 2201."""
    if day is None:
        return True
    y, m, d = day
    return outside(y, 1900, 2201) or outside(m, 1, 12) or outside(d, 1, days_in(y, m))


def seasons_of(y):
    """The first and the last day of kharif, rabi and zaid, as numbers of days."""
    return [(date(y, 7, 1).toordinal(), date(y, 10, 31).toordinal()),
            (date(y, 11, 1).toordinal(), date(y + 1, 3, 1).toordinal() - 1),
            (date(y + 1, 3, 1).toordinal(), date(y + 1, 6, 30).toordinal())]


def season_sums(periods, from_, to, put, take, gaps, most_periods=10_000):
    """Section 4. periods: ((year, month, day), length, value). Gives for each year and season the
    figure, k, n, the days with a known value, and the days of the season."""
    def out_of_range():
        last = 0
        for day, length, v in periods:
            if is_no_date(day) or outside(length, 1, 31) or outside_or_known(v, -BILLION, BILLION):
                return True
            first = date(*day).toordinal()
            if first <= last:
                return True
            last = first + length - 1
        return False

    refuse_first(
        lambda: (outside(from_, 1900, 2200) or outside(to, 1900, 2200) or from_ > to or to - from_ + 1 > 100
                 or put not in ('start', 'days') or take not in ('sum', 'last') or bad_gaps(gaps)),
        lambda: len(periods) > most_periods,
        out_of_range)
    spans = [(date(*day).toordinal(), length, v) for day, length, v in periods]
    answers = []
    for y in range(from_, to + 1):
        for start, end in seasons_of(y):
            places, days = [], 0
            for first, length, v in spans:
                shared = min(end, first + length - 1) - max(start, first) + 1
                if shared <= 0:
                    continue
                if v != M:
                    days += shared
                value, reason = plain(v)
                note('4 a period over the border of two seasons', shared < length)
                if take == 'sum' and put == 'days':
                    places.append((M if reason else Fraction(value * shared, length), reason))
                elif start <= first:
                    places.append((value, reason))
            known, reason, k, n = with_gaps(places, gaps)
            note('4 days of the season without a place', n == 0 and days > 0)
            if reason:
                value = M
            elif take == 'last':
                note('4 the last place is missing and does not count', places[-1][1] != 0)
                value = known[-1]
            else:
                value = R(sum(known), 1, '4 a half in a sum')
                note('4 a sum of fractions below 0', sum(known) < 0)
            answers.append({'figure': (value, reason), 'k': k, 'n': n, 'days': days, 'of': end - start + 1})
    return answers


# ---------------------------------------------------------------- section 5

def many_of_two_groups(census, rows, la, lb, need, gaps, most_lines=MOST_LINES):
    """Section 5. census: (village, p, a, b). Gives the rows without a number, the level of each
    village, and five figures: marked villages, their people, those of the two groups, the others."""
    refuse_first(
        lambda: outside(la, 0, 10_000) or outside(lb, 0, 10_000) or need not in ('both', 'one') or bad_gaps(gaps),
        lambda: len(lines_of(census)) > most_lines or len(rows) > most_lines,
        lambda: (any(outside(line[0], 1, BILLION) or any(outside_or_known(v, 0, 10**8) for v in line[1:]) for line in lines_of(census))
                 or any(outside_or_known(v, -BILLION, BILLION) for v in rows)))
    numbers = [v for v in rows if v >= 1]
    villages = list(dict.fromkeys(numbers))
    note('5 a village in two rows', len(villages) < len(numbers))
    lines = by_key(census)
    levels, places = [], []
    for village in villages:
        inputs = [cell(lines, village, field) for field in (1, 2, 3)]
        (p, _), (a, _), (b, _) = inputs
        reason = first_missing(inputs)
        if reason == 0 and (p == 0 or a + b > p):
            note('5 nobody lives there', p == 0)
            note('5 more in the groups than in the village', a + b > p)
            reason = NO_ANSWER
        if reason:
            levels.append((village, (M, reason)))
            places.append((M, reason))
            continue
        note('5 exactly the first limit', 10_000 * a == la * p)
        note('5 exactly the second limit', 10_000 * b == lb * p)
        level = (10_000 * a > la * p) + (10_000 * b > lb * p)
        levels.append((village, (level, 0)))
        marked = level == 2 or (need == 'one' and level == 1)
        places.append(((1, p, a, b, p - a - b) if marked else (0, 0, 0, 0, 0), 0))
    known, reason, k, n = with_gaps(places, gaps)
    note('5 known villages, and none is marked', reason == 0 and not any(v[0] for v in known))
    return {'without': len(rows) - len(numbers), 'levels': levels,
            'figures': [(M, reason) if reason else (sum(v[i] for v in known), 0) for i in range(5)],
            'k': k, 'n': n}


# ---------------------------------------------------------------- section 6

def villages_of_marked(W, lists, marks, villages, gaps, most_lines=MOST_LINES, most_entries=100_000):
    """Section 6. lists: (watershed, list or M). marks: (watershed, m). Gives the figure with k and n
    of each village, how many of them have 1, 0 and M, and the watersheds without a known list."""
    refuse_first(
        lambda: outside(W, 1, MOST_WATERSHEDS) or bad_gaps(gaps),
        lambda: (max(len(lines_of(lists)), len(lines_of(marks)), len(villages)) > most_lines
                 or any(entries != M and len(entries) > most_entries for _, entries in lines_of(lists))
                 or any(v == v // 1 and times > 1 for v, times in Counter(villages).items())),
        lambda: (any(key != key // 1 or key < 1 for key, _ in lines_of(lists) + lines_of(marks))
                 or any(v != v // 1 for _, entries in lines_of(lists) if entries != M for v in entries)
                 or any(outside_or_known(m, 0, 1) for _, m in lines_of(marks))
                 or any(outside(v, 1, BILLION) for v in villages)))
    lists, marks = by_key(lists), by_key(marks)
    places = {village: [] for village in villages}
    without = 0
    for watershed in range(1, W + 1):
        entries, reason = cell(lists, watershed, 1)
        if reason:
            without += 1
            continue
        mark = cell(marks, watershed, 1)
        note('6 a village twice in one list', any(v in places for v, times in Counter(entries).items() if times > 1))
        for village in set(entries):
            if village in places:         # numbers below 1 are never asked for
                places[village].append(mark)
    answers = []
    for village in villages:
        known, reason, k, n = with_gaps(places[village], gaps)
        note('6 a missing mark beside a 1', k < n and 1 in known)
        answers.append({'village': village, 'figure': (M, reason) if reason else (max(known), 0), 'k': k, 'n': n})
    values = [answer['figure'][0] for answer in answers]
    return {'villages': answers, 'counts': [values.count(1), values.count(0), values.count(M)], 'without': without}


# ---------------------------------------------------------------- section 7

def good_for_fish(r, z, t, l):
    """Section 7. Gives the figures of the score and of the flag."""
    refuse_first(
        lambda: outside(l, 0, MILLION),
        never,
        lambda: outside_or_known(r, 0, MILLION) or outside_or_known(z, 0, MILLION) or outside_or_known(t, -1, 1))
    reason = first_missing([plain(r), plain(z), plain(t)])
    if reason:
        note('7 a missing input')
        return {'score': (M, reason), 'flag': (M, reason)}
    note('7 a share of exactly the limit', l in (r, z))
    score = 34 * (r > l) + 33 * (z > l) + 33 * (t != -1)
    return {'score': (score, 0), 'flag': (int(r > l and z > l and t != -1), 0)}


# ---------------------------------------------------------------- section 8

SCORES = {1: 100, 2: 66, 3: 33, M: M}


def class_by_name(name):
    text = '' if name is None else clean(name)
    if text in ('', 'no data'):
        note('8 a blank name')
        return M, BLANK
    if text not in ('high', 'medium', 'low'):
        note('8 a name that is not in the list')
        return M, NO_NAME
    return ('high', 'medium', 'low').index(text) + 1, 0


def class_by_number(v, low, high, top):
    if v == M:
        return M, BLANK
    note('8 a number at `low`', v == low)
    note('8 a number at `high`', v == high)
    if v < low:
        return 3, 0
    if v > high or (top == 'in' and v == high):
        return 1, 0
    return 2, 0


def class_and_score(lines, use, low, high, top, most_lines=MOST_LINES, most_text=MOST_TEXT):
    """Section 8. lines: (name, v). Gives for each the figure of the class, and the score."""
    refuse_first(
        lambda: (use not in ('name', 'number', 'either') or top not in ('in', 'out')
                 or outside(low, 0, BILLION) or outside(high, 0, BILLION) or low > high),
        lambda: len(lines) > most_lines or any(name is not None and len(name) > most_text for name, _ in lines),
        lambda: any(outside_or_known(v, 0, BILLION) for _, v in lines))
    answers = []
    for name, v in lines:
        if use == 'number':
            figure = class_by_number(v, low, high, top)
        else:
            figure = class_by_name(name)
            if use == 'either' and figure[1] == BLANK:
                note('8 the number in place of a blank name')
                figure = class_by_number(v, low, high, top)
        answers.append((figure, SCORES[figure[0]]))
    return answers


# ---------------------------------------------------------------- section 9

def school_class(e, h, le, lh):
    """Section 9. Gives the figure of the class, and the score."""
    refuse_first(
        lambda: outside(le, 0, FARTHEST) or outside(lh, 0, FARTHEST),
        never,
        lambda: outside_or_known(e, 0, FARTHEST) or outside_or_known(h, 0, FARTHEST))
    reason = first_missing([plain(e), plain(h)])
    note('9 a missing distance', reason)
    note('9 exactly the limit of `e`', e == le)
    note('9 exactly the limit of `h`', h == lh)
    if reason:
        number = M
    elif e > le and h > lh:
        number = 3
    elif e < le and h < lh:
        number = 1
    else:
        note('9 one near and one far', (e < le and h > lh) or (e > le and h < lh))
        number = 2
    return (number, reason), SCORES[number]


# ---------------------------------------------------------------- section 10

def settlement_groups(records, most_lines=MOST_LINES, most_text=MOST_TEXT):
    """Section 10. records: (settlement, type). Gives the number of the group of each record, and the
    first record of each group."""
    refuse_first(
        never,
        lambda: len(records) > most_lines or any(t is not None and len(t) > most_text for record in records for t in record),
        never)

    def name(text):
        """Sorts by Unicode numbers, and without a name last."""
        cleaned = '' if text is None else clean(text)
        return (1, '') if cleaned in ('', 'na', 'n/a', 'no data') else (0, cleaned)

    names = [(name(settlement), name(kind)) for settlement, kind in records]
    order = sorted(set(names))
    note('10 a group of records that are written in two ways', len({(r, n) for r, n in zip(map(tuple, records), names)}) > len(order))
    note('10 a settlement without a name', any(settlement == (1, '') for settlement, _ in names))
    note('10 one name begins with another', any(a[0][1] and b[0][1] != a[0][1] and b[0][1].startswith(a[0][1]) for a in order for b in order))
    number = {pair: i for i, pair in enumerate(order, 1)}
    return {'groups': [number[pair] for pair in names], 'first': [names.index(pair) + 1 for pair in order]}


# ---------------------------------------------------------------- section 11

def shares_and_rest(shares, least, most_shares=1_000):
    """Section 11. Gives (place, percent) in the order of the shares, and the figures of the percent
    of the rest, of shown and of over."""
    refuse_first(
        lambda: outside(least, 0, MILLION),
        lambda: len(shares) > most_shares,
        lambda: any(outside_or_known(v, 0, MILLION) for v in shares))
    order = sorted(range(len(shares)), key=lambda i: (-shares[i], i))      # M is below every share
    times = Counter(v for v in shares if v != M).values()
    note('11 two equal shares', 2 in times)
    note('11 three equal shares or more', any(t > 2 for t in times))
    ordered = [(i + 1, M if shares[i] == M else R(shares[i], 100, '11 a half in a share')) for i in order]
    if not shares:
        rest = [(M, NO_ANSWER)] * 3
    elif M in shares:
        rest = [(M, BLANK)] * 3
    else:
        left = MILLION - sum(shares)
        note('11 a rest of exactly `least`', left == least)
        note('11 a rest of exactly -`least`', left == -least)
        note('11 a rest below 0', left < 0)
        note('11 a half in a rest below 0', left < 0 and left % 100 == 50)
        rest = [(R(left, 100, '11 a half in the rest'), 0), (int(left > least), 0), (int(left < -least), 0)]
    return {'order': ordered, 'rest': rest[0], 'shown': rest[1], 'over': rest[2]}


# ---------------------------------------------------------------- section 12

def stress_patterns(W, patterns, most_lines=MOST_LINES, most_entries=100_000):
    """Section 12. patterns: ABSENT, or (number, kind, watersheds). Gives the figure of each
    watershed, and that of the number of different stresses."""
    refuse_first(
        lambda: outside(W, 1, MOST_WATERSHEDS),
        lambda: len(lines_of(patterns)) > most_lines or any(len(those) > most_entries for _, _, those in lines_of(patterns)),
        lambda: any(outside(number, 1, BILLION) or outside(kind, 0, 1) or any(outside(w, 1, W) for w in those)
                    for number, kind, those in lines_of(patterns)))
    if patterns == ABSENT:
        note('12 absent')
        return {'watersheds': [(M, NO_LAYER)] * W, 'stresses': (M, NO_LAYER)}
    where = {}                            # the watersheds of each stress
    for number, kind, those in patterns:
        if kind == 1:
            note('12 a stress in two lines', number in where)
            note('12 a watershed twice in a list', len(set(those)) < len(those))
            where.setdefault(number, set()).update(those)
    note('12 a number with both kinds', any(kind == 0 and number in where for number, kind, _ in patterns))
    times = Counter(w for those in where.values() for w in those)
    return {'watersheds': [(times[w], 0) for w in range(1, W + 1)], 'stresses': (len(where), 0)}


# ---------------------------------------------------------------- section 13

def one_group_or_several(settlements, most_lines=MOST_LINES):
    """Section 13. settlements: the households of four groups. Gives for each the figure of the
    class, and for each group 1, 0 or M."""
    refuse_first(
        never,
        lambda: len(settlements) > most_lines,
        lambda: any(outside_or_known(v, 0, 10**7) for four in settlements for v in four))
    answers = []
    for four in settlements:
        there = [M if v == M else int(v > 0) for v in four]
        g, m = there.count(1), there.count(M)
        note('13 two groups or more, and a missing one', g >= 2 and m > 0)
        note('13 one group, and a missing one', g == 1 and m > 0)
        if g >= 2:
            figure = 2, 0
        elif m > 0:
            figure = M, BLANK
        elif g == 1:
            figure = 1, 0
        else:
            note('13 four times 0')
            figure = M, NO_ANSWER
        answers.append((figure, there))
    return answers


# ---------------------------------------------------------------- section 14

def acres_and_km2(areas, most_lines=MOST_LINES):
    """Section 14. Gives for each area ten-thousandths of an acre and hundredths of a km²."""
    refuse_first(
        never,
        lambda: len(areas) > most_lines,
        lambda: any(outside_or_known(v, 0, 10**11) for v in areas))
    return [(M, M) if v == M else (R(390_625_000 * v, 158_080_329), R(v, 10_000, '14 a half in km²')) for v in areas]


# ---------------------------------------------------------------- section 15

SUBMITTED = {'alone': (2,), 'approved': (2, 3), 'later': (2, 3, 4, 5)}


def works_by_status(records, with_, most_lines=MOST_LINES):
    """Section 15. records: (side, status, out). Gives for each side the numbers of pending,
    submitted, approved, reverted, rejected and without a status, and how many are left out."""
    refuse_first(
        lambda: with_ not in SUBMITTED,
        lambda: len(records) > most_lines,
        lambda: any(outside(side, 1, 2) or outside_or_known(status, 1, 5) or outside(out, 0, 1)
                    for side, status, out in records))
    sides = []
    for side in (1, 2):
        times = Counter(status for s, status, out in records if s == side and out == 0)
        submitted = sum(times[status] for status in SUBMITTED[with_])
        sides.append([times[1], submitted, times[3], times[4], times[5], times[M]])
    return {'sides': sides, 'left out': sum(out for _, _, out in records)}
