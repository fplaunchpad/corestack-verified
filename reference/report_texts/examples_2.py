"""Every worked example of rule_2.md, numbers that stand in its other sentences, and limits and other
ways to the same answer that the examples leave out. Prints what differs, and a count.

A value of an example that is given in mm, percent or mm² is typed in the unit of section 1."""
import random
import sys
from datetime import date, timedelta
from fractions import Fraction as F

import rule_2 as two
from rule_2 import ABSENT, M

LAYER, LINE, DIFFER, BLANK, NONE, NAME = 1, 2, 3, 4, 5, 6      # the reasons of a missing figure
MANY = 200                # how many inputs are tried in another way
tally = {'example': [0, 0], 'text': [0, 0], 'own': [0, 0]}


def check(kind, name, got, expected):
    """`example`: a worked example. `text`: another sentence of the words. `own`: worked out by
    hand, or in another way, for this file."""
    ok = got == expected
    tally[kind][not ok] += 1
    if not ok:
        print(f'DIFFERS  {kind}  {name}: program {got}, expected {expected}')


def why(function, *args, **named):
    try:
        function(*args, **named)
    except two.Refused as e:
        return str(e)
    return 'accepted'


# ================================================================ sections 1 and 2

check('example', '1: R', [two.R(1, 2), two.R(-1, 2), two.R(-3, 2)], [1, 0, -1])
check('text', '1: cleaning', [two.clean(t) for t in ('  AZ-_\t\n\r b ', 'É–\u00a0Z', '', '-_-')], ['az b', 'É–\u00a0z', '', ''])
LINES = [(1, 50), (2, M), (3, 7), (3, 8), (4, 6), (4, 6), (6, 5), (6, 5), (6, 9)]
check('example', '2.1', [two.cell(two.by_key(LINES), key, 1) for key in range(1, 7)],
      [(50, 0), (M, BLANK), (M, DIFFER), (6, 0), (M, LINE), (M, DIFFER)])
check('example', '2.2 absent', [two.cell(two.by_key(ABSENT), key, 1) for key in range(1, 7)], [(M, LAYER)] * 6)
check('example', '2.2 empty', [two.cell(two.by_key([]), key, 1) for key in range(1, 7)], [(M, LINE)] * 6)
check('text', '2: M differs from a known value', two.cell({1: [(1, M), (1, 0)]}, 1, 1), (M, DIFFER))

# ================================================================ section 3


def years(*stamps):
    return [figure for figure, _ in two.work_years([(stamp, None) for stamp in stamps])]


def kinds(*texts):
    return [kind for _, kind in two.work_years([(None, text) for text in texts])]


NOT = (M, NAME)
check('example', '3.1', years('2019-07-05 12:04:33.44', '05-Jul-19 12:04:33', '5-7-2019', '2019/7/5', ' 2019-07-05T10:48:10.5 '), [(2019, 0)] * 5)
check('example', '3.2', years(None, '', '   '), [(M, BLANK)] * 3)
check('example', '3.3', years('29-02-2020', '29-02-2019', '29-02-1900'), [(2020, 0), NOT, NOT])
check('example', '3.4', years('2200-12-31', '2201-01-01', '1899-12-31', '1900-1-1'), [(2200, 0), NOT, NOT, (1900, 0)])
check('example', '3.5', years('05-Jul-2019T10:00', '2019-07-055', '19/07/05', '05-July-19', '2019', '05-13-2019'), [NOT] * 6)
check('example', '3.6', years('01-01-99'), [(2099, 0)])
check('example', '3.7', kinds('Agri Impact - HH,  Community', 'PLANTATION ', 'Un Identified', None, 'Agri Impact - HH,Community'), [2, 3, 0, 0, 0])
check('text', '3: the seven kinds', kinds('SWC - Landscape level impact', 'Agri Impact - HH, Community', 'Plantation', 'Irrigation - Site level impact', 'Irrigation Site level - Non RWH', 'Household Livelihood', 'Others - HH, Community'), [1, 2, 3, 4, 5, 6, 7])
check('own', '3: near misses', years('2019-07/05', '5/7/2019', '5-7-019', '5-7-20199', '2019-7-5t10', '2019-7-5.', '\t2019-7-5', '2019-7-5\n', '5-7-2019\n', '٢٠١٩-7-5', '5-7-19\t', '5- 7-2019', '2019-7', '5-ju-19', '05-\u017fep-19', '2019-0-5', '2019-7-0', '+5-7-2019', '0019-7-5', '19-7-5T'), [NOT] * 20)
check('own', '3: what fits', years('5-jUL-00', '29-FEB-2000', '29-02-00', '19-07-05', '2019/07/05Tx', '5-7-2019 T', '2019-7-5  ', '31-12-1900', '29-2-2200'), [(y, 0) for y in (2000, 2000, 2000, 2005, 2019, 2019, 2019, 1900)] + [NOT])


def is_date(y, m, d):
    try:
        date(y, m, d)
        return True
    except ValueError:
        return False


check('own', '3: all days of a year against the calendar of the library',
      [f'{y}-{m}-{d}' for y in (1900, 1904, 2000, 2019, 2100, 2200) for m in range(14) for d in range(33)
       if (years(f'{y}-{m}-{d}') == [(y, 0)]) != is_date(y, m, d)], [])

# ================================================================ section 4

SEASONS = 'kharif', 'rabi', 'zaid'


def seasons(answers, from_):
    """The seasons with a place, by name and year."""
    return {(SEASONS[i % 3], from_ + i // 3): (*a['figure'], a['k'], a['n'], a['days'], a['of'])
            for i, a in enumerate(answers) if a['n']}


FALL = [((2020, 6, 30), 14, 140_000), ((2020, 7, 14), 14, 14_000), ((2020, 10, 25), 14, M)]
Z, K, RABI = ('zaid', 2019), ('kharif', 2020), ('rabi', 2020)
for name, take, put, gaps, expected in (
        ('4.1', 'sum', 'start', 'skip', {Z: (140_000, 0, 1, 1, 1, 122), K: (14_000, 0, 1, 2, 27, 123)}),
        ('4.2', 'sum', 'days', 'skip', {Z: (10_000, 0, 1, 1, 1, 122), K: (144_000, 0, 2, 3, 27, 123), RABI: (M, BLANK, 0, 1, 0, 120)}),
        ('4.3', 'sum', 'days', 'strict', {Z: (10_000, 0, 1, 1, 1, 122), K: (M, BLANK, 2, 3, 27, 123), RABI: (M, BLANK, 0, 1, 0, 120)}),
        ('4.4 skip', 'last', 'start', 'skip', {Z: (140_000, 0, 1, 1, 1, 122), K: (14_000, 0, 1, 2, 27, 123)}),
        ('4.4 strict', 'last', 'days', 'strict', {Z: (140_000, 0, 1, 1, 1, 122), K: (M, BLANK, 1, 2, 27, 123)})):
    got = two.season_sums(FALL, 2019, 2020, put, take, gaps)
    check('example', name, seasons(got, 2019), expected)
    check('example', name + ', the others', [(a['figure'], a['k'], a['n']) for a in got if not a['n']], [((M, NONE), 0, 0)] * (6 - len(expected)))
check('example', '4.5', seasons(two.season_sums([((2020, 2, 28), 3, 1)], 2019, 2019, 'days', 'sum', 'skip'), 2019),
      {('rabi', 2019): (1, 0, 1, 1, 2, 121), ('zaid', 2019): (0, 0, 1, 1, 1, 122)})
check('example', '4.6', seasons(two.season_sums([((2020, 6, 30), 2, -1)], 2019, 2020, 'days', 'sum', 'skip'), 2019),
      {Z: (0, 0, 1, 1, 1, 122), K: (0, 0, 1, 1, 1, 123)})
check('example', '4.7', [why(two.season_sums, [((2020, 1, 1), 14, 0), ((2020, 1, day), 14, 0)], 2020, 2020, 'days', 'sum', 'skip') for day in (14, 15)], ['Range', 'accepted'])
check('example', '4.8', [(a['figure'], a['k'], a['n'], a['days']) for a in two.season_sums([], 2019, 2020, 'days', 'sum', 'skip')], [((M, NONE), 0, 0, 0)] * 6)
check('text', '4: days of the seasons', [[a['of'] for a in two.season_sums([], y, y, 'days', 'sum', 'skip')] for y in (2018, 2019, 1899 + 1, 2199)], [[123, 120, 122], [123, 121, 122], [123, 120, 122], [123, 120, 122]])
STARTS = [date(2017, 7, 1) + timedelta(14 * i) for i in range(230)]
check('text', '4: with steps of 14 days from 1 July 2017, 1 July lies in a period that begins in June', [max(d for d in STARTS if d <= date(y, 7, 1)).month for y in range(2018, 2026)], [6] * 8)
check('text', '17.4: 100 mm in a period from 24 June', seasons(two.season_sums([((2020, 6, 24), 14, 100_000)], 2019, 2020, 'days', 'sum', 'skip'), 2019),
      {Z: (50_000, 0, 1, 1, 7, 122), K: (50_000, 0, 1, 1, 7, 123)})
check('own', '4: a season without a place that has days', [(a['figure'], a['n'], a['days']) for a in two.season_sums([((2020, 6, 30), 14, 5)], 2020, 2020, 'start', 'sum', 'skip')][0], ((M, NONE), 0, 13))
check('own', '4: thirds are added before they are rounded', seasons(two.season_sums([((2020, 6, 30), 3, 1), ((2020, 10, 31), 3, 1)], 2020, 2020, 'days', 'sum', 'skip'), 2020)['kharif', 2020][0], 1)


def day_by_day(periods, from_, to, put, take, gaps):
    """Section 4 with a table of all days."""
    of_day = {}
    for i, (first, length, _) in enumerate(periods):
        for n in range(length):
            of_day[date(*first) + timedelta(n)] = i
    answers = []
    for y in range(from_, to + 1):
        for start, stop in ((date(y, 7, 1), date(y, 11, 1)), (date(y, 11, 1), date(y + 1, 3, 1)), (date(y + 1, 3, 1), date(y + 1, 7, 1))):
            all_days = [start + timedelta(n) for n in range((stop - start).days)]
            hit = [of_day[day] for day in all_days if day in of_day]
            if (put, take) == ('days', 'sum'):
                places = sorted(set(hit))
            else:
                places = [of_day[day] for day in all_days if day in of_day and date(*periods[of_day[day]][0]) == day]
            counts = [i for i in places if periods[i][2] != M]
            if not places:
                figure = (M, NONE)
            elif not counts or (gaps == 'strict' and len(counts) < len(places)):
                figure = (M, BLANK)
            elif take == 'last':
                figure = (periods[counts[-1]][2], 0)
            elif put == 'start':
                figure = (sum(periods[i][2] for i in counts), 0)
            else:
                figure = (two.R(sum(F(periods[i][2], periods[i][1]) for i in hit if periods[i][2] != M), 1), 0)
            answers.append({'figure': figure, 'k': len(counts), 'n': len(places), 'days': sum(periods[i][2] != M for i in hit), 'of': len(all_days)})
    return answers


r = random.Random(4)
for _ in range(MANY):
    day, periods = date(2019, 1, 1) + timedelta(r.randrange(200)), []
    for _ in range(r.randrange(40)):
        length = r.randint(1, 31)
        periods.append(((day.year, day.month, day.day), length, r.choice([M, r.randint(-9, 9), r.randint(0, 10**6)])))
        day += timedelta(length + r.choice([0, 0, 1, 40]))
    question = periods, 2019, 2019 + r.randrange(3), r.choice(['start', 'days']), r.choice(['sum', 'last']), r.choice(['skip', 'strict'])
    check('own', '4: day by day', two.season_sums(*question), day_by_day(*question))

# ================================================================ section 5

CENSUS = [(1, 1_000, 170, 330), (2, 1_000, 171, 331), (3, 1_000, 400, 0), (4, 0, 0, 0), (5, 1_000, M, 400), (6, 100, 60, 50)]


def groups(rows, need='both', gaps='skip', census=CENSUS, la=1_700, lb=3_300):
    a = two.many_of_two_groups(census, rows, la, lb, need, gaps)
    assert [v for v, _ in a['levels']] == list(dict.fromkeys(v for v in rows if v > 0))
    return a['without'], [v if reason == 0 else (v, reason) for _, (v, reason) in a['levels']], [v if reason == 0 else (v, reason) for v, reason in a['figures']], a['k'], a['n']


check('example', '5.1 both', groups([1, 2, 3]), (0, [0, 2, 1], [1, 1_000, 171, 331, 498], 3, 3))
check('example', '5.1 one', groups([1, 2, 3], 'one'), (0, [0, 2, 1], [2, 2_000, 571, 331, 1_098], 3, 3))
check('example', '5.2', groups([2, 2, M, 0, 4]), (2, [2, (M, NONE)], [1, 1_000, 171, 331, 498], 1, 2))
check('example', '5.3', groups([5, 6, 7]), (0, [(M, BLANK), (M, NONE), (M, LINE)], [(M, BLANK)] * 5, 0, 3))
check('example', '5.4', groups([1]), (0, [0], [0] * 5, 1, 1))
check('example', '5.5', groups([2, 6], gaps='strict'), (0, [2, (M, NONE)], [(M, NONE)] * 5, 1, 2))
check('example', '5.6', [groups([]), groups([M, M])], [(0, [], [(M, NONE)] * 5, 0, 0), (2, [], [(M, NONE)] * 5, 0, 0)])
check('example', '5.7', groups([9], census=[(9, 0, 0, M)])[1], [(M, BLANK)])
check('example', '5.8', [groups([8], census=[(8, 1_000, 400, 400), (8, 1_000, second, 400)])[1] for second in (400, 401)], [[2], [(M, DIFFER)]])
check('example', '5.9', groups([1], census=ABSENT), (0, [(M, LAYER)], [(M, LAYER)] * 5, 0, 1))
check('example', '5.10 la = 0', groups([1], census=[(1, 10, 0, 0)], la=0)[1], [0])
check('example', '5.10 la = 10,000', groups([1], census=[(1, 10, 10, 0)], la=10_000)[1], [0])
check('text', '17.6: 90% and 5%', groups([1], census=[(1, 1_000, 900, 50)])[1:3], ([1], [0] * 5))
check('own', '5: villages in the order of the rows', groups([3, 1, 2, 3])[1], [1, 0, 2])
check('own', '5: exactly all people', groups([1], census=[(1, 100, 50, 50)])[1:3], ([2], [1, 100, 50, 50, 0]))
check('own', '5: the first missing input gives the reason', groups([1], census=[(1, 5, M, 1), (1, 5, M, 2)])[1], [(M, BLANK)])

# ================================================================ section 6

LISTS = [(1, [11, 12]), (2, [12, 12, 0]), (3, [13, 99])]
MARKS = [(1, 1), (2, 0)]


def marked(lists=LISTS, marks=MARKS, villages=(11, 12, 13, 14), gaps='skip', W=4):
    a = two.villages_of_marked(W, lists, marks, list(villages), gaps)
    return {v['village']: (*v['figure'], v['k'], v['n']) for v in a['villages']}, a['counts'], a['without']


check('example', '6.1', marked(), ({11: (1, 0, 1, 1), 12: (1, 0, 2, 2), 13: (M, LINE, 0, 1), 14: (M, NONE, 0, 0)}, [2, 0, 2], 1))
check('example', '6.2', [marked(marks=[(1, 1), (2, M)], gaps=gaps)[0][12] for gaps in ('skip', 'strict')], [(1, 0, 1, 2), (M, BLANK, 1, 2)])
check('example', '6.3', marked(lists=ABSENT), ({v: (M, NONE, 0, 0) for v in (11, 12, 13, 14)}, [0, 0, 4], 4))
check('example', '6.4', [marked(marks=ABSENT)[0][v] for v in (11, 12)], [(M, LAYER, 0, 1), (M, LAYER, 0, 2)])
check('example', '6.5', [marked(lists=LISTS + [(1, [12, 11])])[0][v] for v in (11, 12)], [(M, NONE, 0, 0), (0, 0, 1, 1)])
check('own', '6: the same list twice', marked(lists=LISTS + [(1, [11, 12])]), marked())
check('own', '6: a key above W has no effect', marked(lists=LISTS + [(5, [14])], marks=MARKS + [(5, 1)]), marked())
check('own', '6: an empty list is a known list', marked(lists=LISTS + [(4, [])]), (marked()[0], [2, 0, 2], 0))
check('own', '6: the reason of the first watershed by number', marked(lists=[(2, [11]), (1, [11])], marks=[(1, M)], villages=[11], W=2)[0], {11: (M, BLANK, 0, 2)})

# ================================================================ section 7


def fish(r, z, t, l=300_000):
    a = two.good_for_fish(r, z, t, l)
    return (*a['score'], *a['flag'])


for name, r, z, t, score, flag in (('7.1', 300_001, 300_001, 0, 100, 1), ('7.2', 300_000, 300_001, 1, 66, 0), ('7.3', 300_001, 300_000, 0, 67, 0),
                                   ('7.4', 300_001, 300_001, -1, 67, 0), ('7.5', 0, 0, -1, 0, 0)):
    check('example', name, fish(r, z, t), (score, 0, flag, 0))
check('example', '7.6', [fish(M, 0, -1), fish(0, M, -1), fish(0, 0, M)], [(M, BLANK, M, BLANK)] * 3)
check('example', '7.7', fish(1_000_000, 1_000_000, 1, 1_000_000), (33, 0, 0, 0))
check('text', '7: the score is 100 exactly when the flag is 1', {(a[0] == 100) == (a[2] == 1) for a in (fish(r, z, t) for r in (0, 300_001) for z in (0, 300_001) for t in (-1, 0, 1))}, {True})
check('text', '17.11: drawn down until zaid', fish(900_000, 0, 0), (67, 0, 0, 0))

# ================================================================ section 8


def classes(lines, use, low=330_000, high=660_000, top='out'):
    got = two.class_and_score(lines, use, low, high, top)
    assert all(score == {1: 100, 2: 66, 3: 33, M: M}[value] for (value, _), score in got)
    return [value if reason == 0 else (value, reason) for (value, reason), _ in got]


check('example', '8.1', classes([(name, M) for name in ('HIGH', ' high_', 'Medium', 'LOW', 'Very High', None, 'No-Data', '')], 'name'), [1, 1, 2, 3, (M, NAME)] + [(M, BLANK)] * 3)
check('example', '8.2', classes([(None, v) for v in (329_999, 330_000, 660_000, 660_001)], 'either'), [3, 2, 2, 1])
check('example', '8.3', classes([(None, v) for v in (99, 100, 299, 300, 0, M)], 'number', 100, 300, 'in'), [3, 2, 2, 1, 3, (M, BLANK)])
check('example', '8.4', classes([('HIGH', 0), (None, M), ('Good', 900_000)], 'either'), [1, (M, BLANK), (M, NAME)])
check('example', '8.5', [classes([(None, 5), (None, 4)], 'number', 5, 5, top) for top in ('in', 'out')], [[1, 3], [2, 3]])
check('example', '8.6', classes([(None, 900_000)], 'name') + classes([('HIGH', M)], 'number'), [(M, BLANK)] * 2)
check('own', '8: scores', two.class_and_score([('high', M), ('medium', M), ('low', M), ('na', M)], 'name', 0, 0, 'in'), [((1, 0), 100), ((2, 0), 66), ((3, 0), 33), ((M, NAME), M)])

# ================================================================ section 9


def school(e, h, le=2_000, lh=8_000):
    return two.school_class(e, h, le, lh)


GREEN, YELLOW, RED, UNKNOWN = ((1, 0), 100), ((2, 0), 66), ((3, 0), 33), ((M, BLANK), M)
check('example', '9.1', school(1_999, 7_999), GREEN)
check('example', '9.2', [school(2_000, 7_999), school(1_999, 8_000), school(2_000, 8_000)], [YELLOW] * 3)
check('example', '9.3', school(2_001, 8_001), RED)
check('example', '9.4', [school(2_001, 8_000), school(2_000, 8_001), school(0, 20_000), school(5_000, 0)], [YELLOW] * 4)
check('example', '9.5', [school(M, 3_000), school(5_000, M), school(M, M)], [UNKNOWN] * 3)
check('example', '9.6', [school(0, 0, 0, 0), school(1, 1, 0, 0)], [YELLOW, RED])
check('text', '17.15: both are yellow', [school(0, 40_000), school(30_000, 500)], [YELLOW] * 2)

# ================================================================ section 10


def settled(*records):
    a = two.settlement_groups(list(records))
    return a['groups'], a['first']


check('example', '10.1', settled(('Asha', None), ('NA', None), ('asha ', None), ('Aba', None), (None, None)), ([2, 3, 2, 1, 3], [4, 1, 2]))
check('example', '10.2', settled(('Asha', 'Pond'), ('Asha', None), ('Asha', 'check-dam'), (None, 'Pond'), ('Asha Nagar', 'Pond')), ([2, 3, 1, 5, 4], [3, 1, 2, 5, 4]))
check('example', '10.3', settled(), ([], []))
check('example', '10.4', settled(('Asha1', None), ('Asha', None))[0], [2, 1])
check('own', '10: all without a name', settled(*[(name, 'x') for name in ('', ' - ', 'na', 'N/A', 'NO_data', None)])[0], [1] * 6)
check('own', '10: Unicode numbers and not halves of UTF-16', settled(('\U0001f33e', None), ('\uff21', None))[0], [2, 1])
check('own', '10: names that only look blank', settled(('n a', None), ('none', None), ('\u00a0', None), ('zz', None))[0], [1, 2, 4, 3])

# ================================================================ section 11


def rest(shares, least=5_000):
    a = two.shares_and_rest(shares, least)
    return [place for place, _ in a['order']], [percent for _, percent in a['order']], [v if reason == 0 else (v, reason) for v, reason in (a['rest'], a['shown'], a['over'])]


check('example', '11.1', rest([300_000, 500_000, 150_000]), ([2, 1, 3], [5_000, 3_000, 1_500], [500, 1, 0]))
check('example', '11.2', rest([500_000, 495_000])[2], [50, 0, 0])
check('example', '11.2, 494,999', rest([500_000, 494_999])[1:], ([5_000, 4_950], [50, 1, 0]))
check('example', '11.3', rest([200_000, 400_000, 200_000, 200_000]), ([2, 1, 3, 4], [4_000, 2_000, 2_000, 2_000], [0, 0, 0]))
check('example', '11.4', [rest([600_000, v])[2] for v in (405_000, 405_001)], [[-50, 0, 0], [-50, 0, 1]])
check('example', '11.5', rest([M, 400_000, M]), ([2, 1, 3], [4_000, M, M], [(M, BLANK)] * 3))
check('example', '11.6', rest([]), ([], [], [(M, NONE)] * 3))
check('example', '11.7', [rest([1_000_000]), rest([50])[1]], [([1], [10_000], [0, 0, 0]), [1]])
check('own', '11: a rest of -0.5 goes up', rest([1_000_000, 50])[2], [0, 0, 0])

# ================================================================ section 12

PATTERNS = [(5, 1, [1, 2]), (7, 0, [1]), (5, 1, [1, 3]), (9, 1, [1, 1])]


def stresses(patterns, W=3):
    a = two.stress_patterns(W, patterns)
    return [v if reason == 0 else (v, reason) for v, reason in a['watersheds'] + [a['stresses']]]


check('example', '12.1', stresses(PATTERNS), [2, 1, 1, 2])
check('example', '12.2', stresses(PATTERNS + [(7, 1, [])]), [2, 1, 1, 3])
check('example', '12.3', stresses([]), [0, 0, 0, 0])
check('example', '12.4', stresses(ABSENT), [(M, LAYER)] * 4)

# ================================================================ section 13


def mixed(*four):
    [((value, reason), there)] = two.one_group_or_several([four])
    return value, reason, there


check('example', '13.1', mixed(5, 0, 0, 0), (1, 0, [1, 0, 0, 0]))
check('example', '13.2', mixed(5, 1, 0, 0), (2, 0, [1, 1, 0, 0]))
check('example', '13.3', mixed(5, 1, M, 0), (2, 0, [1, 1, M, 0]))
check('example', '13.4', mixed(5, M, 0, 0), (M, BLANK, [1, M, 0, 0]))
check('example', '13.5', mixed(0, 0, 0, 0), (M, NONE, [0, 0, 0, 0]))
check('example', '13.6', [mixed(0, M, 0, 0), mixed(M, M, M, M)], [(M, BLANK, [0, M, 0, 0]), (M, BLANK, [M] * 4)])
check('example', '13.7', mixed(1, 1, 1, 1), (2, 0, [1] * 4))

# ================================================================ section 14

areas = two.acres_and_km2
check('example', '14.1 to 14.4', areas([10_000, 0, 10_000_000, 4_047]), [(24_711, 1), (0, 0), (24_710_538, 1_000), (10_000, 0)])
check('example', '14.5', areas([5_000, 4_999]), [(12_355, 1), (12_353, 0)])
check('example', '14.6', areas([M]), [(M, M)])
check('text', '14: the factor', [F(10_000) / (4_840 * F(9_144, 10_000)**2), 4_840 * F(9_144, 10_000)**2, F(390_625_000, 158_080_329) * 10**10 // 1], [F(390_625_000, 158_080_329), F(40_468_564_224, 10**7), 24_710_538_146])
check('own', '14: just below and just above a half of a ten-thousandth of an acre', [areas([a])[0][0] - F(390_625_000 * a, 158_080_329) for a in (1_935_160, 156_145_169)], [F(-79_040_164, 158_080_329), F(79_040_164, 158_080_329)])

BIG = [1_935_160 + 158_080_329 * n for n in range(0, 631, 10)]
check('own', '14: the same with whole numbers only', [acres for acres, _ in areas(BIG)], [(2 * 390_625_000 * a + 158_080_329) // (2 * 158_080_329) for a in BIG])

# ================================================================ section 15

RECORDS = [(1, status, 0) for status in (1, 2, 2, 2, 3, 3, 5, M)] + [(1, 2, 1)]
for with_, submitted in (('alone', 3), ('approved', 5), ('later', 6)):
    check('example', f'15.1 {with_}', two.works_by_status(RECORDS, with_), {'sides': [[1, submitted, 2, 0, 1, 1], [0] * 6], 'left out': 1})
check('example', '15.2', two.works_by_status([], 'alone'), {'sides': [[0] * 6] * 2, 'left out': 0})
check('example', '15.3', two.works_by_status([(2, 3, 0)], 'approved')['sides'], [[0] * 6, [0, 1, 1, 0, 0, 0]])

# ================================================================ section 16

fives = two.many_of_two_groups
check('example', '16: Argument before Range', why(fives, [(1, -1, 0, 0)], [], 10_001, 0, 'both', 'skip'), 'Argument')
check('example', '16: a line that is not asked for', why(fives, [(1, 1, -1, 0)], [2], 0, 0, 'both', 'skip'), 'Range')
check('example', '16: village 0', [why(fives, [], [0], 0, 0, 'both', 'skip'), why(fives, [(0, 1, 1, 0)], [], 0, 0, 'both', 'skip')], ['accepted', 'Range'])
sixes = two.villages_of_marked
check('example', '16: Size before Range', why(sixes, 1, [], [(1, 2)], [11, 11], 'skip'), 'Size')
check('example', '16: village 0 is asked for', why(sixes, 1, [], [], [0], 'skip'), 'Range')
check('example', '16: section 7', [why(two.good_for_fish, r, z, 0, 0) for r, z in ((1_000_000, 0), (1_000_001, 0), (1_000_001, M))], ['accepted', 'Range', 'Range'])
check('example', '16: section 8', [why(two.class_and_score, [('high', v)], 'name', 5, high, 'in') for v, high in ((0, 4), (-1, 5))], ['Argument', 'Range'])
check('example', '16: section 11', why(two.shares_and_rest, [-1] + [0] * 1_000, 0), 'Size')
check('own', '16: Argument before Size', why(two.shares_and_rest, [0] * 1_001, -1), 'Argument')
check('example', '16: section 12', [why(two.stress_patterns, 3, [(1, kind, [4])]) for kind in (1, 0)], ['Range', 'Range'])
check('example', '16: section 14', [why(areas, [10**11 + e]) for e in (0, 1)], ['accepted', 'Range'])
check('example', '16: section 4, put', why(two.season_sums, [], 2020, 2020, 'end', 'last', 'skip'), 'Argument')
check('example', '16: section 4, days', [why(two.season_sums, [((2020, 1, 1), n, 0)], 2020, 2020, 'days', 'last', 'skip') for n in (0, 1, 31, 32)], ['Range', 'accepted', 'accepted', 'Range'])
check('example', '16: 30 February', why(two.season_sums, [((2020, 2, 30), 1, 0)], 2020, 2020, 'days', 'last', 'skip'), 'Range')

# limits of size of the words that can be tried as they are
ones = [((1900 + n // 336, n // 28 % 12 + 1, n % 28 + 1), 1, 1) for n in range(10_001)]
check('own', '16: 10,000 periods', [why(two.season_sums, ones[:n], 2200, 2200, 'days', 'sum', 'skip') for n in (10_000, 10_001)], ['accepted', 'Size'])
check('own', '16: 100 years', [why(two.season_sums, [], 1900, to, 'days', 'sum', 'skip') for to in (1_999, 2_000)], ['accepted', 'Argument'])
check('own', '16: 1,000 characters, also of two halves in UTF-16', [why(two.settlement_groups, [('\U0001f33e' * n, None)]) for n in (1_000, 1_001)] + [why(two.work_years, [(None, ' ' * n)]) for n in (1_000, 1_001)], ['accepted', 'Size'] * 2)
check('own', '16: 1,000 shares', [why(two.shares_and_rest, [0] * n, 0) for n in (1_000, 1_001)], ['accepted', 'Size'])
check('own', '16: 100,000 watersheds', [why(two.stress_patterns, W, []) for W in (0, 1, 100_000, 100_001, F(3, 2), M)], ['Argument', 'accepted', 'accepted', 'Argument', 'Argument', 'Argument'])
check('own', '16: 100,000 entries', [why(two.stress_patterns, 1, [(1, 0, [1] * n)]) for n in (100_000, 100_001)] + [why(sixes, 1, [(2, [-7] * n)], [], [], 'skip') for n in (100_000, 100_001)], ['accepted', 'Size'] * 2)
check('own', '16: not whole', [why(areas, [F(1, 2)]), why(two.good_for_fish, 0, 0, 0, F(1, 2)), why(sixes, 1, [(1, [F(23, 2)])], [], [], 'skip')], ['Range', 'Argument', 'Range'])

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'), ('own', 'worked out by hand, or in another way')):
    good, bad = tally[kind]
    print(f'{good:5} of {good + bad} checks agree: {name}')
sys.exit(any(bad for _, bad in tally.values()))
