"""The 28 worked examples of rule.md, section 7, with every variant named there, and the
counts and histories of its sections 3 and 6. Prints which agree. Takes about half a minute;
with the word `quick` the counts over all histories are left out."""
import sys
from itertools import product
from years import *

tally = {}


def check_that(group, name, got, expected):
    ok = got == expected
    tally.setdefault(group, []).append(ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name
          + ('' if ok else f': program {got}, rule {expected}'))


def numbers(text):
    return [int(v) for v in text.split()]


def all_years(text, n):
    """'6' stands for 6 in all n years."""
    v = numbers(text)
    return v * n if len(v) == 1 else v


def C(name, raw, expected=None, crop=9, group='examples', **args):
    y = numbers(raw)
    n = len(y)
    want = y if expected is None else all_years(expected, n)
    check_that(group, f'{name}: {raw} {args or ""}', version_4(y, [crop] * n, **args),
               [(c, 1) for c in want[:-1]] + [(want[-1], 0)])


CROP_B = [9, 10, 11, 8, 9, 10, 11]


def B(name, raw, expected=None, crop=CROP_B, group='examples', **args):
    y = numbers(raw)
    want = y if expected is None else all_years(expected, len(y))
    check_that(group, f'{name}: {raw} {args or ""}', version_3(y, crop[:len(y)], **args), want)


def A(name, raw, expected):
    check_that('examples', f'{name}: {raw}', merge(*numbers(raw)), expected)


C('1', '8 8 1 8 8 8', '8 8 9 8 8 8')
C('1 crop 0', '8 8 1 8 8 8', '8', crop=0)
C('2', '3 3 8 3 3 3')
C('3', '3 4 6 3 3 3', '3 4 4 3 3 3')
C('3 trees', '6 6 3 6 6 6', '6')
C('4', '6 7 6 12 6 6', '6')
C('5', '6 7 6 7 7 7', '7')
C('5 tie', '6 7 6 7 12 12', '6 6 6 6 12 12')
C('5 tie', '6 7 6 7 12 12', '7 7 7 7 12 12', later=1)
C('5 loser outside', '6 6 7 6 7 7', '6')
C('6', '6 7 6 7 6 8', '6 6 6 6 6 8')
C('6 four', '6 7 6 7 6 7', '6')
C('7', '6 7 6 7 12 7', '7')
C('8', '6 6 7 12 6 6', '6')
C('8', '6 6 7 7 6 6')
C('8', '6 6 7 7 6 6', '6', same=1)
C('8 two pairs', '6 7 7 6 6 7', '6 6 6 6 6 7', same=1)
C('8 no third 6', '12 6 7 1 6 12')
C('8 single first', '1 1 7 8 1 8', '1 1 7 8 9 8')
C('9', '6 7 6 7 8 6', '6 6 6 6 8 6')
C('9', '6 7 6 7 8 6', '6', again=1)
C('9', '1 7 1 8 7 1', '1 1 1 8 7 1')
C('9', '1 7 1 8 7 1', '1', again=1)
C('10', '6 3 6 3 3 3', '2 3 3 3 3 3')
C('11', '0 8 0 8 8 8')
C('11 all 0', '0 0 0 0 0 0')
C('12', '6 6 6 6 6 7')
C('12 then 6', '6 6 6 6 6 7 6', '6')
C('12 then 7', '6 6 6 6 6 7 7')
C('13', '6 6 6 6 6 7 6 7', '6 6 6 6 6 6 6 7')
C('14', '4 4 4 4 3 6 2', '4 4 4 4 3 3 2')
C('15', '6 6 6 6 6 7 12 6')
C('15 years 3 and 4', '6 6 7 12 6 6', '6')
C('16', '8 8 8 8 8 0 8')

A('17', '1 3 7 5 10 4', 1)
A('17 built 0', '0 3 7 5 10 4', 3)
A('17 water 0', '0 0 7 5 10 4', 7)
A('17 trees', '0 0 0 6 10 5', 6)
A('18', '0 0 0 5 10 5', 10)
A('18 shrubs', '0 0 0 5 8 5', 12)
A('18 usual -1', '0 0 0 5 8 -1', 8)
A('18 crop -1', '0 0 0 5 -1 5', 0)
A('19', '0 -1 -1 5 8 4', 8)
A('19 plant -1', '0 0 0 -1 8 4', 0)
A('19 built -1', '-1 3 7 5 8 4', 0)
check_that('examples', '20: 9 9 8', merge_before_2017_old([9, 9, 8], 11), 9)
check_that('examples', '20: 10 8 9', merge_before_2017_old([10, 8, 9], 11), 8)
check_that('examples', '20: 5 5 8, crop 11', merge_before_2017_old([5, 5, 8], 11), 11)

B('21', '8 0 6 8 8', '8 6 6 8 8')
B('21', '8 6 0 8 8', '8 6 6 8 8')
B('21', '0 0 8 8 0', '0 0 8 8 8')
B('21', '8 0 0 8 0', '8 0 0 8 8')
B('21', '0 6 0 8 0', '6 6 6 8 8')
B('22', '8 8 8 12 8 8 8', '8')
B('22 crop of year 4 is 0', '8 8 8 12 8 8 8', crop=[9, 10, 11, 0, 9, 10, 11])
B('22', '8 8 12 8 8 8 8')
B('22', '8 8 12 8 8 8 8', '8 8 11 8 8 8 8', third=1)
B('23', '3 3 3 8 3 3 3', '3 3 3 7 3 3 3')
B('23', '3 3 3 8 3 3 3', wet=1)
B('23', '3 3 3 8 3 3 3', '3', wet=2)
B('24', '1 1 1 8 1 1 1', '1 1 11 8 9 1 1')
B('24', '1 1 1 8 1 1 1', '1', town=1)
B('25', '1 1 1 6 1 1 1', '1')
B('25', '1 6 1 1 1 1 1')
B('26', '6 12 6 8 6 1 6', '6')
B('26 five', '6 8 6 8 6 8 6')
B('26 five years', '6 12 6 8 6')
B('27', '1 6 6 6 6 6 6', '6')
B('27', '1 9 8 8 8 8 8', '9 9 8 8 8 8 8')
B('28', '8 12 8', '8 10 8')
B('28', '1 8 9', '9 8 9')

# section 6, histories in the text
for raw, v4, v3 in (('6 6 6 7 7 7 7', None, None), ('6 6 6 7 6 6 6', '6', None),
                    ('6 6 7 7 6 6', None, None), ('6 6 7 12 6 6', '6', None),
                    ('6 6 7 6 7 7', '6', '6 6 7 7 7 7'),
                    ('6 6 7 6 7 7 7', '6 6 6 6 6 7 7', '6 6 7 7 7 7 7')):
    C('section 6 version 4', raw, v4, group='text')
    B('section 6 version 3', raw, v3, group='text')
B('section 6', '6 1 6 1 6 2 1', '6 6 6 6 6 2 1', group='text')
B('section 6', '6 1 6 1 6 2', group='text')

if 'quick' not in sys.argv:
    EIGHT = (0,) + KINDS

    def step_2(h, **args):
        """The kinds that part C gives for six years."""
        return [kind(c) for c, _ in version_4(h, [0] * 6, **args)]

    second = backwards = tie = single_left = point_5 = 0
    six = {}
    for h in product(EIGHT, repeat=6):
        r = six[h] = tuple(step_2(h))
        k = [None, *h]
        runs = sorted(len(x) for x in runs_of_single_years(k, MAY))
        point_5 += runs == [1, 2]
        if runs in ([2], [1, 2]):
            tie += tuple(step_2(h, later=1)) != r
        single_left += bool(runs_of_single_years([None, *r], MAY))
    for h, r in six.items():
        second += six[r] != r
        backwards += six[h[::-1]][::-1] != r
    check_that('counts', 'version 4, histories of six years', len(six), 262_144)
    check_that('counts', 'version 4, changed in a second round', second, 1152)
    check_that('counts', 'version 4, otherwise backwards in time', backwards, 3136)
    check_that('counts', 'version 4, keep a single year', single_left, 212)
    check_that('counts', 'version 4, depend on later', tie, 3108)
    check_that('counts', 'version 4, reach point 5', point_5, 212)
    # year 6 of seven years: step 3 compares year 5 as corrected with the raw year 7
    other = 0
    for h in product(KINDS, repeat=7):
        a = six[h[:6]][4]
        k6 = a if h[6] == a and (a, h[5]) in MAY else h[5]
        other += k6 != six[h[:6]][5]
    check_that('counts', 'version 4, year 6 changes with year 7', other, 68_208)

    crop = [9] * 7
    second = new = 0
    for h in product((1, 2, 6, 7, 8, 12), repeat=6):
        r = version_3(h, crop[:6])
        second += version_3(r, crop[:6]) != r
        new += not {kind(c) for c in r} <= set(h)
    check_that('counts', 'version 3, six years, changed in a second run', second, 18)
    check_that('counts', 'version 3, six years, a new kind', new, 726)
    second = 0
    for h in product((1, 2, 6, 7, 8, 12), repeat=7):
        r = version_3(h, crop)
        second += version_3(r, crop) != r
    check_that('counts', 'version 3, seven years, changed in a second run', second, 213)

for group, oks in tally.items():
    print(f'{group}: {sum(oks)} agree, {len(oks) - sum(oks)} differ')
