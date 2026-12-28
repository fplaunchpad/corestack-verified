"""The 19 worked examples of rule.md, section 5. Prints which agree."""
from areas import *

PIXEL = 1_000_000
tally = {}


def check_that(example, name, got, expected):
    ok = got == expected
    tally[example] = tally.get(example, True) and ok
    print(f"{'agrees  ' if ok else 'DIFFERS '} {example:2}. {name}"
          + ('' if ok else f': program {got}, rule {expected}'))


def one_row(maps, t, pixel=PIXEL):
    """The results by name, for one row of pixels in watershed 1."""
    n = len(maps[0])
    [(whole, results)] = class_areas(1, 1, n, [pixel], [[1] * n], [[m] for m in maps],
                                     t['fill'], t['figures'])
    return {'whole': whole, **dict(zip(t['names'], results))}


def figures(example, got, **expected):
    """Each expected figure is (area, open, share), with None for a number that is not given."""
    for name, numbers in expected.items():
        name = name.replace('_', ' ')
        area, open_, _, share = got[name]
        for what, value, want in zip(('area', 'open', 'share'), (area, open_, share), numbers):
            if want is not None:
                check_that(example, f'{name}, {what}', value, want)


# 1 and 2
eight = any_classes([8])
got = one_row([[8, 8, 6, M]], eight)
figures(1, got, classes=(2_000_000, 1_000_000, 500_000))
check_that(1, 'whole', got['whole'], 4_000_000)
figures(2, one_row([[8, 8, 6, M]], {**eight, 'fill': [0]}), classes=(2_000_000, 0, 500_000))

# 3
t = any_classes([(8, 11)])
got = class_areas(3, 2, 3, [1_000_000, 999_993], [[1, 1, 0], [1, 2, 2]], [[[8, 6, 8], [8, 8, 6]]],
                  t['fill'], t['figures'])
check_that(3, 'watershed 1', got[0], (2_999_993, [(1_999_993, 0, 2_999_993, 666_666)]))
check_that(3, 'watershed 2', got[1], (1_999_986, [(999_993, 0, 1_999_986, 500_000)]))
check_that(3, 'watershed 3', got[2], (M, [(M, M, M, M)]))

# 4: the maps are the years, so the lists of the text are the years and not the pixels
years = [[8, 6, 6, 6], [6, 10, 6, M], [M, 6, 6, 6]]
figures(4, one_row(years, crops(2019, [])), ever=(2_000_000, 1_000_000, None))
for i, want in enumerate(('yes', 'yes', 'no', 'open')):
    check_that(4, f'pixel {i + 1}', select(crops(2019, [])['figures'][0][0][0][1],
                                          [y[i] for y in years]), want)

# 5 to 7
got = one_row([[8, 9, 10, 6], [11, 11, 11, 6], [6] * 4], crops(2019, [2017, 2018, 2019]))
figures(5, got, ever=(3_000_000, None, None), intensity_of_2017=(4_000_000, None, 1_333_333),
        intensity_of_2018=(None, None, 3_000_000), intensity_of_2019=(None, None, 0))
check_that(5, 'under', got['intensity of 2017'][2], 3_000_000)
figures(6, one_row([[6, 6], [7, 1]], crops(2018, [2017, 2018])), ever=(0, None, None),
        intensity_of_2017=(None, None, M), intensity_of_2018=(None, None, M))
figures(7, one_row([[11, 11], [11, M]], crops(2018, [2017, 2018])), ever=(2_000_000, 0, None),
        intensity_of_2017=(None, None, 3_000_000),
        intensity_of_2018=(3_000_000, 1_000_000, 1_500_000))

# 8
start, area, gain = [0, 0, 0, 0, 1, M], [1, 1, 1, 0, 1, 1], [1, 0, M, 1, 0, 0]
figures(8, one_row([start, area, gain], gain_of_forest()), eligible=(2_000_000, 2_000_000, None),
        gained=(1_000_000, 2_000_000, 500_000))
for i, want in ((2, 'open'), (3, 'no'), (5, 'open')):
    check_that(8, f'pixel {i + 1}', select(gain_of_forest()['figures'][0][0][0][1],
                                          (start[i], area[i], gain[i])), want)

# 9 and 10
figures(9, one_row([[6, 7, 6, 3, 6], [-1, -1, 0, -1, -1], [1, 1, 1, 1, M], [1, M, M, 1, 1]],
                   edge_of_forest()),
        fringe=(3_000_000, None, 600_000), loss=(3_000_000, None, None),
        degradation=(3_000_000, None, None), loss_in_the_fringe=(1_000_000, None, 333_333),
        degradation_in_the_fringe=(2_000_000, None, 666_667))
figures(10, one_row([[6], [-1], [1], [M]], edge_of_forest()), fringe=(0, None, 0),
        loss=(1_000_000, None, None), loss_in_the_fringe=(0, None, M))

# 11
third = (1_000_000, None, 333_333)
figures(11, one_row([[1, 1, 1, 1, 2, 0], [0, 0, 0, 1, 0, 0], [6, 6, 6, 6, 12, 12],
                     [8, 6, 13, 6, 7, 12]], trees_among_shrubs()),
        shrubland=(2_000_000, None, None), isolated_shrub=(1_000_000, None, None),
        trees_and_shrubs=(5_000_000, None, None), trees_among_shrubs=(4_000_000, None, None),
        loss=(3_000_000, None, 750_000), became_crops=third, became_trees=third,
        became_other=third)

# 12 to 14
got = one_row([[-2, -1, 0, 3, 4, 5, M]], tree_classes('change'))
for name, want in (('-2', 1), ('-1', 1), ('0', 1), ('1', 0), ('2', 0), ('3 or 4', 2),
                   ('missing data', 1)):
    figures(12, got, **{name: (want * PIXEL, 0, None)})
figures(13, one_row([[8, 11, 6, 12, 13, 5, M]], soil_health()),
        crops=(2_000_000, 1_000_000, None), trees_and_shrubs=(3_000_000, 1_000_000, None))
figures(14, one_row([[1, 1, 3, M, M, M]], streams()), order_1=(None, None, 333_333),
        order_2=(None, None, 0), order_3=(None, None, 166_667))

# 15
figures(15, one_row([[8, 6, 6]], eight), classes=(None, None, 333_333))
figures(15, one_row([[8, 8, 6]], eight), classes=(None, None, 666_667))
[(_, [figure])] = class_areas(1, 2, 1, [1, 1_999_999], [[1], [1]], [[[8], [6]]], eight['fill'],
                              eight['figures'])
check_that(15, '1 cm2 of 2,000,000', figure[3], 1)

# 16 to 18
figures(16, one_row([[8, M]], table([M], ('all', ('all', [])), ('any', ('any', [])))),
        all=(2_000_000, 0, None), any=(0, 0, None))
got = one_row([[8, 8, 6], [1, M, 1]], table([M, 0], ('crops', every({0: [(8, 11)]}),
                                                     every({1: [1]}))))
figures(17, got, crops=(2_000_000, None, 500_000))
check_that(17, 'under', got['crops'][2], 2_000_000)
figures(18, one_row([[8, 6]], table([M], ('two', [(1, every({0: [(8, 11)]})),
                                                  (2, every({0: [8]}))], WHOLE))),
        two=(3_000_000, None, 1_500_000))

# 19
usual = dict(W=1, rows=1, columns=1, a=[PIXEL], ids=[[1]], maps=[[[8]]], fill=[M],
             figures=eight['figures'])


def with_test(*test):
    return {'figures': [([(1, ('all', [test]))], None)]}


for name, change in (
        ('an id of 2 with W = 1', {'ids': [[2]]}),
        ('class 40,000', {'maps': [[[40_000]]]}),
        ('a pixel of 0 cm2', {'a': [0]}),
        ('two ids for one pixel', {'ids': [[1, 1]]}),
        ('a map that is not there', with_test(1, [(8, 8)])),
        ('a range 9 to 8', with_test(0, [(9, 8)])),
        ('a test without a range', with_test(0, [])),
        ('weight 0', {'figures': [([(0, WHOLE)], None)]}),
        ('a table without figures', {'figures': []}),
        ('100,001 pixels of 10^11 cm2', {'columns': 100_001, 'a': [10**11],
                                         'ids': [[1] * 100_001], 'maps': [[[8] * 100_001]]})):
    try:
        got = class_areas(**{**usual, **change})
    except Refused:
        got = 'refused'
    check_that(19, name, got, 'refused')
check_that(19, 'the same input without a fault', class_areas(**usual),
           [(PIXEL, [(PIXEL, 0, PIXEL, MILLION)])])

bad = [e for e, ok in tally.items() if not ok]
print(f'{len(tally)} examples, {len(tally) - len(bad)} agree', f', differ: {bad}' if bad else '')
