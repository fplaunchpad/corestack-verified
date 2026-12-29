"""The worked examples 1 to 11 of rule_8.md, and signs of sums of roots worked out by hand.
Prints which agree."""
import sys

from raster_gaps import answer, sign_of_sum

M = None
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def of(*rows, **more):
    return answer({'question': 'gaps', 'cells': [list(row) for row in rows], 'low': 0, 'reach': 'size', 'tie': 'mean', 'a': 1, 'b': 1, **more})


def row_of(*cells, **more):
    """The values of a raster of one row."""
    return of(cells, **more)['values'][0]


def cell(i, j, *rows, **more):
    return of(*rows, **more)['values'][j][i]


check_that('1', [row_of(0, M, 9), row_of(0, M, 9, a=10), row_of(0, M, 8)], [[0, 5, 9], [0, 45, 90], [0, 4, 8]])
check_that('2', [row_of(0, M, M, 9), row_of(-9, M, M, 9, low=-20)], [[0, 3, 6, 9], [-9, -3, 3, 9]])
check_that('3', [of((5, -1, 7)), of((5, -1, 7), low=-1), of((5, 0, 7))], [{'values': [values], 'marks': [[0, mark, 0]]} for values, mark in (([5, 6, 7], 1), ([5, -1, 7], 0), ([5, 0, 7], 0))])
corner = [[7, M, M, M, M], *[[M] * 5] * 4]
got = of(*corner)
check_that('4', got, {'values': [*[[7] * 5] * 4, [7] * 4 + [M]], 'marks': [[0, 1, 1, 1, 1], *[[1] * 5] * 3, [1] * 4 + [2]]})
check_that('4 reach 6', of(*corner, reach=6)['values'], [[7] * 5] * 5)
check_that('5', [row_of(5, *[M] * 6, 9, reach=3), row_of(5, *[M] * 7, 9, reach=3)], [[5, 5, 5, 5, 9, 9, 9, 9], [5, 5, 5, 5, M, 9, 9, 9, 9]])
check_that('5 mark', of((5, *[M] * 7, 9), reach=3)['marks'], [[0, 1, 1, 1, 2, 1, 1, 1, 0]])
check_that('6', [cell(0, 1, (0, M), (M, M), (M, 90), a=1_000), cell(1, 1, (M, 0), (M, M), (90, M), a=1_000)], [37_279] * 2)
TIES = 'mean', 'column', 'row'
check_that('7', [cell(1, 1, (M, 10), (40, M), tie=tie) for tie in TIES], [25, 10, 40])
check_that('7 n = 5', [cell(2, 2, (M, 10, M), (40, M, M), (M, M, M), tie=tie) for tie in TIES], [25, 10, 40])
check_that('8', [cell(1, 1, *rows, a=1_000) for rows in (((40, 10, M), (M, M, M), (M, M, 70)), ((M, 10, 40), (M, M, M), (70, M, M)))], [34_853, 36_360])
check_that('9', [of((M, M)), of((4,))], [{'values': [[M, M]], 'marks': [[2, 2]]}, {'values': [[4]], 'marks': [[0]]}])
check_that('10', [row_of(-3, M, 0, low=-3), row_of(3, M, 0, b=3)], [[-3, -1, 0], [1, 1, 0]])
BIG = 10**15 + 1
check_that('11', [of().get('refused'), of(()).get('refused'), of((BIG,), reach=0).get('refused'), of((BIG,), reach=10_001).get('refused'), of((BIG,), low=BIG).get('refused'),
                  of((BIG,)).get('refused'), of((5,), b=0).get('refused')], ['Size', 'Size', 'Reach', 'Reach', 'Low', 'Value', 'Scale'])
check_that('the example of the README', of((0, M, 9), (4, -1, M), a=10), {'values': [[0, 44, 90], [40, 61, 90]], 'marks': [[0, 1, 0], [0, 1, 1]]})
# √2 + √3 = 3.146264, √10 = 3.162278, √5 + √6 = 4.685558, √2 + √11 = 4.730838; √2 + √8 = √18
check_that('signs', [sign_of_sum(terms) for terms in (
    [(1, 2), (1, 3), (-1, 10)], [(1, 5), (1, 6), (-1, 2), (-1, 11)], [(-1, 2), (1, 5), (-1, 11), (1, 6)], [(1, 2), (1, 8), (-1, 18)], [(1, 2), (-1, 18), (1, 8)], [(3, 1), (-3, 1), (-2, 7), (2, 7)],
    [(3, 1), (-2, 7), (-3, 1), (2, 7)], [(665_857, 1), (-470_832, 2)], [(-665_857, 1), (470_832, 2)], [(0, 5)], [(-1, 1)])], [-1, -1, -1, 0, 0, 0, 0, 1, -1, 0, -1])

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
