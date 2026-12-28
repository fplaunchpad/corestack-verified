"""The worked examples of experiments/coverage/trees/rule.md, and numbers from its text.

Prints which agree. A name that starts with a number is an example of section 8; the other
names start with the section or the point of section 9 that they come from.
"""
import sys
from fractions import Fraction

from trees import *

good = bad = 0


def check_that(name, expected, f, *args):
    global good, bad
    try:
        got = f(*args)
    except Refused:
        got = 'refused'
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def drawn(text):
    """A map from a drawing: # trees, . none, ? missing, s shrub."""
    return [[{'#': 1, '.': 0, '?': M, 's': 12}[c] for c in line] for line in text.split()]


def patch(trees, part, side=30_000, area=None, join=8, least=10 ** 8, width=50_000, gaps='open', outside='none'):
    rows = len(trees)
    return patches(trees, [side] * rows, [side] * rows, [area or side * side // 100] * rows,
                   join, least, width, gaps, outside)[part]


def frame(rows, border=0):
    """The map with one more pixel on each side."""
    line = [border] * (len(rows[0]) + 2)
    return [line] + [[border] + row + [border] for row in rows] + [line]


def block(rows, columns):
    return [[1] * columns for _ in range(rows)]


# ---------------------------------------------------------------- part A
for three, by_tree, by_class in (
        ((6, 13, 8), 1, 1), ((6, 8, 13), 1, 0), ((8, 10, 6), 0, 0),
        ((6, M, 13), 1, M), ((6, M, 8), M, M), ((M, M, 6), M, M)):
    maps = [[[c]] for c in three]
    check_that(f'1 years {three}, tree', [[by_tree]], trees_of_years, *maps, 'tree')
    check_that(f'1 years {three}, class', [[by_class]], trees_of_years, *maps, 'class')
check_that('1 as 6 ? 13, with 0 for the gap', [[M]], trees_of_years, [[6]], [[0]], [[13]], 'class')
check_that('1 text: ? 0 6 has the class M twice', [[M]], trees_of_years, [[M]], [[0]], [[6]], 'class')

check_that('2 GLC', [[1, 1, 0, 0, M, M, M]], trees_of_glc, [[51, 185, 184, 120, 0, 250, 15]])
check_that('3 text: GLC forest', [[1] * 11], trees_of_glc, [[51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185]])
check_that('3 text: GLC other', [[0] * 24], trees_of_glc,
           [[10, 11, 12, 20, 120, 121, 122, 130, 140, 150, 152, 153, 181, 182, 183, 184, 186, 187,
             190, 200, 201, 202, 210, 220]])

differ = [[8, 6, 6], [13, 8, 13], [8, 13, 8]]
agree = [[6, 6, 8], [13, 13, 10], [8, 10, 10]]
for name, rows, by_class, by_tree in (('3 votes that differ', differ, 0, 1), ('4 votes that agree', agree, 1, 1)):
    check_that(name + ', class', by_class, lambda: trees_on_25m(rows, 'class')[0][0])
    check_that(name + ', tree', by_tree, lambda: trees_on_25m(rows, 'tree')[0][0])
check_that('3 text: size of the new grid', [(1, 1), (1, 1), (2, 1), (2, 2), (2, 2), (3, 2)], lambda: [
    (len(g), len(g[0])) for g in (trees_on_25m([[1] * d for _ in range(h)], 'tree')
                                  for h, d in ((1, 1), (2, 2), (3, 2), (4, 4), (5, 5), (6, 3)))])
# One row: new column 0 has the old ones 0, 1 and half of 2, column 1 half of 2, then 3 and 4.
check_that('3 text: halves', [[0, 1]], trees_on_25m, [[7, 7, 6, 6, 7]], 'tree')
check_that('3 text: halves the other way', [[0], [1]], trees_on_25m, [[7], [7], [6], [6], [7]], 'tree')
check_that('3 text: half is not more than half', [[0]], trees_on_25m, [[6, 7]], 'tree')
check_that('3 text: a tie takes the smallest class', [[1], [0]], lambda: [
    trees_on_25m([[6, 7]], 'class')[0], trees_on_25m([[6, 5]], 'class')[0]])
check_that('3 text: gaps have no weight', [[1, M]], trees_on_25m, [[6, M, 0, M, 0]], 'tree')
check_that('3 text: gaps have no weight, class', [[1, M]], trees_on_25m, [[6, M, 0, M, 0]], 'class')
check_that('3 text: classes', [[M, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, M]], trees_of_classes, [list(range(14)) + [M]])


def by_letters(a, b, c):
    """The pixel of 25 m of example 23 in one year, from the classes of a, b and c."""
    return [[a, a, c], [b, b, c], [c, c, a]]


three = [by_letters(6, 6, 8), by_letters(6, 8, 8), by_letters(8, 6, 8)]
for vote in ('tree', 'class'):
    check_that(f'23 years first, {vote}', 1, lambda: trees_of_years_on_25m(*three, vote)[0][0])
    check_that(f'23 the other order, {vote}', [1, 0, 0], lambda: [trees_on_25m(rows, vote)[0][0] for rows in three])
# The crop has 9 quarters, trees and plantation 8 each.
check_that('3 text: the class is carried through', [[0], [1]], lambda: [
    trees_of_years_on_25m(*[by_letters(8, 6, 13)] * 3, vote)[0][:1] for vote in ('class', 'tree')])
check_that('3 text: the vote of the years in the chain', [[[1]], [[0]]], lambda: [
    trees_of_years_on_25m([[6]], [[8]], [[13]], vote) for vote in ('tree', 'class')])
check_that('3 text: a tie after the years', [[1], [0]], lambda: [
    trees_of_years_on_25m([[6, 7]], [[6, 7]], [[8, 9]], vote)[0] for vote in ('class', 'tree')])
check_that('3 text: gaps after the years have no weight', [[1, M]], trees_of_years_on_25m,
           [[6, 7, 0, M, 0]], [[6, M, M, 0, 6]], [[8, 0, 7, 9, 0]], 'class')
check_that('3 text: gaps of single years, tree', [[1]], trees_of_years_on_25m, [[6, 7]], [[13, M]], [[M, 6]], 'tree')

# ---------------------------------------------------------------- part B
large = frame(block(4, 3))
less = frame([[1, 1, 0]] + block(3, 3))
check_that('5 limit, 1.08 ha', frame(block(4, 3), 2), patch, large, 'size')
check_that('5 limit, ring', large, patch, large, 'ring')
check_that('5 limit, 0.99 ha', [[0 if t else 2 for t in row] for row in less], patch, less, 'size')
check_that('5 limit, 0.99 ha, ring', [[0] * 5] * 6, patch, less, 'ring')
square = block(4, 4)
check_that('6 equal', square, patch, square, 'size', 25_000, 6_250_000)
check_that('6 one less', [[0] * 4] * 4, lambda: patches(
    square, [25_000] * 4, [25_000] * 4, [6_250_000] * 3 + [6_250_000 - 1], 8, 10 ** 8, 50_000, 'open', 'none')['size'])
corner = drawn('###... ###... ...### ...###')
check_that('7 corner, 8', drawn('###... ###... ...### ...###'), lambda: [
    [int(v == 1) for v in row] for row in patch(corner, 'size', join=8)])
check_that('7 corner, 4', [[0, 0, 0, 2, 2, 2]] * 2 + [[2, 2, 2, 0, 0, 0]] * 2, patch, corner, 'size', 30_000, None, 4)
other_corner = drawn('...### ...### ###... ###...')
check_that('7 the other corner, 8', [[2, 2, 2, 1, 1, 1]] * 2 + [[1, 1, 1, 2, 2, 2]] * 2, patch, other_corner, 'size')
seven = drawn('####### ####### ##...## ##...## ##...## ####### #######')
check_that('8 seven by seven', seven, patch, block(7, 7), 'ring')
check_that('8 forty pixels', 40, lambda: sum(map(sum, patch(block(7, 7), 'ring'))))
hole, gap = block(7, 7), block(7, 7)
hole[3][3], gap[3][3] = 0, M
check_that('9 a hole', hole, patch, hole, 'ring')
unsure = drawn('####### ####### ##???## ##???## ##???## ####### #######')
check_that('10 a gap', unsure, patch, gap, 'ring')
check_that('10 a gap, read as none', hole, patch, gap, 'ring', 30_000, None, 8, 10 ** 8, 50_000, 'none')
border = [[1] * 6 + [0]] * 7
check_that('11 border, open', drawn('????##. ????##. ??..##. ??..##. ??..##. ????##. ????##.'),
           patch, border, 'ring', 30_000, None, 8, 10 ** 8, 50_000, 'open', 'open')
check_that('11 border, none', drawn('######. ######. ##..##. ##..##. ##..##. ######. ######.'),
           patch, border, 'ring')
beside = drawn('.... .##. .##. ...?')
check_that('12 beside a gap, size', [[2] * 4, [2, M, M, 2], [2, M, M, 2], [2, 2, 2, M]], patch, beside, 'size')
check_that('12 beside a gap, ring', [[0] * 4, [0, M, M, 0], [0, M, M, 0], [0, 0, 0, M]], patch, beside, 'ring')
for name, rows in (('left', [row[::-1] for row in beside]), ('above', beside[::-1])):
    check_that(f'12 the gap at another corner, {name}', 5, lambda: sum(row.count(M) for row in patch(rows, 'size')))
check_that('9.6 with join 4', [[0] * 4, [0] * 4, [0] * 4, [0, 0, 0, M]], patch, beside, 'ring', 30_000, None, 4)
for side, rows in ((10_000, 5), (25_000, 2), (30_000, 2)):
    edge = [[0] + [1] * 14 for _ in range(15)]
    check_that(f'13 rows of {side} mm', [0] + [1] * rows, lambda: patch(edge, 'ring', side, outside='open')[7][:rows + 1])
    check_that(f'13 columns of {side} mm', [0] + [1] * rows, lambda: [
        row[7] for row in patch([list(c) for c in zip(*edge)], 'ring', side, outside='open')][:rows + 1])
answers = {0: (0, 2, 6, M), 1: (3, 1, 7, M), 2: (4, 5, 8, M), M: (M, M, M, M)}
for before, row in answers.items():
    check_that(f'14 change from {before}', [list(row)], change_of_patches, [[before] * 4], [[0, 1, 2, M]])
none = [[0] * 3] * 2
check_that('25 no trees, size', [[2] * 3] * 2, patch, none, 'size')
check_that('25 no trees, ring', none, patch, none, 'ring')
check_that('25 no trees, change', [[8] * 3] * 2, lambda: change_of_patches(patch(none, 'size'), patch(none, 'size')))

check_that('4 text: a large patch is certain beside gaps', [[1, M]], patch, [[1, M]], 'size', 30_000, 10 ** 8)
check_that('4 text: small patch at the border, open', [[M]], patch, [[1]], 'size',
           30_000, None, 8, 10 ** 8, 50_000, 'open', 'open')
check_that('4 text: small patch at the border, none', [[0]], patch, [[1]], 'size')
check_that('4 text: square of 1.2 km, pixels of the ring', 304, lambda: sum(map(sum, patch(block(40, 40), 'ring'))))
# The next pixel begins 15 m from the centre: not less than 15 m, but less than 15.001 m.
check_that('9.2 less than width', [[0, 0]], patch, [[1, 0]], 'ring', 30_000, 10 ** 8, 8, 10 ** 8, 15_000)
check_that('9.2 one mm more', [[1, 0]], patch, [[1, 0]], 'ring', 30_000, 10 ** 8, 8, 10 ** 8, 15_001)
# A corner of pixels of 30 by 40 m is 25 m from the centre.
for width, expected in ((25_000, 0), (25_001, 1)):
    check_that(f'9.3 corner at 25 m, width {width}', expected, lambda: patches(
        [[1, 1, 1], [1, 1, 1], [1, 1, 0]], [30_000] * 3, [40_000] * 3, [10 ** 8] * 3,
        8, 1, width, 'open', 'none')['ring'][1][1])
# The row of the pixel asked for gives the sides: the middle one begins 45 m away from what is around it.
low_and_high = patches([[1], [1], [0]], [10 ** 6] * 3, [10_000, 90_000, 10_000], [10 ** 8] * 3, 8, 1, 15_001, 'open', 'open')
check_that('2 text: sides of the row asked for', [[1], [0], [0]], lambda: low_and_high['ring'])

# ---------------------------------------------------------------- part C, and the grid
for latitude, k in (('0', (111_319_491, 110_574_276)), ('13.5', (108_263_475, 110_634_813))):
    check_that(f'2 text: mm in a degree at {latitude}', k, mm_in_a_degree, latitude)
STEP = '3000/11131949'                                      # 30 / 111,319.49 degrees
for latitude, n in (
        ('0', 37), ('13.5', 37), ('27.0', 37), ('27.1', 41), ('28.6', 41), ('33.6', 41), ('33.7', 43), ('35', 43)):
    check_that(f'15 circle at {latitude} degrees', n, lambda: len(steps_of_circle(*sides(latitude, STEP, STEP), 100_000)))
check_that('15 circle, 30 m on the ground', 37, lambda: len(steps_of_circle(30_000, 30_000, 100_000)))
for latitude, metres in (('13.5', ('29.18', '29.82')), ('35', ('24.60', '29.90')), ('-35', ('24.60', '29.90'))):
    check_that(f'2 text: pixel at {latitude}', metres, lambda: tuple(
        f'{float(round(Fraction(s, 1000), 2)):.2f}' for s in sides(latitude, STEP, STEP)))
for latitude, n in (('13.5', 17), ('24', 18)):
    w, h = sides(latitude, '2500/11131949', '2500/11131949')
    check_that(f'4 text: pixels in 1 ha at {latitude}', n, lambda: -(-10 ** 10 // (w * h)))
check_that('2 text: centres of rows', [sides('60', '0.008', '0.008')[0], sides('59.992', '0.008', '0.008')[0]],
           lambda: sides_of_rows('60.004', '0.008', '0.008', 2)['w'])

check_that('2 text: a half goes up', (30_001, 30_001), sides, '0', '60001/222638982', '60001/221148552')
check_that('2 text: below a half', (30_000, 30_000), sides, '0', '30000499/111319491000', '30000499/110574276000')
STEPS = [s for s in steps_of_circle(30_000, 30_000, 100_000) if s != (0, 0)]


def surrounded(shrubs, gaps=0, tree=6):
    """A tree in the middle of 7 by 7 pixels, with so many shrubs and gaps in its circle."""
    rows = [[7] * 7 for _ in range(7)]
    rows[3][3] = tree
    for k, (dy, dx) in enumerate(STEPS[:shrubs + gaps]):
        rows[3 + dy][3 + dx] = 12 if k < shrubs else M
    return rows


def in_context(rows, circle=100_000, gaps='open', outside='none'):
    return context(rows, [30_000] * len(rows), [30_000] * len(rows), circle, gaps, outside)


for shrubs, gaps, expected in ((18, 0, 0), (19, 0, 1), (18, 1, M), (17, 1, 0), (19, 17, 1)):
    check_that(f'16 {shrubs} shrubs and {gaps} missing', expected, lambda: in_context(surrounded(shrubs, gaps))[3][3])
rows = surrounded(19)
check_that('16 the 19 shrubs have 2', [[{12: 2, 6: 1, 7: 0}[c] for c in row] for row in rows], in_context, rows)
check_that('16 the shrubs of 18 have 0', [[0] * 7] * 7, in_context, surrounded(18))
check_that('16 18 and one missing, read as none', [[0] * 7] * 7, in_context, surrounded(18, 1), 100_000, 'none')
rows = surrounded(18, 1)
check_that('16 the shrubs of 18 and one missing have ?', [[M if c in (12, 6, M) else 0 for c in row] for row in rows],
           in_context, rows)
check_that('17 plantation', 1, lambda: in_context(surrounded(36, tree=13))[3][3])
check_that('9.2 at most circle', [[0, 0, 0]], in_context, [[12, 6, 12]], 29_999)
# At exactly 30 m the circle is a cross of 5: with shrubs on all 4 sides the tree is among them.
cross = [[7, 12, 7], [12, 6, 12], [7, 12, 7]]
check_that('9.2 at exactly circle', [[0, 2, 0], [2, 1, 2], [0, 2, 0]], in_context, cross, 30_000)
check_that('9.4 beyond the grid counts in n', [[0, 0, 0]], in_context, [[12, 6, 12]], 30_000)
check_that('9.4 beyond the grid, open', [[M, M, M]], in_context, [[12, 6, 12]], 30_000, 'open', 'open')
# The lower shrub is 40 m from the next row, by the height of its own row, and does not reach the tree.
check_that('2 text: sides of the row asked for, circle', [[0, 0, 0], [2, 1, 2], [0, 0, 0]], context,
           [[7, 7, 7], [12, 6, 12], [7, 12, 7]], [30_000] * 3, [30_000, 30_000, 40_000], 30_000, 'open', 'none')
whose = [[12] * 9 for _ in range(9)]
whose[4][4] = 6
got = context(whose, [35_000] * 4 + [30_000] + [35_000] * 4, [30_000] * 9, 100_000, 'open', 'none')
check_that('24 whose row: tree, its row, one row up, one row down', [1, 2, 0, 0],
           lambda: [got[4][4], got[4][7], got[3][7], got[5][1]])
for outside, expected in (('open', M), ('none', 0)):
    check_that(f'24 one shrub alone, {outside}', [[expected]], in_context, [[12]], 100_000, 'open', outside)
# The shrub at the end sees a shrub with 2 and no tree.
check_that('9.7 near a shrub with 2', [[0, 0, 2, 0, 0, 0], [0, 2, 1, 2, 0, 0], [0, 0, 2, 0, 0, 0]], in_context,
           [[7, 7, 12, 7, 7, 7], [7, 12, 6, 12, 12, 7], [7, 7, 12, 7, 7, 7]], 30_000)
for three, smallest, middle in (((1, 1, 0), 1, 1), ((1, 2, 0), 0, 2), ((1, M, 1), 1, 1), ((1, M, 0), M, M)):
    maps = [[[c]] for c in three]
    check_that(f'18 contexts {three}, smallest', [[smallest]], context_of_years, *maps, 'smallest')
    check_that(f'18 contexts {three}, middle', [[middle]], context_of_years, *maps, 'middle')
check_that('5 text: two contexts missing', [[M]], context_of_years, [[M]], [[M]], [[1]], 'smallest')
check_that('5 text: the last one missing', [[M]], context_of_years, [[1]], [[0]], [[M]], 'middle')

# ---------------------------------------------------------------- part D
for blank, last in (('drop', N), ('name', 2)):
    check_that(f'19 density, {blank}', [[0, 1, 2, N, last, M, M]], canopy,
               [[0, 1, 2, 1, M, 1, M]], [[1, 1, 1, 0, 1, M, M]], 'density', blank, 'open')
    check_that(f'9.1 density, gaps none, {blank}', [[1, last, N, N]], canopy,
               [[1, M, 1, M]], [[1, 1, M, M]], 'density', blank, 'none')
check_that('6 text: height', [[0, 1, 2, 3, 3]], canopy, [[0, 1, 2, 3, M]], [[1] * 5], 'height', 'name', 'open')


def overall(loss, gain, health, blank='drop', clash='order', gaps='open'):
    return overall_change([[loss]], [[gain]], [[health]], blank, clash, gaps)[0][0]


for loss, gain, health, expected in (
        (1, 1, 0, 0), (1, 1, -1, -1), (1, 1, 5, 5), (1, 1, -2, 0), (3, 0, -1, -2), (0, 4, 1, 2), (0, 0, 1, N), (M, M, 1, M)):
    for clash in ('order', 'open'):
        check_that(f'20 overall {loss} {gain} {health}, {clash}', expected, overall, loss, gain, health, 'drop', clash)
check_that('20 overall 1 1 ?, drop', 0, overall, 1, 1, M)
check_that('20 overall 1 1 ?, name', 5, overall, 1, 1, M, 'name')
for loss, gain, health, expected in ((3, 1, 0, -2), (3, 1, -1, -1), (2, 2, 0, 2), (1, 0, -1, N)):
    check_that(f'21 contradiction {loss} {gain} {health}, order', expected, overall, loss, gain, health)
    check_that(f'21 contradiction {loss} {gain} {health}, open', M, overall, loss, gain, health, 'drop', 'open')
for blank in ('drop', 'name'):
    check_that(f'21 contradiction 3 1 ?, {blank}', [-2, M], lambda: [
        overall(3, 1, M, blank, clash) for clash in ('order', 'open')])
for loss, gain, health, expected in ((M, 1, 0, 0), (M, 1, -1, -1), (M, 0, -1, N), (3, M, 0, -2), (M, M, 1, N)):
    check_that(f'22 gaps {loss} {gain} {health}', [expected, M], lambda: [
        overall(loss, gain, health, 'drop', 'order', gaps) for gaps in ('none', 'open')])
check_that('22 gaps none, clash open', [M, N], lambda: [
    overall(M, 1, 0, 'drop', 'open', 'none'), overall(M, 0, -1, 'drop', 'open', 'none')])
check_that('9.1 gaps none leaves health', [0, 5], lambda: [
    overall(1, 1, M, blank, 'order', 'none') for blank in ('drop', 'name')])
check_that('6 text: health 1, 3, 4 and 2', [1, 3, 4, 0], lambda: [overall(1, 1, v) for v in (1, 3, 4, 2)])
check_that('6 text: one of the two missing', [M, M], lambda: [overall(3, M, 0), overall(M, 1, 0)])

# ---------------------------------------------------------------- refusals
ONE = ([[1]], [30_000], [30_000], [9_000_000], 8, 10 ** 8, 50_000, 'open', 'open')


def with_one(place, value):
    return ONE[:place] + (value,) + ONE[place + 1:]


for name, place, value in (
        ('no row', 0, []), ('no column', 0, [[]]), ('trees 2', 0, [[2]]), ('a fraction', 0, [[0.5]]), ('N', 0, [[N]]),
        ('width of a pixel 999', 1, [999]), ('width of a pixel 1,000,001', 1, [1_000_001]), ('height 999', 2, [999]),
        ('two widths for a row', 1, [30_000] * 2), ('area 0', 3, [0]), ('area above', 3, [10 ** 11 + 1]),
        ('join 6', 4, 6), ('least 0', 5, 0), ('least above', 5, 10 ** 16 + 1), ('width 0', 6, 0),
        ('width above', 6, 1_000_001), ('gaps', 7, 'some'), ('outside', 8, '')):
    check_that('7 refused: ' + name, 'refused', patches, *with_one(place, value))
for name, place, value in (('width of a pixel 1,000', 1, [1_000]), ('area 1', 3, [1]), ('area 10^11', 3, [10 ** 11]),
                           ('least 1', 5, 1), ('least 10^16', 5, 10 ** 16), ('width 1', 6, 1)):
    check_that('7 accepted: ' + name, True, lambda: 'size' in patches(*with_one(place, value)))
check_that('7 refused: too many pixels', 'refused', trees_of_glc, [[0] * 10_000] * 100_001)
check_that('7 refused: sizes differ', 'refused', change_of_patches, [[1, 1]], [[1]])
check_that('7 refused: class 14', 'refused', trees_of_classes, [[14]])
check_that('7 refused: density 3', 'refused', canopy, [[3]], [[1]], 'density', 'drop', 'open')
check_that('7 refused: height 4', 'refused', canopy, [[4]], [[1]], 'height', 'drop', 'open')
check_that('7 refused: loss 6', 'refused', overall, 6, 0, 0)
check_that('7 refused: health -3', 'refused', overall, 0, 0, -3)
check_that('7 refused: circle 0', 'refused', in_context, [[6]], 0)
for latitude, expected in (('60', True), ('-60', True), ('60.000001', 'refused'), ('-60.000001', 'refused')):
    check_that(f'2 text: latitude {latitude}', expected, lambda: len(sides(latitude, STEP, STEP)) == 2)
check_that('7 refused: pixel of 0.9 m', 'refused', sides, '10', '1/125000', '1/3600')
check_that('7 refused: vote', 'refused', trees_on_25m, [[6]], 'both')
check_that('7 refused: tie', 'refused', context_of_years, [[1]], [[1]], [[1]], 'last')

if __name__ == '__main__':
    print(f'{good} agree, {bad} differ')
    sys.exit(bad > 0)
