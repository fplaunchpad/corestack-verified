"""The worked examples of rule_11.md, and a few more. Prints which agree."""
import sys
from fractions import Fraction

from image_places import DAY, answer, cells_of_weather, degrees_of, do_touch, may_be_undecided, quantities_of

M = None
E9 = 10**9
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def point(x, y, under=1):
    return {'way': 'point', 'x': x, 'y': y, 'under': under}


# ---------------------------------------------- 36
INDIA = point(7_805, 1_340, 100)


def pet(position, block, numbers, **more):
    """One image of 8 days on day 0. The figure, the reason, n and days."""
    images = [] if numbers is None else [[0, 8, numbers]]
    found = answer({'question': 'pet of a month', 'windows': {'way': 'one', 'from': 0, 'to': 31}, 'position': position, 'block': block, 'images': images, 'lo': 0, 'hi': 32_700, 'short': 'leave', 'by': 'start', 'what': 'mean', 'least': 1, 'a': 1, 'b': 1, **more})
    return found.get('refused') or found['windows'][0]


def place(position, block):
    found = answer({'question': 'pet of a month', 'windows': {'way': 'one', 'from': 0, 'to': 31}, 'position': position, 'block': block, 'images': [], 'lo': 0, 'hi': 1, 'short': 'leave', 'by': 'start', 'what': 'mean', 'least': 1, 'a': 1, 'b': 1})
    return found.get('refused') or (found['k'], found['r'])


GRID = {'way': 'grid', 'west': 78, 'north': 14, 'size': 1, 'under': 4, 'column': 0, 'row': 1}
check_that('1', [place(GRID, [0, 0, 1, 1]), place(point(157, 25, 8), [0, 0, 1, 1]), place(GRID, [47_902, 20_849, 2, 2]), place(point(157, 25, 8), [47_902, 20_849, 2, 2])], ['Cells', 'Cells', (47_902, 20_849), (47_902, 20_849)])
ORIGIN = [43_199, 21_599, 2, 2]
check_that('2', pet(point(0, 0), ORIGIN, [80, 160, 80, 160]), [15, 0, 1, 8])
check_that('3', [pet(point(1, 28_800, 480), [43_199, 7_199, 2, 2], [80, 160, 80, 160]), pet(point(1, 0, 480), [43_200, 21_599, 1, 2], [160, 160]), pet(point(1, 0, 480), [43_200, 21_599, 1, 1], [160])], [[18, 0, 1, 8], [20, 0, 1, 8], 'Cells'])
HERE = [61_421, 18_383, 2, 2]
check_that('4', [place(INDIA, HERE), pet(INDIA, HERE, [0, 32_000] * 2, a=100), pet(INDIA, HERE, [0, 32_000] * 2, a=10**8)], [(61_421, 18_383), [215_100, 0, 1, 8], [215_100_247_367, 0, 1, 8]])
check_that('5', [pet(INDIA, HERE, [80, M, 80, 32_701]), pet(INDIA, HERE, [80, M, 80, 32_701], short='none'), pet(INDIA, HERE, [M] * 4), pet(INDIA, HERE, None)], [[10, 0, 1, 8], [M, 2, 0, 0], [M, 2, 0, 0], [M, 1, 0, 0]])
check_that('6', [pet(point(0, 0), ORIGIN, [M, 160, 80, M]), pet(point(0, 0), ORIGIN, [M, 160, 80, 80])], [[15, 0, 1, 8], [13, 0, 1, 8]])
check_that('two faults', [pet(point(0, 61), [0, 0, 0, 1], []), pet(INDIA, [86_399, 0, 2, 1], [10**7, 0]), pet(INDIA, [0, 0, 1, 1], [10**7])], ['Position', 'Block', 'Value'])

# At 45 degrees and 1/120 of a degree the column is 43,199.5 + √2, so `right` is u = √2 - 1/2, and `down` is 1/2.
# With u the image 7, 0, M, 0 (row by row from the north-west) is 8√2 - 11 and the image 8, 0, 8, 0 is 12 - 8√2. The sum is 1.
TIE = {'question': 'pet of a month', 'windows': {'way': 'one', 'from': 0, 'to': 31}, 'position': point(1, 5_400, 120), 'block': [43_200, 10_799, 2, 2], 'images': [[0, 8, [7, 0, M, 0]], [8, 8, [8, 0, 8, 0]]], 'lo': 0, 'hi': 100, 'short': 'leave', 'by': 'start', 'what': 'total', 'least': 1, 'a': 1, 'b': 2}
check_that('a tie of two images with roots, and one unit beside it', [answer(TIE), may_be_undecided(TIE), answer({**TIE, 'a': E9 // 2 - 1, 'b': E9}), may_be_undecided({**TIE, 'a': E9 // 2 - 1, 'b': E9})], [{'k': 43_200, 'r': 10_799, 'windows': [[M, 5, 2, 16]]}, [True], {'k': 43_200, 'r': 10_799, 'windows': [[0, 0, 2, 16]]}, [False]])
check_that('a flat sum of two images', [pet(at, block, None, windows={'way': 'one', 'from': 0, 'to': 31}, images=[[0, 8, [100, 180] * 2], [8, 8, [180, 100] * 2]]) for at, block in ((INDIA, HERE), (point(0, 0), ORIGIN))], [[18, 0, 2, 16]] * 2)

# ---------------------------------------------- the weather
HOUR = DAY // 24


def full_block(cells, position):
    """The block of the four cells, and for each of the four, lower left first, its places in the block."""
    longitude, latitude = degrees_of(position)
    each, wide = (1, 4) if cells == 'degree' else (4, 1)
    k, r = int(each * (longitude + 180) - 0.5), int(each * (90 - latitude) - 0.5)
    block = [wide * k, wide * r, 2 * wide, 2 * wide]
    return block, [[(j + dj) * 2 * wide + i + di for dj in range(wide) for di in range(wide)] for i, j in ((0, wide), (wide, wide), (0, 0), (wide, 0))]


def block_with(cells, position, of_cells):
    """The numbers of the block, from one number or a list row by row for each of the four cells."""
    block, places = full_block(cells, position)
    numbers = [M] * (block[2] * block[3])
    for those, v in zip(places, of_cells):
        for at, one in zip(those, v if type(v) is list else [v] * len(those)):
            numbers[at] = one if one is M else one * E9
    return block, numbers


def quantity(position, *images, cells='degree', parts='code', short='leave'):
    """Quantity 1 times 10^9, from images at one time each with the numbers of the four cells."""
    blocks = [block_with(cells, position, image) for image in images]
    weights, places = cells_of_weather(degrees_of(position), blocks[0][0], cells)
    v = quantities_of(0, [[-i, [numbers] * 17] for i, (_, numbers) in enumerate(blocks)][::-1], weights, places, parts, short)[0]
    return v if v is M else v / E9


check_that('8', quantity(INDIA, [1, 2, 3, 4]), Fraction(335, 100))
check_that('9', quantity(INDIA, [0, 1, 2, 3], cells='quarter'), Fraction(9, 10))
CENTRE = point(155, 25, 2)
COAST = [10, 10, 50, M, 10, 10] + [M] * 10
check_that('10', [quantity(CENTRE, [M, M, COAST, M]), quantity(CENTRE, [M, M, COAST, M], parts='alike'), quantity(CENTRE, [M, M, COAST, M], [20] * 4, parts='alike')], [Fraction(5750, 319), 18, 19])
check_that('11', [quantity(INDIA, [100, M, M, M]), quantity(INDIA, [100, M, M, M], short='none')], [100, M])

# ---------------------------------------------- the zone
UNIT = 10**15


def square(west, south, east, north):
    return [(x * UNIT, y * UNIT) for x, y in ((west, south), (east, south), (east, north), (west, north))]


AREA = [[square(0, 0, 10, 10)]]


def touched(*zones):
    return [number for number, outline in zones if do_touch(AREA, outline)]


EIGHT = (8, [[square(2, 2, 40, 40)]])
check_that('12', [touched((3, [[square(10, 10, 12, 12)]]), EIGHT), touched((3, [[square(11, 10, 12, 12)]]), EIGHT), touched((3, [[square(-20, -20, 30, 30), square(-5, -5, 15, 15)]])), touched((3, [[square(-20, -20, 30, 30), square(-5, -5, 10, 15)]]))], [[3, 8], [8], [], [3]])
check_that('12 inside, around, a line', [touched((3, [[each]])) for each in (square(4, 4, 5, 5), square(-9, -9, 19, 19), [(-5 * UNIT, 5 * UNIT), (15 * UNIT, 5 * UNIT)])], [[3]] * 3)

# ---------------------------------------------- a pixel on one day
BLOCK, NUMBERS = block_with('degree', INDIA, [1, 2, 3, 4])
NOON = 20_000 * DAY + 12 * HOUR


def asks(limit):
    return [[[9, limit, 1, 2], [1_000_000], [2_000_000]]]


DAILY = {'question': 'evapotranspiration of a day', 'time': NOON, 'pixel': [1] * 8, 'position': INDIA, 'block': BLOCK, 'cells': 'degree', 'parts': 'code', 'weather': [[NOON - 6 * HOUR, [NUMBERS] * 17]], 'area': AREA,
         'zones': [EIGHT], 'forests': [[8, asks(3_350_000_000)]], 'short': 'leave', 'a': 1, 'b': 10**4}


def daily(**more):
    found = answer({**DAILY, **more})
    return found.get('refused') or [found['figure'], found['reason'], found['zone']]


def at(late, last=NUMBERS):
    return [[NOON + late * HOUR, [NUMBERS] * 16 + [last]]]


check_that('13', [daily(), daily(forests=[[8, asks(3_349_999_999)]]), daily(position=point(78_050_000_001, 13_400_000_000, E9))], [[100, 0, 8], [200, 0, 8], [200, 0, 8]])
check_that('14', [daily(zones=[(3, [[square(10, 10, 12, 12)]]), EIGHT]), daily(zones=[]), daily(pixel=[1] * 7 + [M]), daily(weather=at(12)), daily(weather=at(0, [M] * 64)), daily(weather=at(-12))], [[M, 2, 3], [M, 1, M], [M, 3, 8], [M, 4, 8], [M, 5, 8], [100, 0, 8]])
DAMAGED = [[8, [[[2, 0, 1, 1], [1]]]]]
check_that('two faults, 34', [daily(position=point(181, 13), forests=DAMAGED), daily(forests=DAMAGED, b=0), daily(position=point(78, 61), block=[0, 0, 0, 1]), daily(zones=[EIGHT, EIGHT], forests=DAMAGED)], ['Position', 'Tree', 'Position', 'Zone'])
MONTHLY = {'question': 'evapotranspiration of a month', 'windows': {'way': 'one', 'from': 20_000, 'to': 20_031}, 'scenes': [[NOON, [1] * 8, INDIA], [NOON, [1] * 8, point(78_050_000_001, 13_400_000_000, E9)], [NOON, [1] * 7 + [M], INDIA]], 'trees': asks(3_350_000_000), 'a': 1, 'b': 10**4,
           **{name: DAILY[name] for name in ('block', 'cells', 'parts', 'weather', 'short')}}
check_that('35: two scenes with places of their own', [answer(MONTHLY), answer({**MONTHLY, 'scenes': [[NOON, [1] * 8, point(80, 13)]]})], [{'windows': [[150, 0, 3, 2]]}, {'refused': 'Cells'}])

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
