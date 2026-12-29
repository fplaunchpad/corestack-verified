"""Examples for section 3b of rule_3.md, worked out by hand from the words. Prints which agree."""
import sys

from together import answer

good = bad = 0
M, ALL, TOP = None, 1_000_000, 10**13


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, by hand {expected}'))


# ---------------------------------------------------------------- a series with class maps
# Three pixels. On map 3 no pixel has a class.
MAPS = [[1, 1, 2], [1, 2, M], [M, M, M]]
A, B = [10, 20, M], [M, -4, 6]


def maps(images=(), names=(), **more):
    return answer({'question': 'maps', 'weights': [2, 3, 5], 'maps': MAPS, 'groups': [[1], [2], 'all'], 'images': list(images),
                   'names': list(names), 'lo': -TOP, 'hi': TOP, 'least': 0, 'a': 1, 'b': 1, 'unit_a': 1, 'unit_b': 2, **more})


check_that('0 the example of the section', maps(weights=[60_000, 40_000], maps=[[1, 1], [1, 2]], groups=[[1]], unit_b=100_000), {
    'n': 2, 'W': 100_000, 'maps': [{'open': 0, 'groups': [[2, 100_000, ALL, 1]]}, {'open': 0, 'groups': [[1, 60_000, 600_000, 1]]}], 'figures': []})

# S / 2 is 2.5, 2.5 and 5 on map 1, and 1, 1.5 and 5 on map 2.
ABOUT = [{'open': 0, 'groups': [[2, 5, 500_000, 3], [1, 5, 500_000, 3], [3, 10, ALL, 5]]},
         {'open': 5, 'groups': [[1, 2, 200_000, 1], [1, 3, 300_000, 2], [3, 10, ALL, 5]]},
         {'open': 10, 'groups': [[0, 0, 0, 0], [0, 0, 0, 0], [3, 10, ALL, 5]]}]
check_that('1 no image: three maps, and no image names one', maps(), {'n': 3, 'W': 10, 'maps': ABOUT, 'figures': []})

# A on map 1: (20 + 60) / 5 = 16 for class 1 and for all. The pixel of class 2 has no value.
A1 = [[16, 0, 2, 5, ALL], [M, 3, 0, 0, 0], [16, 0, 2, 5, 500_000]]
A2 = [[10, 0, 1, 2, ALL], [20, 0, 1, 3, ALL], [16, 0, 2, 5, 500_000]]
A3 = [[M, 2, 0, 0, M], [M, 2, 0, 0, M], [16, 0, 2, 5, 500_000]]
# B: all is (-12 + 30) / 8 = 2.25.
B1 = [[-4, 0, 1, 3, 600_000], [6, 0, 1, 5, ALL], [2, 0, 2, 8, 800_000]]
B2 = [[M, 3, 0, 0, 0], [-4, 0, 1, 3, ALL], [2, 0, 2, 8, 800_000]]
check_that('2 one image, three maps', maps([A, A, A], [1, 2, 3])['figures'], [A1, A2, A3])
check_that('3 the maps are the same with images', maps([A, A, A], [1, 2, 3])['maps'], ABOUT)
check_that('4 two images, one map', maps([A, B], [1, 1])['figures'], [A1, B1])
check_that('5 the names are not in order, and map 3 has none', maps([B, A, B], [2, 1, 1]), {'n': 3, 'W': 10, 'maps': ABOUT, 'figures': [B2, A1, B1]})
# least 700,000: 3/5 is too little on map 1. On map 2 nothing is known. `all` has 5/10 in A.
check_that('6 reason 4 on one map, 3 on the other', [f[0] for f in maps([B, B], [1, 2], least=700_000)['figures']],
           [[M, 4, 1, 3, 600_000], [M, 3, 0, 0, 0]])
check_that('7 least against S of the map that is named', [f[0][:2] for f in maps([B, B], [1, 2], least=600_000, groups=[[1, 2]])['figures']],
           [[2, 0], [-4, 0]])                             # 8/10 on map 1, 3/5 on map 2: met exactly
check_that('8 and with one millionth more', [f[0] for f in maps([B, B], [1, 2], least=600_001, groups=[[1, 2]])['figures']],
           [[2, 0, 2, 8, 800_000], [M, 4, 1, 3, 600_000]])
check_that('9 no pixel', maps([[], []], [1, 2], weights=[], maps=[[], []], groups=['all', [1]]), {
    'n': 0, 'W': 0, 'maps': [{'open': 0, 'groups': [[0, 0, M, 0]] * 2}] * 2, 'figures': [[[M, 1, 0, 0, M]] * 2] * 2})


def unit(S, a, b):
    return maps(weights=[S], maps=[[1]], groups=[[1]], unit_a=a, unit_b=b)['maps'][0]['groups'][0][3]


check_that("10 S': 0.5, 0.49, 1.5", [unit(1, 1, 2), unit(49, 1, 100), unit(3, 1, 2)], [1, 0, 2])
check_that("11 S' from the exact sum and not from the share", unit(10**12, 10**9, 7), 142_857_142_857_142_857_143)
check_that("12 each S' is rounded: 1/2 and 1/2 give 1 and 1, and together 1",
           [g[3] for g in maps(weights=[1, 1], maps=[[1, 2]])['maps'][0]['groups']], [1, 1, 1])
for name, more, expected in (
        ('no map, and an image names map 1', {'maps': [], 'images': [A], 'names': [1]}, 'Size'),
        ('1,001 maps and a weight 0', {'maps': [[1, 1, 1]] * 1001, 'weights': [0, 1, 1]}, 'Size'),
        ('class 256 on a map that no image names, and lo above hi', {'maps': [[1, 1, 1], [1, 256, 1]], 'images': [A], 'names': [1], 'lo': 1, 'hi': 0}, 'Class'),
        ('an image names map 0, and unit_a is 0', {'images': [A], 'names': [0], 'unit_a': 0}, 'Map'),
        ('an image names map 4 of 3, and b is 0', {'images': [A], 'names': [4], 'b': 0}, 'Scale'),
        ('unit_b is 0, with no image', {'unit_b': 0}, 'Unit'),
        ('a value of a pixel without a class', {'images': [[1, 1, TOP + 1]], 'names': [2]}, 'Value')):
    check_that('13 ' + name, maps(**more), {'refused': expected})


# ---------------------------------------------------------------- groups of rings
# 10 units of 10^-9 degrees are 1 mm. Ring 1 ends at 500,000 units and ring 2 at 1,000,000.
PIXELS = [(500_000, 0, 8, 9), (0, 500_001, 8, 9), (1_000_001, 0, 8, 9), (0, 0, M, 9), (0, 0, 1, 9), (3, 4, 8, M), (3, 4, M, 10)]
# codes:   1                  2                   0                     M             0             M             0
WEIGHTS = [1, 2, 3, 4, 5, 6, 7]


def rings(**more):
    return answer({'question': 'ring_groups', 'px': 0, 'py': 0, 'h': 10, 'kx': 10**8, 'ky': 10**8, 'inner': 0, 'step': 50_000, 'R': 2,
                   'wanted': [8, 9], 'pixels': PIXELS, 'weights': WEIGHTS, 'groups': [[1], [2]], 'images': [],
                   'lo': -TOP, 'hi': TOP, 'least': 0, 'a': 1, 'b': 1, **more})


got = rings(groups=[[1], [2], [1, 2], [0], [3], 'all'])
check_that('14 the area: `open` is 4 + 6', [got['n'], got['W'], got['open']], [7, 28, 10])
# 1/28, 2/28, 3/28 and 15/28 in millionths: 35,714.3, 71,428.6, 107,142.9 and 535,714.3
check_that('15 the groups', got['groups'], [[1, 1, 35_714], [1, 2, 71_429], [2, 3, 107_143], [3, 15, 535_714], [0, 0, 0], [7, 28, ALL]])
got = rings(groups=[[1], [2], [0], [3], 'all'], images=[[5, M, 1, 100, 2, 100, 3]])
# the list 0: (3 + 10 + 21) / 15 = 2.27. all: (5 + 3 + 400 + 10 + 600 + 21) / 26 = 39.96
check_that('16 the figures', [f for f, in got['figures']], [[5, 0, 1, 1, ALL], [M, 3, 0, 0, 0], [2, 0, 3, 15, ALL], [M, 2, 0, 0, M], [40, 0, 6, 26, 928_571]])
check_that('17 the class 8 of a pixel is no ring', rings(groups=[[8]])['groups'], [[0, 0, 0]])
got = rings(h=M, groups=[[1], [0], 'all'], images=[[1] * 7])
# without h only pixel 3, in no ring, and pixel 5, of class 1, are certain
check_that('18 h is missing', [got['open'], got['groups'], [f[0][:2] for f in got['figures']]],
           [20, [[0, 0, 0], [2, 8, 285_714], [7, 28, ALL]], [[M, 2], [1, 0], [1, 0]]])
check_that('19 no pixel', rings(pixels=[], weights=[], groups=[[1]], images=[[]]),
           {'n': 0, 'W': 0, 'open': 0, 'groups': [[0, 0, M]], 'figures': [[[M, 1, 0, 0, M]]]})
got = rings(inner=1, pixels=[(0, 0, 8, 9), (0, 0, M, 9), (11, 0, 8, 9)], weights=[1, 1, 2], groups=[[1], [0]], images=[[7, 7, 9]], least=ALL)
check_that('20 the point itself is outside a ring that begins at 1 mm', [got['open'], got['groups'], [f[0][0] for f in got['figures']]],
           [0, [[1, 2, 500_000], [2, 2, 500_000]], [9, 7]])
for name, more, expected in (
        ('a height too large, and no group', {'h': 1_000_001, 'groups': []}, 'Height'),
        ('no group, and a weight 0', {'groups': [], 'weights': [0] * 7}, 'Size'),
        ('step 0, and a weight 0', {'step': 0, 'weights': [0] * 7}, 'Ring'),
        ('a class 256 in `wanted`, and h too low', {'wanted': [256], 'h': -100_001}, 'Class'),
        ('a class 256 in a group, and h too low', {'groups': [[256]], 'h': -100_001}, 'Height'),
        ('a class 256 in a group, and lo above hi', {'groups': [[256]], 'lo': 1, 'hi': 0}, 'Class'),
        ('a weight 0 of a pixel with the code M', {'weights': [1, 1, 1, 0, 1, 1, 1]}, 'Weight'),
        ('a value of a pixel with the code M', {'images': [[1, 1, 1, TOP + 1, 1, 1, 1]]}, 'Value')):
    check_that('21 ' + name, rings(**more), {'refused': expected})

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
