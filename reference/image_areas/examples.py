"""The worked examples of rule_3.md, with all their figures. Prints which agree."""
import sys

from image_areas import *

good = bad = 0
M = None


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def ask(weights, classes, groups, images, lo=-VALUE, hi=VALUE, least=0, a=1, b=1):
    return answer({'question': 'groups', 'weights': weights, 'classes': classes, 'groups': groups, 'images': images,
                   'lo': lo, 'hi': hi, 'least': least, 'a': a, 'b': b})


# ---------------------------------------------------------------- groups
WEIGHTS, CLASSES = [4, 4, 2, 1, 4, 5], [8, 10, 6, 8, M, 12]
A, B = [10, 20, 30, M, 40, M], [-3, M, 0, 7, 5, M]
CROPS, TREES, SHRUBS, SEVEN = [8, 9, 10, 11], [6, 13], [12], [7]


def six(group, image, **more):
    return ask(WEIGHTS, CLASSES, [group], [image], **more)['figures'][0][0]


def of_all(weights, values, **more):
    return ask(weights, [5] * len(weights), ['all'], [values], **more)['figures'][0][0]


whole = ask(WEIGHTS, CLASSES, [CROPS, TREES, SHRUBS, 'all', SEVEN], [A, B])
check_that('1', [whole[part] for part in ('n', 'W', 'open')], [6, 20, 4])
check_that('2', whole['groups'], [[3, 9, 450_000], [1, 2, 100_000], [1, 5, 250_000], [6, 20, MILLION], [0, 0, 0]])
check_that('3', whole['figures'][0], [[15, 0, 2, 8, 888_889], [-1, 0, 2, 5, 555_556]])
check_that('4 trees, B', whole['figures'][1][1], [0, 0, 1, 2, MILLION])
check_that('4 shrubs, A', whole['figures'][2][0], [M, 3, 0, 0, 0])
check_that('4 class 7, A', whole['figures'][4][0], [M, 2, 0, 0, M])
check_that('5', whole['figures'][3][0], [24, 0, 4, 14, 700_000])
check_that('5 a = 100', six('all', A, a=100)[0], 2_429)
check_that('6 lo = 0, crops', six(CROPS, B, lo=0), [7, 0, 1, 1, 111_111])
check_that('6 lo = -3, crops', six(CROPS, B, lo=-3), whole['figures'][0][1])
check_that('6 lo = 0, all', six('all', B, lo=0), [4, 0, 3, 7, 350_000])
check_that('7 888,888', six(CROPS, A, least=888_888), [15, 0, 2, 8, 888_889])
check_that('7 888,889', six(CROPS, A, least=888_889), [M, 4, 2, 8, 888_889])
check_that('8 500,000', of_all([1, 1], [5, M], least=500_000), [5, 0, 1, 1, 500_000])
check_that('8 500,001', of_all([1, 1], [5, M], least=500_001), [M, 4, 1, 1, 500_000])
check_that('9 least 0', of_all([1, 1], [M, M]), [M, 3, 0, 0, 0])
check_that('9 least 1,000,000', of_all([1, 1], [5, 5], least=MILLION), [5, 0, 2, 2, MILLION])
for weights, values, expected in (([1, 1], [1, 2], 2), ([1, 1], [-1, -2], -1), ([3, 1], [0, 2], 1), ([1, 3], [0, -2], -1)):
    check_that(f'10 {weights} {values}', of_all(weights, values)[:2], [expected, 0])
check_that('11', ask([], [], ['all', CROPS, SEVEN], [[], []]), {
    'n': 0, 'W': 0, 'open': 0, 'groups': [[0, 0, M]] * 3, 'figures': [[[M, 1, 0, 0, M]] * 2] * 3})
none = ask(WEIGHTS, CLASSES, [CROPS, 'all'], [])
check_that('12', none, {'n': 6, 'W': 20, 'open': 4, 'groups': [[3, 9, 450_000], [6, 20, MILLION]], 'figures': [[], []]})
check_that('13 a class twice', ask(WEIGHTS, CLASSES, [[8, 8]], [A, B]), ask(WEIGHTS, CLASSES, [[8]], [A, B]))
check_that('13 two groups', ask(WEIGHTS, CLASSES, [[8], [8, 10]], [])['groups'], [[2, 5, 250_000], [3, 9, 450_000]])
bare = ask([1, 1], [M, M], ['all', [0]], [[1, 3]])
check_that('14', [bare['figures'][0][0][:2], bare['figures'][1][0][1], bare['open'], bare['W']], [[2, 0], 2, 2, 2])
for other, expected in ((2, 333_333), (1_999_999, 1), (2_000_000, 0)):
    check_that(f'15 {other}', ask([1, other], [5, 6], [[5]], [])['groups'], [[1, 1, expected]])
check_that('16', of_all([3, 1], [5_000_000, -3_000_000], lo=0, a=864, b=10_000_000), [432, 0, 1, 3, 750_000])
check_that('16 both negative', of_all([3, 1], [-5_000_000, -3_000_000], lo=0, a=864, b=10_000_000)[:2], [M, 3])
MANY = [1] * 2_000_000
for name, got, expected in (
        ('1,001 images and a weight 0', ask([0], [5], ['all'], [[1]] * 1001), 'Size'),
        ('2,000,000 pixels and 501 images', ask(MANY, MANY, ['all'], [MANY] * 501), 'Size'),
        ('a list without an entry', ask([1], [5], [[]], []), 'Size'),
        ('weight 0 and class 256', ask([0], [256], ['all'], []), 'Weight'),
        ('lo above hi and a value', ask([1], [5], ['all'], [[VALUE + 1]], lo=5, hi=4), 'Limits'),
        ('a value', ask([1], [5], ['all'], [[VALUE + 1]]), 'Value'),
        ('a value in no group', ask([1, 1], [5, 6], [[5]], [[1, VALUE + 1]]), 'Value'),
        ('least and b', ask([1], [5], ['all'], [], least=MILLION + 1, b=0), 'Least')):
    check_that('17 ' + name, got, {'refused': expected})
check_that('17 the value 10^13', of_all([1], [VALUE])[:2], [VALUE, 0])


# ---------------------------------------------------------------- rings
def ring(*pixels, **more):
    question = {'question': 'rings', 'px': 0, 'py': 0, 'h': 1_000, 'kx': 100_000_000, 'ky': 100_000_000, 'inner': 50_000,
                'step': 50_000, 'R': 3, 'wanted': [8, 9, 10, 11], 'pixels': pixels, **more}
    found = answer(question)
    return found.get('codes', found.get('refused'))


FAR = 1_000_000
for number, pixel, expected in (
        (18, (FAR, 0, 8, 999), 1), (18, (FAR + 1, 0, 8, 999), 2), (18, (500_000, 0, 8, 999), 0), (18, (500_001, 0, 8, 999), 1),
        (19, (600_000, 800_000, 8, 999), 1), (19, (-600_000, -800_001, 8, 999), 2), (19, (2_000_000, 0, 8, 999), 3),
        (19, (2_000_001, 0, 8, 999), 0), (20, (FAR, 0, 8, 1_000), 0), (20, (FAR, 0, 8, 1_001), 0), (20, (FAR, 0, 8, M), M),
        (21, (FAR, 0, 6, 999), 0), (21, (FAR, 0, 6, M), 0), (21, (FAR, 0, M, 1_000), 0), (21, (FAR, 0, M, 999), M),
        (21, (0, 0, M, M), 0)):
    check_that(f'{number} {pixel}', ring(pixel), [expected])
check_that('22', ring((FAR, 0, 8, 999), (FAR, 0, 6, 999), h=M), [M, 0])
check_that('23', [ring((0, 0, 8, 999), inner=inner) for inner in (0, 1)], [[1], [0]])
together = ask([1] * 5, [1, 1, 0, M, 3], [[1], [2], [3]], [[100, 300, 5, 7, M]])
check_that('24', [f for f, in together['figures']], [[200, 0, 2, 2, MILLION], [M, 2, 0, 0, M], [M, 3, 0, 0, 0]])
check_that('24 open', together['open'], 1)
check_that('25', [ring(R=256), ring(ky=0, step=0), ring((0, NORTH + 1, 256, 1)), ring(h=1_000_001)],
           ['Size', 'Degree', 'Position', 'Height'])

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
