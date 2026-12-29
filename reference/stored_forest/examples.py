"""The worked examples 12 to 20 of rule_8.md. Prints which agree."""
import sys

from stored_forest import HALF_DAY, answer

M = None
MILLION, BILLION = 10**6, 10**9
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def split(feature, limit, low=1, high=2):
    """A tree of one split. The limit is in billionths, the leaves in units."""
    return [[feature, limit, 1, 2], [int(low * MILLION)], [int(high * MILLION)]]


def day(last, time=0):
    return [time, [[0] * 4] * 16 + [[v if v is M else v * BILLION for v in last]]]


A, B = split(2, 500_000_000, 30, 50), split(8, 285_720_800_000, 20, 40)
FOUR = [290, 300, 310, 320]
BASE = {'question': 'forest', 'pixel': [1000, 1000, 2000, 1000, 3000, 2000, 1000, 40000], 'time': 0, 'images': [day(FOUR)], 'place': [0, 4, 0, 4, 2, 2],
        'zones': [7], 'forests': [[7, [A, B]]], 'short': 'none', 'a': 1, 'b': 10_000}


def of(trees=None, **more):
    q = {**BASE, **more}
    if trees:
        q['forests'] = [[7, trees]]
    found = answer(q)
    return found.get('refused') or found['answer']


def sides(feature, *limits, **more):
    """100 for at most, 200 for above."""
    return [of([split(feature, limit)], **more)[0] for limit in limits]


def with_bands(**bands):
    pixel = list(BASE['pixel'])
    for name, v in bands.items():
        pixel[int(name[1]) - 1] = v
    return {'pixel': pixel}


check_that('12', [of(), of([split(2, 499_999_999, 30, 50), B]), of([A, split(8, 285_720_799_999, 20, 40)])], [[2500, 0, 7], [3500, 0, 7], [3500, 0, 7]])
for feature, limit in ((1, 200_000_000), (3, -200_000_000), (5, -200_000_000), (6, 500_000_000)):
    check_that(f'13 feature {feature}', sides(feature, limit, limit - 1), [100, 200])
check_that('13 feature 4', sides(4, 749_906_261, 749_906_262), [200, 100])
check_that('13 feature 7', sides(7, 1_508_840_551_181, 1_508_840_551_182), [200, 100])
for bands, value in (({'B4': 21, 'B5': 10}, -1), ({'B4': 10, 'B5': 10}, 0), ({'B4': 0, 'B5': 10}, 1)):
    check_that(f'14 the root, {value}', sides(0, value * BILLION, value * BILLION - 1, **with_bands(**bands)), [100, 200])
check_that('14 0 : 0', sides(2, 0, -1, **with_bands(B4=0, B5=0)), [100, 200])
check_that('15 in the middle', sides(25, 305 * BILLION, 304 * BILLION), [100, 200])
check_that('15 at (1, 0)', sides(25, 293 * BILLION, 292 * BILLION, place=[0, 4, 0, 4, 1, 0]), [100, 200])
three = [day([300] * 4, -HALF_DAY), day([310] * 4), day([900] * 4, HALF_DAY)]
check_that('16 mean', sides(25, 305 * BILLION, 305 * BILLION - 1, images=three), [100, 200])
check_that('16 none', of(images=[day(FOUR, -HALF_DAY - 1), day(FOUR, HALF_DAY)]), [M, 4, 7])
holed = [day([M, 300, 310, 320])]
check_that('17 none', of(images=holed), [M, 5, 7])
check_that('17 leave', sides(25, 310 * BILLION, 310 * BILLION - 1, images=holed, short='leave'), [100, 200])
check_that('17 at (4, 1)', of(images=holed, place=[0, 4, 0, 4, 4, 1]), [2500, 0, 7])
check_that('17 four times', of(images=[day([M] * 4)], short='leave'), [M, 5, 7])
check_that('17 two images', sides(25, 302 * BILLION, 302 * BILLION - 1, images=[day([M, 300, 300, 300]), day([308, 300, 300, 300], 1)]), [100, 200])
both = [[7, [A]], [4, [B]]]
no_band = with_bands(B1=M)
check_that('18', [of(zones=[7, 4], forests=both), of(zones=[4, 7], forests=both), of(zones=[1, 7]), of(zones=[]), of(zones=[1], **no_band), of(images=[], **no_band)],
           [[3000, 0, 7], [2000, 0, 4], [M, 2, 1], [M, 1, M], [M, 2, 1], [M, 3, 7]])
check_that('19', [of([[[2_500_000]]], b=MILLION)[0], of([[[BILLION]]], b=1)[0], of([[[1]], [[2]]], b=1)[0]], [3, BILLION, 2])
large = day(FOUR)
large[1] = [[2 * 10**18, 0, 0, 0], *large[1][1:]]
check_that('20', [of(images=[day(FOUR, i) for i in range(101)]), of(**with_bands(B1=65_536)), of(images=[day(FOUR)] * 2), of(images=[large]), of(place=[4, 4, 0, 4, 4, 2]), of(zones=[7, 7]), of([split(26, 0)]), of([[[2, 0, 0, 1], [5]]]), of(b=0)],
           ['Size', 'Scene', 'Time', 'Weather', 'Place', 'Zone', 'Tree', 'Tree', 'Scale'])

LEAVES = [[1_000_000], [5_000_000]]
check_that('20 a node named twice, and a third leaf that nobody names', [of([[[2, 0, 1, 1], *LEAVES]]), of([[[2, 0, 1, 2], *LEAVES, [9_000_000]]])], ['Tree'] * 2)
check_that('20 a leaf of -1, and of 10^9 + 1', [of([[[-1]]]), of([[[BILLION + 1]]])], ['Tree'] * 2)

# Read from the words, with no example in the rule.
check_that('two splits name one node', of([[[2, 0, 1, 2], [8, 0, 2, 3], *LEAVES]]), 'Tree')
check_that('a part that is cut off', of([[[2, 0, 1, 2], *LEAVES, [8, 0, 4, 5], *LEAVES]]), 'Tree')

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
