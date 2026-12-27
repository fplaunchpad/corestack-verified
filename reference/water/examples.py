"""The 15 worked examples of section 7 of the rule, with the numbers that it prints.

usage: examples.py      one line for each example; exits with 1 if a number differs
"""
import sys
import second
from second import Refused

M = 1_000_000


def body(*classes, area=M, holder=1, number=1):
    return [(area, number, holder, c) for c in classes]


def mcm(*years): return [tuple(M * v if v != -1 else -1 for v in y) for y in years]


def one(pixels, crops=None, **arguments):
    n = len(pixels[0][3]); return second.pixels(n, 1, [[1]], pixels, crops or [[(0, 0, 0, 0)] * n], **arguments)


def refused(call, *given, **arguments):
    try: call(*given, **arguments)
    except Refused as e: return e.why
    return 'accepted'


FIRST = body((4, 3, 1), (3, 2, 6), (2, 2, 6), (6, 6, 2), (4, 6, 6))
NONE = (-1, -1, -1)
CROPS = [[(20 * M, 4 * M, 30 * M, 10 * M), (40 * M, -1, 0, 0), (10 * M, 0, 0, 0)]]
OVER_TWO = body((4, 2), (3, 6), (2, 6), (4, 4), (2, 2)) + body((2, 3), (6, 2), holder=2)
NO_CROPS_2 = [[(0, 0, 0, 0)] * 2] * 2


def ex1():
    r = one(FIRST); short = one([(*p[:3], p[3][:2]) for p in FIRST])
    yield r.areas[0], mcm((4, 3, 2), (3, 1, 0), (1, 0, 0))
    yield r.shares[0], [(800_000, 600_000, 400_000), (600_000, 200_000, 0), (200_000, 0, 0)]
    yield (r.extent, r.size, short.extent, short.size), ([5 * M], [1], [4 * M], [0])


def ex2():
    r, whole = one(FIRST), one(FIRST, base=1)
    yield r.of_water[0], (1_000_000, 361_111, 166_667)
    yield whole.of_water[0], (533_333, 266_667, 133_333)
    yield (r.mean_area[0], r.ratio[0]), ((2_666_667, 1_333_333), 5_000)


def ex3(): yield one(FIRST, CROPS).of_crops[0], (80_556, 68_182, 200_000)


def ex4():
    p = body((2, 0), (4, 6), (3, 0), (6, 2))
    for gaps, second_year, rabi, kharif, ratio in ((0, (1, 0, 0), 333_334, 2 * M, 5_000), (1, NONE, 666_667, 3 * M, 6_667)):
        r = one(p, gaps=gaps)
        yield (r.extent, r.areas[0]), ([4 * M], mcm((3, 2, 1), second_year))
        yield (r.of_water[0][1], r.mean_area[0][0], r.ratio[0]), (rabi, kharif, ratio)


def ex5():
    for gaps in (0, 1):
        r = one(body((4, 0, 2), (3, 255, 6)), gaps=gaps)
        yield (r.areas[0], r.extent, r.mean_area[0][0]), (mcm((2, 2, 1), NONE, (1, 0, 0)), [2 * M], 1_500_000)


def ex6():
    for base in (0, 1):
        r = one(body((6, 8), (1, 10)), [[(M, M, M, M), (0, 0, 0, 0)]], base=base)
        yield (r.areas[0], r.extent, r.shares[0], r.size), ([(0, 0, 0)] * 2, [0], [NONE] * 2, [0])
        yield (r.of_water[0], r.of_crops[0], r.mean_area[0], r.ratio[0]), (NONE, (0, 0, 0), (0, 0), -1)


def ex7():
    r = one(body((0, 0), (0, 0)), [[(M, M, M, M)] * 2])
    yield (r.areas[0], r.extent, r.shares[0], r.size), ([NONE] * 2, [-1], [NONE] * 2, [-1])
    yield (r.of_water[0], r.of_crops[0], r.mean_area[0], r.ratio[0]), (NONE, NONE, (-1, -1), -1)


def ex8():
    crops = [[(M, M, M, M)] * 2]
    r = second.pixels(2, 1, [], [], crops)
    yield (r.ws_areas[0], r.ws_extent[0], r.of_water[0], r.of_crops[0], r.mean_area[0], r.ratio[0]), ([NONE] * 2, -1, NONE, NONE, (-1, -1), -1)
    r = second.pixels(2, 1, [], [], crops, bare=1)
    yield (r.ws_areas[0], r.ws_extent[0], r.of_water[0], r.of_crops[0], r.mean_area[0], r.ratio[0]), ([(0, 0, 0)] * 2, 0, NONE, (0, 0, 0), (0, 0), -1)


def ex9():
    p = body((6, 6, 3), (6, 6, 3)); r = one(p)
    yield (r.extent, r.shares[0]), ([2 * M], [(0, 0, 0), (0, 0, 0), (1_000_000, 1_000_000, 0)])
    yield (r.of_water[0][1], one(p, base=1).of_water[0][1]), (1_000_000, 333_333)


def ex10():
    for split, areas, extents in (
            (0, [[(3_000_000, 1_500_000, 1_000_000), (2_500_000, 1_000_000, 500_000)]] * 2, [3_500_000] * 2),
            (1, [[(5_000_000, 3_000_000, 2_000_000), (3_000_000, 1_000_000, 1_000_000)],
                 [(1_000_000, 0, 0), (2_000_000, 1_000_000, 0)]], [5_000_000, 2_000_000])):
        r = second.pixels(2, 2, [[1, 2]], OVER_TWO, NO_CROPS_2, split=split)
        yield (r.areas[0], r.extent, r.size), (mcm((6, 3, 2), (5, 2, 1)), [7 * M], [1])
        yield (r.ws_areas, r.ws_extent), (areas, extents)


def ex11():
    r = second.pixels(2, 2, [[1, 2, 0]], OVER_TWO, NO_CROPS_2)
    yield (*r.ws_extent, r.left_extent), (2_333_334, 2_333_333, 2_333_333)
    yield (r.ws_areas[0][0][2], r.ws_areas[1][0][2], r.left_areas[0][2]), (666_667, 666_667, 666_666)
    a, b = (second.pixels(2, 2, [l], OVER_TWO, NO_CROPS_2, split=1) for l in ([1, 2, 0], [1, 2]))
    yield a, b
    yield (a.left_areas, a.left_extent), ([(0, 0, 0)] * 2, 0)


def ex12():
    for area, size in ((4_999_999, 0), (5_000_000, 1), (9_999_999, 1), (10_000_000, 2), (49_999_999, 2), (50_000_000, 3), (4_995_000, 0)):
        yield one(body((2,), area=area)).size, [size]


def ex13():
    r = second.pixels(2, 1, [[1], [1]], body((2, 0), area=5 * M) + body((2, 2), number=2), [[(0, 0, 0, 0)] * 2])
    yield ([y[0] for y in r.ws_areas[0]], r.mean_area[0][0]), ([6 * M, -1], 6 * M)


def ex14():
    r = second.layer(2, 1, [[1]], [-1], [-1], [[(30 * M, 750_000, 333_333, 0), (0, 0, 0, 0)]], [[(0, 0, 0, 0)] * 2])
    yield (r.extent, r.areas[0][0][1]), ([40 * M], 13_333_320)


def ex15():
    crops = [[(0, 0, 0, 0)]] * 3
    yield refused(second.pixels, 1, 3, [[1, 2]], body((2,), holder=3), crops), 'elsewhere'
    yield refused(second.pixels, 1, 3, [[2, 2]], body((2,), holder=2), crops), 'list'
    lay = lambda extent, year: refused(second.layer, 1, 3, [[1]], [extent], [-1], [[year]], crops)
    yield lay(-1, (-1, 400_000, 500_000, 0)), 'order'
    yield lay(40 * M, (30_000_042, 750_000, 0, 0)), 'disagree'
    yield lay(40 * M, (30_000_041, 750_000, 0, 0)), 'accepted'


def main():
    bad = count = 0
    for i in range(1, 16):
        pairs = list(globals()[f'ex{i}']()); count += len(pairs)
        for got, wanted in pairs:
            if got != wanted: bad += 1; print(f'example {i}: {got}\n    the rule has {wanted}')
    print(f'15 worked examples, {count} comparisons, {bad} differ'); sys.exit(bool(bad))


if __name__ == '__main__': main()
