"""More questions with answers worked out from the words: more_examples.py FOLDER. Rings that are too short for an area, equal parts, rings gone round many times, sums above 10^35, longitudes that
no 64-bit number has, corners whose latitudes differ by less than a unit, and more parts, rings and corners than the other tests ask."""
import pathlib, sys, tempfile
sys.path[:0] = [str(pathlib.Path(__file__).resolve().parent), str(pathlib.Path(__file__).resolve().parent.parent / 'repaired_outlines')]
import examples as e, model
from fractions import Fraction as F
D, box, edges, SQUARE = e.D, e.box, e.edges, e.SQUARE
def cases():
    l = []; case = lambda name, q, *want: l.append((name, q, list(want)))
    # The first ring of a part is its outer one, also when it has no area: with round no point is in, and with side a hole alone takes away. With odd the hole is in.
    for name, r in (('a line', [(5, 5), (7, 9)]), ('one corner', [(1, 1)]), ('no corner', [])):
        for f, want in ((e.ODD, [SQUARE]), (e.ROUND, []), (e.SIDE, [])): case(f'{name} as the outer ring, {f}', e.ask(f, [[r, SQUARE]]), 0, *edges(*want))
    # Two equal parts give 2, and the hole of the third takes 1 away.
    far = box(9, 9, 10, 10); case('two equal parts and a hole over them', e.ask(e.SIDE, [[SQUARE], [SQUARE], [far, SQUARE]]), 0, *edges(SQUARE, far))
    case('one part and a hole over it', e.ask(e.SIDE, [[SQUARE], [far, SQUARE]]), 0, *edges(far))
    for n in (101, 1001):
        for f in e.FILLS: case(f'a square gone round {n} times, {f}', e.ask(f, [[SQUARE * n]]), 0, *edges(SQUARE))
    # The sum of P.x Q.y - Q.x P.y is 8.64 x 10^34 for the whole range, and twice this for the ring that goes round twice.
    big = box(-180 * D, -60 * D, 180 * D, 60 * D); case('the whole range gone round twice, side', e.ask(e.SIDE, [[big * 2]]), 0, *edges(big))
    small = box(179 * D + 1, 1, 179 * D + 3, 2)
    for f in e.FILLS: case(f'a square of two units at 179 degrees, {f}', e.ask(f, [[small]]), 0, *edges(small))
    # Two figures of eight over the whole range. Their crossings, and those with each other, have more than 30 digits below the line.
    p = [(-180 * D, 2 - 60 * D), (180 * D - 2, 60 * D - 3), (180 * D - 2, 2 - 60 * D), (1 - 180 * D, 60 * D - 2)]; q = [(4 - 179 * D, 2 - 60 * D), (179 * D - 4, 60 * D - 2), (179 * D - 5, -60 * D), (2 - 179 * D, 60 * D - 1)]
    o = [[p], [q]]; answer = model.border(e.ODD, o)
    for a, b in zip(answer, answer[1:]): assert [v for x, y in a for v in (y, x)] < [v for x, y in b for v in (y, x)]
    case('corners whose latitudes differ by less than a unit', e.ask(e.ODD, o), 0, 0, len(answer), *(v for x in answer for c in x for y in c for v in (F(y).numerator, F(y).denominator)))
    return l
def long_cases():
    """Longer lists than those of long_lines.py. The one that is another one is the first, so a list that is cut in front shows it."""
    n = 20_002; b = [box(3 * i, i % 5, 3 * i + 2, i % 5 + 1) for i in range(n)]; b[0] = box(-9, -9, -1, 50)
    yield f'{n:,} parts', e.ask(e.ROUND, [[x] for x in b]), [0, *edges(*b)]
    yield f'{n:,} holes', e.ask(e.SIDE, [[box(-20, -20, 3 * n, 90), *b]]), [0, *edges(box(-20, -20, 3 * n, 90), *(x[::-1] for x in b))]
    m = 40_001; stairs = [((i // 2 + i % 2) * 10 ** 11, i // 2 * 10 ** 11) for i in range(m)]; stairs.append((0, stairs[-1][1])); yield f'a staircase of {m + 1:,} corners', e.ask(e.SIDE, [[stairs]]), [0, *edges(stairs)]
    out = [(181 * D, 0)] + [(0, 0)] * 20_001; yield 'the first of 20,002 corners is beyond the range', e.ask(e.ODD, [[out]]), [e.RANGE]
    yield 'the only corner of the first of 20,002 rings is beyond the range', e.ask(e.ODD, [[[(0, 60 * D + 1)], *[[(0, 0)]] * 20_001]]), [e.RANGE]
if __name__ == '__main__':
    wrong = 0; l = cases()
    with tempfile.TemporaryDirectory(prefix='outline-') as t:
        t = pathlib.Path(t)
        for (name, q, want), got in zip(l, e.answers(sys.argv[1], [q for _, q, _ in l], t), strict=True):
            if got != e.text(want) or model.repaired_outlines(q) != want: wrong += 1; print('WRONG', name, got[:300], '\n   wanted', e.text(want)[:300], '\n   model ', e.text(model.repaired_outlines(q))[:300])
        for name, q, want in long_cases():
            got, = e.answers(sys.argv[1], [q], t); good = got == e.text(want); wrong += not good; print(name, 'as it should be' if good else 'WRONG ' + got[:200], flush=True)
    print(f'{len(l)} questions and 5 long ones, {wrong} wrong'); sys.exit(wrong > 0)
