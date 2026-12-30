"""More examples of `pet of a month`, with answers worked out from the words: long windows, many images, and refusals in a question that has no image. more_pet_examples.py FOLDER asks the
program image_places_pet in FOLDER, and more_pet_examples.py model asks model.py."""
import pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e, model
from examples import *

def everywhere():
    k, r = FOUR[:2]; full = [64] * 4; gap = [64, 64, 64, M]; run = lambda n, l=full: [(8 * i, 8, l) for i in range(n)]; far = one(0, 80_000)
    # 64 in 8 days are 8 for each day, however many days there are.
    for n in (45, 46, 47, 93, 125, 126, 1_000): h(f'the mean by days over {8 * n} days', ask(O, FOUR, *run(n), w=far, days=1), 0, k, r, 8, 0, n, 8 * n); h(f'the mean by start over {n} images', ask(O, FOUR, *run(n), w=far), 0, k, r, 8, 0, n, 8 * n)
    for n in (45, 400): h(f'{n} images with a gap and one without, by days', ask(O, FOUR, *run(n, gap), (8 * n, 8, full), w=far, days=1), 0, k, r, 8, 0, n + 1, 8 * n + 8)
    h('the largest total', ask(O, FOUR, *run(1_000, [MOST] * 4), w=far, hi=G, mean=0, a=G), 0, k, r, E18, 0, 1_000, 8_000); h('the smallest total', ask(O, FOUR, *run(1_000, [-MOST] * 4), w=far, lo=-G, mean=0, a=G), 0, k, r, -E18, 0, 1_000, 8_000)
    # Longitude 2001/960000 on the equator: the column is 43,200 + 1/4000, and the cell with 1/4000 of the weight is the only one with a number.
    h('a cell with a 4,000th of the weight alone', ask(point(1, 0, 480), (43_200, r, 1, 2), (0, 8, [72, 72])), 0, 43_200, r, 9, 0, 1, 8); h('the same place a little to the east, on the equator', ask(point(2_001, 0, 960_000), (43_200, r, 2, 2), (0, 8, [M, 72, M, 72])), 0, 43_200, r, 9, 0, 1, 8)
    for name, more in (('without an image', []), ('with 1,000 images', run(1_000))):
        h(f'lo above hi, {name}', ask(O, FOUR, *more, lo=2, hi=1), VALUE); h(f'Position, {name}', ask(point(0, 61), FOUR, *more), POSITION); h(f'Least, {name}', ask(O, FOUR, *more, least=0), LEAST); h(f'Scale, {name}', ask(O, FOUR, *more, b=0), SCALE)
        h(f'Block, {name}', ask(O, (-1, r, 2, 2), *more), BLOCK); h(f'Cells, {name}', ask(O, (0, 0, 2, 2), *more), CELLS)
    h('the last of 1,000 images begins too early', ask(O, FOUR, *run(999), (8 * 999 - 1, 8, full)), IMAGE); h('a number outside in the last of 1,000 images', ask(O, FOUR, *run(999), (8 * 999, 8, [64, 64, 64, MOST + 1])), VALUE)

def main(where):
    asked.clear(); bad = 0; e.group = 'everywhere'; everywhere()
    if where == 'model': got = [text(model.pet(q)) for *_, q, _ in asked]
    else:
        with tempfile.TemporaryDirectory() as t: got = answers(where, 'pet', [x[3] for x in asked], pathlib.Path(t))
    for (_, g, name, q, want), a in zip(asked, got):
        if text(want) != a: bad += 1; print('WRONG', g, name, 'wanted', text(want), 'got', a)
    print(len(asked), 'questions,', bad, 'wrong'); return bad > 0 or len(got) != len(asked)
if __name__ == '__main__': sys.exit(main(sys.argv[1]))
