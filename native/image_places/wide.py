"""Reason 5, by a second program with wide bounds: wide.py FOLDER [COUNT SEED]. build.sh compiles the files of the program once more, with their proofs, and with a margin of 10^-4 in the place of
10^-40 in bounds_spec.ml, and links image_places_pet_wide. Its answers have to be those of model.py with bounds that are as wide. So both ways to the reason 5 are met often, which
with the margin of the rule only questions do that were looked for: the column is not decided, and the two sums have two figures. How often each is met is printed, and too few are a fault."""
import collections, math, os, pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
from fractions import Fraction as F
WIDE = F(1, 10 ** 4); FEWEST = 40
def kinds_of(q, answer):
    """What a question with wide bounds meets, by counting its numbers. [seen] are the images with a value that meet the first window."""
    if answer[0]: return ['refused']
    if answer[1] is None: return ['the column is open']
    x, y, u = (q[7:10] if q[6] == 0 else (0, 0, 1)); low, high = model.bounds(F(x, u), F(y, u))
    if low == high: return ['an exact place']
    at = 10; left, top, w, g, lo, hi, leave = q[at:at + 7]; n = q[at + 12]; k, r = answer[1:3]; down = 240 * (90 - F(y, u)) - F(1, 2) - r; full = part = 0
    f, t = model.windows(q[:6])[0]
    for i in range(n):
        s = q[at + 13 + i * (2 + w * g):][:2 + w * g]; four = [s[2 + (r + b - top) * w + k + a - left] for b in ((0, 1) if down else (0,)) for a in (0, 1)]; good = [v is not None and lo <= v <= hi for v in four]
        if s[0] < t and s[0] + s[1] > f: full += all(good); part += any(good) and not all(good)
    way = f'{"a whole image" if full else ""}{" and " if full and part and leave else ""}{"a gap" if part and leave else ""}' or 'no value'
    return [f'{"the figure is open" if answer[4] == 5 else "a figure" if answer[4] == 0 else "another reason"}, {way}']
def by_hand():
    """Longitude 1 at latitude 45: C = 43,199.5 + 240 cos 45 = 43,369.2056. With wide bounds it is from there less 0.024 to there and 0.024 more, so `right` is between 0.1816 and 0.2297. L is 10,799.5."""
    s = e.point(1, 45); b = (43_369, 10_799, 2, 2); up, down = [0, 100] * 2, [100, 0] * 2; o = [0, 43_369, 10_799]; T = dict(mean=0)
    yield 'one whole image, from 18.2 to 23', e.ask(s, b, (0, 8, up), **T), [*o, None, 5, 1, 8]
    yield 'the same in tens, from 1.8 to 2.3', e.ask(s, b, (0, 8, up), b=10, **T), [*o, 2, 0, 1, 8]
    yield 'one that grows and one that falls', e.ask(s, b, (0, 8, up), (8, 8, down), **T), [*o, 100, 0, 2, 16]
    # A gap at the lower left: 100 right / (1/2 + right / 2), from 30.7 to 37.4. It has its own two values, so beside a whole image that falls by as much the sum is open.
    gap = [0, 100, None, 100]; yield 'a gap alone', e.ask(s, b, (0, 8, gap), **T), [*o, None, 5, 1, 8]
    yield 'a gap and a whole image', e.ask(s, b, (0, 8, gap), (8, 8, down), **T), [*o, None, 5, 2, 16]; yield 'a gap and two whole images that are level together', e.ask(s, b, (0, 8, gap), (8, 8, up), (16, 8, down), b=100, **T), [*o, 1, 0, 3, 24]
    yield 'two gaps, which could be level together', e.ask(s, b, (0, 8, gap), (8, 8, [100, 0, None, 0]), **T), [*o, None, 5, 2, 16]
    yield 'the upper number alone is the same for both', e.ask(s, b, (0, 8, [None, 7, None, None]), (8, 8, up), (16, 8, down), **T), [*o, 107, 0, 3, 24]
    # At longitude 2 the bounds are 0.048 on each side of 43,538.911: the whole number 43,539 is 0.09 away. At -2.0004 the bounds go past one.
    yield 'a whole number between the bounds', e.ask(e.point(20, 45), (46_593, 10_799, 2, 2), (0, 8, up)), [0, None, 10_799, None, 5, None, None]      # 46,593.6 less or more 0.48
    yield 'and in each window, also without an image', e.ask(e.point(20, 45), (0, 0, 1, 1), w=e.steps(0, 16, 8, 8)), [0, None, 10_799, *[None, 5, None, None] * 3]
    yield 'an exact column is decided', e.ask(e.point(1, 0, 480), (43_200, 21_599, 1, 2), (0, 8, [160] * 2)), [0, 43_200, 21_599, 20, 0, 1, 8]; yield 'also at 60 degrees', e.ask(e.point(1, 60, 1), (43_319, 7_199, 2, 2), (0, 8, [160] * 4)), [0, 43_319, 7_199, 20, 0, 1, 8]
def main(folder, count=6000, seed=7):
    model.WIDE = WIDE; r = random.Random(seed); hand = list(by_hand()); l = [q for _, q, _ in hand] + [e.some(r, r.choice([1, 3, 10])) for _ in range(count)]; tally = collections.Counter(); bad = 0
    with tempfile.TemporaryDirectory(prefix='places-') as t: got = e.answers(folder, 'pet', l, pathlib.Path(t), 'image_places_pet_wide')
    if len(got) != len(l): sys.exit(f'{len(got)} answers to {len(l)}')
    for i, (q, a) in enumerate(zip(l, got)):
        ours = model.pet(q); wants = [ours, hand[i][2]] if i < len(hand) else [ours]
        if any(e.text(w) != a for w in wants):
            bad += 1
            if bad < 9: print('WRONG', hand[i][0] if i < len(hand) else i, '\n  ', e.text(q)[:300], '\n   got  ', a[:200], *('\n   wants ' + e.text(w)[:200] for w in wants))
        if i >= len(hand): tally.update(kinds_of(q, ours))
    for k, n in sorted(tally.items()): print(f'{n:7}  {k}')
    for k in ('the column is open', 'the figure is open, a whole image', 'the figure is open, a gap', 'the figure is open, a whole image and a gap', 'a figure, a whole image', 'a figure, a gap', 'a figure, a whole image and a gap', 'an exact place'):
        if tally[k] < (FEWEST if count >= 6000 else 1): bad += 1; print(f'WRONG only {tally[k]} questions: {k}')
    print(f'wide bounds: {len(l)} questions, {bad} wrong'); return bad
if __name__ == '__main__': sys.exit(main(sys.argv[1], *map(int, sys.argv[2:4])) > 0)
