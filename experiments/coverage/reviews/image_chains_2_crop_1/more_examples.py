"""Questions in which two arguments that have nothing to do with each other come together, or a list has a length that no other example has. The answers are worked out by hand.
more_examples.py FOLDER runs them for the program image_chains_2_crop in FOLDER. It stands beside examples.py."""
import pathlib, sys, tempfile
import examples as E
from examples import F, M, OWN, NO, ask, at, gives, mill, modis, tenth, CLASS, MILLION

def cases():
    l = []; one = dict(B=0, least=1, centres=[(1, [0])], seen=())
    def alone(name, images, v, far=None, how=0, **k):
        """One date and one centre with 0: [v] is what is shown."""
        l.append((name, ask(**one | dict(images=images) | k), gives((1, 0, 1, far, M, M, 1), (v, *OWN, 0)) if v is not M else gives((M, 1, M, M, M, M, 0), (M, *NO, 4))))
    half = [at(0, 3, 1)]; quarter = MILLION // 4
    for reach in (0, 1, 23, 37, 100, 120, 400): alone(f'a number below 0 is not used, reach {reach}', [at(0, 3, -1)], M, reach=reach)
    for fit in range(4): alone(f'both 0 and `zero`, fit to {fit}', [at(0, 0, 0)], 0, 0, zero=1, fit=fit)
    # The index is 1 / 2. With a from 1 to 40 it is shown as a / 2, and a half goes up.
    for a in range(1, 41): alone(f'a is {a}', half, (a + 1) // 2, quarter, a=a)
    for mark in range(11):
        for reach in (0, 120, 399, 400): alone(f'mark {mark} and reach {reach}', half, 500_000, quarter, mark=mark, reach=reach)
    for before in (0, 1, 366):
        for after in (0, 1, 366): alone(f'before {before} and after {after}', half, 500_000, quarter, before=before, after=after)
    for day in (1, 999, 2_222, 18_444, 84_005): alone(f'A is day {day}', [at(day, 3, 1)], 500_000, quarter, A=day, B=day)
    # Any number of classes that are left out: the class 1 is not among them, or it is the last of them, or the last is no class.
    for n in range(1, 257):
        l.append((f'{n} left out, and the last is the class', ask(**one | dict(images=half, leave=[2] * (n - 1) + [1])), gives((M, 2, M, M, M, M, 1), (500_000, *OWN, 0))))
        alone(f'{n} left out', half, 500_000, quarter, leave=[2] * n); l.append((f'{n} left out, and the last is 256', ask(**one | dict(images=half, leave=[2] * (n - 1) + [256])), [CLASS]))
    # n images of one date with the index 1 / 2, and n images of MODIS beside the second date, which has no image.
    for n in range(1, 101):
        alone(f'{n} images', half * n, 500_000, quarter)
        l.append((f'{n} images of MODIS', ask(B=2, S=1, L=1, before=0, after=1, images=[tenth(0, 0), tenth(2, 2)], seen=[modis(0, 0), *[modis(1, 1)] * n, modis(2, 2)], centres=[(1, [0] * 3)], least=1), gives((1, 0, 1, 50_000, M, M, 3), (0, *OWN, 0), (100_000, 1, 8, 0), (200_000, *OWN, 0))))
    # n dates with x = 0, 1, 0, 1, ... and y = x / 10, and one more with x = 3 and the quality 1: by the line it has 3 / 10 and the mark 5.
    for n in range(2, 41):
        for fit in range(4):
            y = [i % 2 for i in range(n)]; far = mill(F(sum(y) + 9, 100))
            q = ask(B=n, S=1, L=1, before=0, after=1, fit=fit, pairs=n, mark=0, images=[tenth(v, i) for i, v in enumerate(y)], seen=[*(modis(i, v) for i, v in enumerate(y)), modis(n, 3, 1)], centres=[(1, [0] * (n + 1))], least=1)
            l.append((f'{n} pairs, all wanted, fit to {fit}', q, gives((1, 0, 1, far, M, M, n + 1), *((v * 100_000, *OWN, 0) for v in y), (300_000, 1, 5, 0))))
    return l
def main(folder):
    l = cases(); wrong = 0
    with tempfile.TemporaryDirectory() as t: got = E.answers(folder, [q for _, q, _ in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (name, q, want), a in zip(l, got):
        if E.text(want) != a or list(want) != E.model.crop(q):
            wrong += 1
            if wrong < 25: print(name, '\n  ', E.text(q)[:200], '\n   wanted', want[:24], 'got', a[:140], 'model', E.model.crop(q)[:24])
    print(f'{len(l)} questions with two things together; {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1])))
