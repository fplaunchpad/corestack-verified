"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The words that say how the line is laid out have to change the line that
is given out. The words without an effect have to be those that are listed: `spread` and `flat`, which the rule asks for and does not use here."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
# Each window has one day, and two days lie between them, so that a day with another number is missing.
W = [(13, 14), (1, 2), (4, 5), (7, 8), (10, 11)]; D = [[1, 3, 1, 2], [4, 5, 0, 9], [7, 4, 4, 4], [10, 9, 8, 7], [13, 5, 6, 4]]
# In the second area the last cell has no score, so that `short` shows, and in the third the score of each cell is another one with another scale.
KINDS = {'score': ({0, 8, 17, 21}, {2, 3}, [e.rain(W, [3, 5, 7], D, a=1000)]),
         'area': ({0, 8, 17, 21}, set(), [e.area_of(W, [3, 5, 7], D, a=1000, b=3, fine=100), e.area_of(W, [3, 5, 7], [*D[:-1], [13, 5, 6, None]], a=1000), e.area_of(W, [3, 5, 7], D, a=999, b=1, fine=1000)])}
def changed(base):
    for i, v in enumerate(base):
        n = v or 0
        for w in dict.fromkeys([n + 1, n - 1, n + 4, n - 4, *range(-3, 12), 17, 20, 30, 100, 200, 1000, 10 ** 6, 10 ** 7, None]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    bad = numbers = 0
    for name, (layout, quiet, bases) in KINDS.items():
        other = set(); size = len(bases[0])
        for base in bases:
            every = list(changed(base)); first, *rest = e.answers(run, [e.text(q) for q in [base, *(q for _, q in every)]]); numbers += size; assert len(rest) == len(every) and len(base) == size and first[:2] == '0 ', first
            assert base[8] == 4 and base[17] == 3 and base[21] == 5; other |= {i for (i, _), g in zip(every, rest) if g != first and g[:2] == '0 '}; still = layout - {i for (i, _), g in zip(every, rest) if g != first}
            if still: bad += 1; print(f'{name}: the layout does not change the line: {sorted(still)}')
        got = set(range(size)) - layout - other
        if got != quiet: bad += 1; print(f'{name}: without an effect {sorted(got)}, and listed {sorted(quiet)}')
    print(f'effects: {numbers} words of {sum(len(b) for *_, b in KINDS.values())} questions changed alone, {bad} not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
