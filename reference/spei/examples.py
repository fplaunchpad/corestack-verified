"""The worked examples 21 to 26 of rule_8.md, figures of its section 5, and the bounds against known
numbers and against those of made_up.py, which come another way. Prints which agree."""
import sys
from fractions import Fraction

import made_up
from spei import answer, bounds_of_edge, bounds_of_first_part, bounds_of_ln, bounds_of_pi, bounds_of_tail, may_be_undecided, three_means

M = None
MM = 1_000
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def of(januaries, holes=(), size=None, **more):
    """`januaries` in mm. `holes` are pairs (year, month) without a number."""
    v = [0 if i % 12 else (M if januaries[i // 12] is M else januaries[i // 12] * MM) for i in range(12 * len(januaries) - 6)]
    for year, month in holes:
        v[12 * (year - 2001) + month - 1] = M
    return answer({'question': 'spei', 'v': v if size is None else [0] * size, 'first': 2001, 'from': 2001, 'to': 2005, 'least': 4, 'a': 100, 'b': 1, 'far': 800, **more})


def january(found):
    return found['one'][::12]


FIRST = 1, 2, 3, 4, 5, 3
got = of(FIRST)
FIVE = [[k, 0, 0, 5] for k in (-118, -62, 0, 62, 118)]
check_that('21 lengths', [len(got[name]) for name in ('one', 'three', 'twelve')], [60, 20, 5])
check_that('21 January', january(got), FIVE)
check_that('21 all other months', [each for i, each in enumerate(got['one']) if i % 12], [[M, 3, 0, 5]] * 55)
check_that('21 March', got['three'][::4], FIVE)
check_that('21 June to December', [each for i, each in enumerate(got['three']) if i % 4], [[M, 3, 0, 5]] * 15)
check_that('21 June at 12 months', got['twelve'], [[k, 0, 0, 4] for k in (-107, -37, 37, 107, -37)])
check_that('21 L', three_means([1, 2, 3, 4, 5]), (3, 1, 0))
SECOND = 0, 0, 1, 5, -1, 0
FOUR = {'to': 2004}
check_that('22 L', three_means([0, 0, 1, 5]), (Fraction(3, 2), Fraction(4, 3), 1))
check_that('22', january(of(SECOND, **FOUR)), [[-54, 0, 0, 4]] * 2 + [[71, 0, 0, 4], [170, 0, 0, 4], [-800, 0, 1, 4]])
check_that('22 turned', january(of([-v for v in SECOND], **FOUR)), [[54, 0, 0, 4]] * 2 + [[-71, 0, 0, 4], [-170, 0, 0, 4], [800, 0, 1, 4]])
check_that('22 far', january(of(SECOND, far=150, **FOUR))[3:], [[150, 0, 1, 4], [-150, 0, 1, 4]])
check_that('23', [january(of(those, **FOUR))[0] for those in ((0, 0, 0, 7, 0), (0, 7, 7, 7, 0), (4, 4, 4, 4, 9, 9))] + [january(of((0, 0, 1, 0), to=2003))[0]], [[M, 4, 0, 4]] * 2 + [[M, 3, 0, 4], [M, 2, 0, 3]])
check_that('23 another January', january(of((4, 4, 4, 4, 9, 9), **FOUR))[4], [M, 3, 0, 4])
got = of(FIRST, [(2002, 1)])
check_that('24 January', january(got)[:2], [[got['one'][0][0], 0, 0, 4], [M, 1, 0, 4]])
check_that('24 March', got['three'][4], [M, 1, 0, 4])
check_that('24 June', [each[:2] for each in got['twelve'][:2]], [[M, 1], [M, 2]])
check_that('24 June, three sums', got['twelve'][1], [M, 2, 0, 3])
check_that('25', [january(of(FIRST, a=1, far=far))[i] for far in (8, 1) for i in (4, 3)], [[1, 0, 0, 5]] * 4)
check_that('25 another reference', january(of(FIRST, **{'from': 2050, 'to': 2060})), [[M, 2, 0, 0]] * 5)
check_that('26', [of(FIRST, **more)['refused'] for more in ({'size': 24}, {'size': 6}, {'first': 0}, {'from': 2006}, {'least': 3}, {'b': 0}, {'far': 801})] + [of((10**6 + 1, 0))['refused']],
           ['Size', 'Size', 'Year', 'Year', 'Least', 'Scale', 'Far', 'Balance'])


# ---------------------------------------------------------------- the bounds

def near(low, high, p, text):
    """Whether the bounds are close and hold the number that `text` gives, up to its last digit."""
    digit = Fraction(1, 10**len(text.split('.')[1]))
    return high - low < 1 << 12 and Fraction(low, 1 << p) - digit <= Fraction(text) <= Fraction(high, 1 << p) + digit


P = 128
check_that('π', near(*bounds_of_pi(P), P, '3.14159265358979323846264338327950288419'), True)
check_that('ln 10', near(*bounds_of_ln(10, 1, P), P, '2.30258509299404568401799145468436420760'), True)
check_that('N(1), N(2)', [near((1 << P) - high, (1 << P) - low, P, text) for (low, high), text in ((bounds_of_tail(Fraction(1), P), '0.84134474606854294858'), (bounds_of_tail(Fraction(2), P), '0.97724986805182079279'))], [True] * 2)
low, high = bounds_of_first_part(Fraction(1, 2), P)
half_pi = bounds_of_pi(P)
check_that('t = 1/2: ln(π / 2)', bounds_of_ln(half_pi[0], 1 << P + 1, P)[0] <= high and low <= bounds_of_ln(half_pi[1], 1 << P + 1, P)[1] and high - low < 1 << 12, True)
low, high = (Fraction(v, 1 << P) for v in bounds_of_edge(Fraction(1601, 200), P))
check_that('Λ(8.005) is 35.05', round(low, 2) == round(high, 2) == Fraction(3505, 100), True)
low, high = zip(*(bounds_of_edge(Fraction(2 * k - 1, 200), 64) for k in range(-800, 802)))
check_that('neighbouring edges are 0.0159 apart or more', all(v - u >= Fraction(159, 10_000) * 2**64 for u, v in zip(high, low[1:])), True)
print('         the smallest distance is', float(min(v - u for u, v in zip(high, low[1:])) / 2**64))
for t in (Fraction(3, 4), Fraction(-3, 4), Fraction(1, 10**17), Fraction(1, 3), Fraction(999_999, 10**6), Fraction(1, 2) + Fraction(1, 10**9)):
    low, high = bounds_of_first_part(t, 160)
    check_that(f'ln(πt / sin(πt)) for t = {float(t):g} is close, and is that of made_up.py', high - low < 1 << 12 and Fraction(low, 1 << 160) - Fraction(1, 10**45) <= Fraction(made_up.first_part(t)) <= Fraction(high, 1 << 160) + Fraction(1, 10**45), True)
for e in (Fraction(1, 200), Fraction(-3, 2), Fraction(1, 3), Fraction(1601, 200), Fraction(-12), Fraction(0)):
    low, high = bounds_of_edge(e, P)
    check_that(f'Λ({e}) is close, and is that of made_up.py', high - low < 1 << 16 and Fraction(low - 1, 1 << P) <= Fraction(made_up.edge(e)) <= Fraction(high + 1, 1 << P), True)
for name, q in made_up.close_questions():
    check_that(f'reason 5 is allowed {name}', any(map(any, may_be_undecided(q).values())), name.startswith('at'))

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
