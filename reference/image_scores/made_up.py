"""Made-up questions for the scores of a season against past years, and what they reach.

    python made_up.py [SEED [COUNT [KIND]]]
    python made_up.py SEED COUNT KIND --write

Makes COUNT (default 2,000) questions of each kind (`gamma` and `deviation` for the question
`rain`, and `greenness`) and prints how often each case occurs. It ends with an error when a
case of the list occurs less than 20 times in 2,000 questions, or when an answer of
image_scores.py is not the one that is worked out here. With --write it prints instead one
line of JSON for each question, with the answer of image_scores.py. A question depends only on
the seed, its kind and its number.

For another program:

    made(kind, seed, count)                 gives (question, cases, answer)
    questions(kind, seed, count, answer)    gives (question, answer(question), cases)
    large(seed)                             gives (name, question, answer) for a few long lists

`made` and `large` use no other module: the questions, the names of their cases and the answers
come from this file alone, in another way than in image_scores.py. `answer` is any function from
a question to its answer. Without it that of image_scores.py is taken. Nothing is compared in
`questions`. A question with the case REASON_5 may also be answered with `M` and reason 5.

The gamma method is worked out with decimal numbers of many digits, and not with bounds: z is
worked out and rounded. The program stops when z is so near to a half that this could be wrong.
A part of the questions is built to be refused, for one fault or for two at once.
"""
import json
import random
import sys
from bisect import bisect_left
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, lcm
from statistics import NormalDist

M = None
B = 10**9
RAIN = 10**7
LAST = 84_005
HALF = Fraction(1, 2)
REASON_5 = 'reason 5 is allowed'


# ------------------------------------------------ the gamma and the normal distribution, in decimal numbers

DIGITS = 75
SMALL = Decimal(10)**-52                                 # where a fraction or a sum is cut


def with_digits(function):
    def inside(*arguments):
        with localcontext() as context:
            context.prec = DIGITS
            context.Emax, context.Emin = 10**15, -10**15
            return function(*arguments)
    return inside


def decimal(v):
    return Decimal(v.numerator) / Decimal(v.denominator)


def continued(first, steps):
    """first + u₁ / (v₁ + u₂ / (v₂ + ...)) for the pairs (u, v) of `steps`."""
    before, now, below_before, below = Decimal(1), first, Decimal(0), Decimal(1)
    value, same = now, 0
    for u, v in steps:
        before, now = now, v * now + u * before
        below_before, below = below, v * below + u * below_before
        last, value = value, now / below
        same = same + 1 if abs(value - last) <= SMALL * abs(value) else 0
        if same == 3:
            return value


def lower(a, y):
    """The integral of t^(a-1) e^(-t) from 0 to y, over y^a e^(-y): 1 / (a - ay/(a+1 + y/(a+2 - (a+1)y/(a+3 + 2y/(a+4 - ...)))))."""
    def steps():
        n = 1
        while True:
            yield (-(a + n // 2) * y if n % 2 else n // 2 * y), a + n
            n += 1
    return 1 / continued(a, steps())


def upper(a, y):
    """The integral from y on, over y^a e^(-y), for y above a: 1 / (y+1-a - 1(1-a)/(y+3-a - 2(2-a)/(y+5-a - ...)))."""
    def steps():
        n = 1
        while True:
            yield -n * (n - a), y + 2 * n + 1 - a
            n += 1
    return 1 / continued(y + 1 - a, steps())


@lru_cache(maxsize=None)
def nodes():
    """The tanh-sinh rule on the numbers from -1 to 1."""
    with localcontext() as context:
        context.prec = DIGITS
        found, step = [], Decimal(1) / 50
        quarter = pi() / 2
        for i in range(-225, 226):
            t = i * step
            grown = t.exp()
            sinh, cosh = quarter * (grown - 1 / grown) / 2, quarter * (grown + 1 / grown) / 2
            grown = sinh.exp()
            across = (grown + 1 / grown) / 2
            found.append(((grown - 1 / grown) / 2 / across, step * cosh / across**2))
        return found


def by_an_integral(a, s):
    """P(a, a(1 + s)) for a large a, where t = a + v√a: the integral of e^(-a(u - ln(1 + u))) / (1 + u)
    with u = v / √a, from v = -16 to s√a by the tanh-sinh rule, and from -16 to 16 by equal steps."""
    root = a.sqrt()
    end = max(Decimal(-16), min(Decimal(16), s * root))

    def curve(v):
        u = v / root
        total, power, n = Decimal(0), a * u * u, 2       # a · (u²/2 - u³/3 + ...)
        while abs(power) > SMALL:
            total += power / n
            power, n = -power * u, n + 1
        return (-total).exp() / (1 + u)

    half, middle = (end + 16) / 2, (end - 16) / 2
    below = half * sum(w * curve(middle + half * v) for v, w in nodes()) if half else Decimal(0)
    return below / (sum(curve(Decimal(i) / 3) for i in range(-48, 49)) / 3)


def gamma_part(a, y, s):
    """P(a, y). s is y/a - 1. No function Γ: the part below `far` and the part above it are the
    whole. Beyond `far` the fraction of `lower` loses digits, so there only `upper` is used."""
    if a > 20_000:
        return by_an_integral(a, s)
    if y == 0:
        return Decimal(0)
    if y > a + (280 * a).sqrt() + 140:                   # what is above is less than e^-140 of the whole
        return Decimal(1)
    far = a + a.sqrt() + 2
    part = ((y / far).ln() * a + far - y).exp() / (lower(a, far) + upper(a, far))
    return part * lower(a, y) if y <= far else 1 - part * upper(a, y)


@lru_cache(maxsize=None)
def pi():
    """By the mean of Gauss and Legendre."""
    with localcontext() as context:
        context.prec = DIGITS + 5
        a, b, t, p = Decimal(1), 1 / Decimal(2).sqrt(), Decimal(1) / 4, 1
        for _ in range(8):
            a, b, t, p = (a + b) / 2, (a * b).sqrt(), t - p * ((a - b) / 2)**2, 2 * p
        return (a + b)**2 / (4 * t)


def bell(z):
    return (-z * z / 2).exp() / (2 * pi()).sqrt()


def normal(z):
    """N(z) = 1/2 + the bell at z · z/(1 - z²/(3 + 2z²/(5 - ...))), which is `lower` for a = 1/2 and z²/2."""
    return Decimal('0.5') + (bell(z) * z * lower(Decimal('0.5'), z * z / 2) / 2 if z else 0)


@with_digits
def gamma_share(alpha, y):
    return Fraction(gamma_part(decimal(alpha), decimal(y), decimal(y / alpha - 1)))


@with_digits
def normal_share(e):
    return Fraction(normal(decimal(e)))


def shape_of(wet):
    """The logarithms are added one by one, the smallest first, with so many digits that their
    difference has DIGITS of its own."""
    mean = Fraction(sum(wet), len(wet))
    apart = max(wet) - min(wet)
    with localcontext() as context:
        context.prec = DIGITS + 2 * len(str(max(wet) // apart)) + 5
        logs = sorted(Counter(wet).items())
        g = decimal(mean).ln() - sum(n * Decimal(p).ln() for p, n in logs) / len(wet)
        return (1 + (1 + 4 * g / 3).sqrt()) / (4 * g)


@lru_cache(maxsize=4096)
def solved(x, totals):
    """α, H and the z with N(z) = H, for wet totals that are not all equal."""
    wet = [p for p in totals if p]
    alpha = shape_of(wet)
    return solve(alpha, x, wet, len(totals))


@with_digits
def solve(alpha, x, wet, n):
    dry = decimal(Fraction(n - len(wet), n))
    ratio = Fraction(x * len(wet), sum(wet))
    whole = dry + (1 - dry) * gamma_part(+alpha, alpha * decimal(ratio), decimal(ratio - 1))
    share = max(Decimal('0.000001'), min(Decimal('0.999999'), whole))
    z = Decimal(NormalDist().inv_cdf(float(share)))
    for _ in range(4 if share != Decimal('0.5') else 0):
        z -= (normal(z) - share) / bell(z)
    return Fraction(alpha), Fraction(share), Fraction(0) if share == Decimal('0.5') else Fraction(z), -1 if whole < share else 1 if whole > share else 0


# ------------------------------------------------ rain: the answers, worked out in another way

def total(q, window, places):
    """First over the days for each cell, and then over the cells."""
    d, e = window
    days = q['days'][bisect_left(places, d):bisect_left(places, e)]
    if len(days) < e - d or any(v is None for _, cells in days for v in cells):
        return None
    return sum(w * sum(cells[i] for _, cells in reversed(days)) for i, w in enumerate(q['weights']))


def largest(holds):
    """The largest whole k that holds, where every smaller one holds too."""
    low, high, step = 0, 1, 1
    while not holds(low):
        low, high, step = low - step, low, 2 * step
    while holds(high):
        low, high, step = high, high + step, 2 * step
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (middle, high) if holds(middle) else (low, middle)
    return low


def expected_rain(q):
    places = [day for day, _ in q['days']]
    x, past = total(q, q['now'], places), [total(q, window, places) for window in q['past']]
    n, w = sum(p is not None for p in past), sum(bool(p) for p in past)
    values = [*filter(None, past)] if q['method'] == 'gamma' else [p for p in past if p is not None]
    held = [reason for reason, holds in ((1, x is None), (2, None in past), (3, (w if q['method'] == 'gamma' else len(past)) < q['least']),
                                         (4, not values or min(values) == max(values))) if holds]
    way = {'x': x, 'past': past, 'held': held}
    answer = {'score': None, 'reason': held[0] if held else 0, 'there': n, 'wet': w}
    if held:
        return answer, way
    a, b = q['a'], q['b']
    if q['method'] == 'deviation':
        sum_ = sum(sorted(past))
        distance = len(past) * x - sum_                  # n · D
        parts = sum((len(past) * p - sum_)**2 for p in past)               # n² · Σ(p - m)²
        under = len(past) - (q['spread'] == 'n-1')

        def sides(k):                                    # n²·D² against e²·n²·V, both times 4a² · under
            return distance**2 * 4 * a * a * under, ((2 * k - 1) * b)**2 * parts

        def holds(k):
            left, right = sides(k)
            return distance >= 0 and left >= right if k > 0 else distance >= 0 or left <= right

        k = answer['score'] = largest(holds)
        way['tie'] = sides(k)[0] == sides(k)[1]
        nearest = min((sides(j) for j in (k, k + 1)), key=lambda s: abs(s[0] - s[1]))
        way['beside'] = not way['tie'] and abs(nearest[0] - nearest[1]) * 10**5 < nearest[1]
        way['above'] = nearest == sides(k)
        way['mean'] = distance == 0
        return answer, way
    alpha, share, z, cut = solved(x, tuple(past))
    v = z * a / b + HALF
    k = answer['score'] = v.numerator // v.denominator
    ends = [Fraction((2 * j - 1) * b, 2 * a) for j in (k, k + 1)]
    away = [abs(normal_share(e) - share) if abs(e - z) < Fraction(1, 100) else 1 for e in ends]
    if min(away) < Fraction(1, 10**35):
        sys.exit(f'too near to a half: {q}')
    way.update(alpha=alpha, share=share, cut=cut, away=min(away), above=away[0] < away[1], near=min(away) <= Fraction(1, 10**12))
    return answer, way


# ------------------------------------------------ rain: the questions

def draw(r, low, high, special=()):
    """From a range, often at an end."""
    return r.choice([low, high, *special, r.randint(low, high), r.randint(low, high)])


def scale_of_rain(r):
    a, b = r.choice([(100, 1), (100, 1), (100, 1), (1, 1), (10, 1), (1_000, 1), (100, 7), (1, 3), (B, B), (B, 10**6), (1, B), (r.randint(1, B), r.randint(10**6, B)),
                     (3_000, r.randint(3, 50))])
    return {'a': a, 'b': b}


def cells_for(r, v, days, weights):
    """The rain of `days` days and the cells with these weights, falling and the last of them 1, with the total v, or None."""
    table, left = [[0] * len(weights) for _ in range(days)], v
    for i, w in enumerate(weights):
        part = min(left // w, days * RAIN)
        if w != 1 and part and r.random() < 0.5:
            part = max(part - r.randint(0, min(3, part)), 0)
        if w == 1:
            part = left
        if part > days * RAIN:
            return None
        left -= part * w
        for day in range(days):                          # some of it on each day
            most = min(part, RAIN)
            its = most if day == days - 1 or most < part - (days - day - 1) * RAIN else r.choice([0, most, r.randint(0, most)])
            its = max(its, part - (days - day - 1) * RAIN)
            table[day][i] = its
            part -= its
    return table if not left else None


def from_totals(r, x, past, long=False, plain=False, several=0.4):
    """`weights`, `days`, `now` and `past` with these totals, in any order in time."""
    tries = 0
    while True:
        tries += 1
        weights = [1] if plain or r.random() > several else sorted(r.sample([1_000, 7, 10**7, B, 10**4], r.choice([1, 2])), reverse=True) + [1]
        if tries > 3:
            weights = [B, 10**7, 1_000, 1]
        lengths = [1] * (len(past) + 1) if len(past) > 12 or r.random() < 0.6 else [r.randint(1, 4) for _ in range(len(past) + 1)]
        if long:
            lengths[r.randrange(len(lengths))] = 366
        tables = [cells_for(r, v, n, weights) for v, n in zip([*past, x], lengths)]
        if None not in tables:
            break
        if tries > 20:
            raise ValueError('no rain has these totals')
    if len(weights) == 1:
        weights = [r.choice([1, 1, B, 5])]
    order = [*range(len(tables))]
    r.shuffle(order)
    day, days, windows = r.choice([0, 1, 20_000, LAST - sum(lengths)]), [], {}
    slack = 0 if day > 20_000 else 2
    for i in order:
        windows[i] = (day, day + lengths[i])
        days += [(day + j, list(cells)) for j, cells in enumerate(tables[i])]
        day += lengths[i]
        if slack and r.random() < 0.3:
            if r.random() < 0.5:                         # a day of no window
                days.append((day, [r.choice([M, 5, RAIN]) for _ in weights]))
            day += r.randint(1, slack)
    return {'weights': weights, 'days': days, 'now': windows.pop(len(past)), 'past': [windows[i] for i in range(len(past))]}


def years(r, n, mean=10**5, width=0.4):
    """Totals as of a place in India, in thousandths of a mm."""
    return [max(1, int(r.gammavariate(1 / width**2, mean * width**2))) for _ in range(n)]


def make_missing(r, q, windows):
    """In each of these windows a day is not there, or a cell of it is missing."""
    for d, e in windows:
        place = next(i for i, (day, _) in enumerate(q['days']) if day == r.choice([d, e - 1, r.randrange(d, e)]) or day == e - 1)
        day, cells = q['days'][place]
        if r.random() < 0.4:
            del q['days'][place]
        else:
            cells = list(cells)
            cells[r.randrange(len(cells))] = M
            q['days'][place] = (day, cells)


def by_reason(r, again, method):
    """One reason, and in most cases a later one too. The totals are small numbers."""
    wanted = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (1,), (2,), (3,), (3,), (4,), (4,)][again % 12]
    n = r.randint(3, 6)
    past = [r.randint(1, 9) * 10 for _ in range(n)]
    past[:2] = [100, 110]
    if 4 in wanted:
        past = [r.choice([10, 20])] * n
        if method == 'gamma':
            past = r.choice([past, [0, *past[1:]], [0] * n if 3 in wanted else [0, *past[1:]], [0, *past[1:]], [0, *past[1:]]])
    if wanted == (3,) and again % 2:
        past, n = past[:1], 1
    elif wanted in ((3,), (3, 4), (2, 3)) and method == 'gamma':
        past += [0] * r.choice([3, 3, 200 - n])
    least = r.choice([n + 1, n + 1, n + 2, 200]) if 3 in wanted else 2
    q = from_totals(r, r.choice([0, 5, 10]), past, several=0.8)
    make_missing(r, q, ([q['now']] if 1 in wanted else []) + (r.sample(q['past'], r.choice([1, 1, 2])) if 2 in wanted else []))
    return {**q, 'least': least}


def any_days(r):
    """Few days, and windows that overlap or are the same."""
    first = r.choice([0, 9_000, LAST - 40])
    days = [first + i for i in range(40) if r.random() < 0.995]
    count = r.choice([1, 1, 2, 3])
    weights = [r.choice([1, 1, 3, B]) for _ in range(count)]
    table = [(day, [r.choice([0, 0, 0, 1, 40, r.randint(0, 5_000), RAIN]) for _ in weights]) for day in days]
    windows = [(d, d + r.randint(1, 6)) for d in (first + r.randint(0, 34) for _ in range(r.randint(2, 9)))]
    windows += r.sample(windows, r.choice([0, 1, 1]))
    return {'weights': weights, 'days': table, 'now': r.choice([r.choice(windows), windows[0], (first + 3, first + 9)]), 'past': windows, 'least': 2}


@lru_cache(maxsize=None)
def beside_the_cuts():
    """Past totals with the x where H comes to 0.000001, and to 0.999999, and the x one below."""
    found = []
    for past in ((4_000_000, 5_000_000, 6_500_000), (3_000_000, 3_100_000, 5_000_000, 5_000_000), (2_000_000, 4_000_000, 4_400_000)):
        for passed in (lambda cut: cut >= 0, lambda cut: cut > 0):
            low, high = 0, 60 * RAIN
            while high - low > 1:
                middle = (low + high) // 2
                low, high = (low, middle) if passed(solved(middle, past)[3]) else (middle, high)
            found += [(low, past), (high, past)]
    return found


@lru_cache(maxsize=None)
def near_shape_1():
    """Two totals (500,000, p) with a shape on each side of 1."""
    low, high = 5 * 10**5, 10**7
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (middle, high) if shape_of((5 * 10**5, middle)) > 1 else (low, middle)
    return low


def near_a_half(r, z, how):
    """a and b with an e so near to z that |N(e) - H| is in the class `how`: 0 below 10^-12, 1 up to 10^-11, 2 up to 10^-9."""
    low, high = ((0, 1e-12), (1e-12, 1e-11), (1e-11, 1e-9))[how]
    slope = NormalDist().pdf(float(z))
    for _ in range(400):
        odd = r.choice([1, 1, 3, 7, 2 * r.randint(0, 400) + 1])
        target = 2 * abs(z) / odd                        # b / a
        if target < Fraction(1, 1_000) or target > 1_000:
            continue
        top = min(B, int(B / target))
        a = r.randint(1, max(1, min(top, int(10**r.uniform(3, 9)))))
        part = target.limit_denominator(a)
        size = r.randint(1, max(1, min(top // max(1, part.denominator), 3)))
        a, b = part.denominator * size, part.numerator * size
        if not (1 <= a <= B and 1 <= b <= B and a <= 1_000 * b):
            continue
        if low < float(abs(Fraction(odd * b, 2 * a) - abs(z))) * slope < high:
            return {'a': a, 'b': b}
    return scale_of_rain(r)


GAMMA_DECK = 'dry reason near shape<1 near0 shape1 reason shape10000 cut huge near0 ends near any reason long reason scale cut reason near shape10000 near0 huge shape1 shape10000'.split()


def make_gamma(r, turn):
    case, again = GAMMA_DECK[turn % len(GAMMA_DECK)], turn // len(GAMMA_DECK)
    more = scale_of_rain(r)
    past = years(r, r.choice([3, 5, 10, 20, 30, 43]), width=r.choice([0.2, 0.3, 0.4, 0.6]))
    x = r.choice([*years(r, 3, width=0.5), r.choice(past), 1])
    least = r.choice([2, 3, 3, len(past)])
    if case == 'reason':
        q = by_reason(r, again, 'gamma')
        return finish(r, 'gamma', q, more)
    if case == 'any':
        return finish(r, 'gamma', any_days(r), more)
    if case in ('dry', 'near0'):
        past = past[:r.choice([3, 5, 10, 20])]
        least = r.choice([2, 3, len(past)])
        past += [0] * r.choice([1, 2, 3, len(past), 4 * len(past)])
        r.shuffle(past)
    if case == 'near0' or case == 'dry' and again % 3 == 0 or case == 'nodry0':
        x = 0
    if case == 'shape<1':
        past = r.choice([[1, r.randint(20, RAIN), r.randint(20, RAIN)], [1] * r.randint(5, 40) + [RAIN], [r.randint(1, 5), r.randint(100, 900), 50_000], [1, 10**15, 10**12]])
        x = r.choice([0, 0, 0, 1, 2, 500, 10**5, max(past), 3 * sum(past) // len(past)])
        past += [0] * r.choice([0, 0, 1, 4])
    if case == 'shape1':
        p = near_shape_1() + r.choice([0, 1, r.randint(-200_000, 0), r.randint(1, 200_000), r.randint(-4 * 10**6, -500_000)])
        past, x = [5 * 10**5, p], r.choice([r.randint(1, 10**7), r.randint(1, 10**7), 5 * 10**5, 0])
        least = 2
    if case == 'shape10000':
        d = r.choice([49_990, 49_990, 50_010, 50_010, r.randint(500, 47_000), r.randint(48_000, 49_990), r.randint(50_010, 52_000), r.randint(500, 47_000), r.randint(500, 47_000), r.randint(60_000, 400_000)])      # the shape is about (m / d)²
        past, x = [5 * 10**6 - d, 5 * 10**6 + d], r.choice([0, *[5 * 10**6 + r.randint(-3 * d, 3 * d)] * 4])
        least = 2
    if case == 'huge':
        middle = r.choice([RAIN - 50, RAIN - 50, 10**14, 3 * 10**15])
        width = r.choice([1, 2, 50, isqrt(middle) // 50])
        past = [middle + r.randint(-width, width) for _ in range(r.randint(2, 6))] + [middle, middle + 1]
        mean = sum(past) // len(past)
        x = max(1, mean + r.choice([0, 1, -1, r.randint(-3 * width, 3 * width), r.randint(-3 * width, 3 * width), -mean // 2, mean]))
        past += [0] * r.choice([0, 0, 1, 2])
        x = r.choice([x, x, x, 0]) if 0 in past else x
    if case == 'cut':
        x, past = r.choice(beside_the_cuts())
        x, past = (x, past) if again % 5 else (r.choice([0, 1, RAIN]), [10, 20, 30])
        least = 3
    if case == 'ends':
        n = r.choice([200, 200, 1, 1, 2])
        past = years(r, n) if n > 1 else [5]
        least = r.choice([n, 200, 2]) if n > 1 else 2
        q = from_totals(r, x, past, plain=True)
        return finish(r, 'gamma', {**q, 'least': max(2, least)}, more)
    wet = sum(p > 0 for p in past)
    least = r.choice([2, wet, min(3, wet)]) if wet > 1 else 2
    if case in ('near', 'near0') and len({p for p in past if p}) > 1:
        z = solved(x, tuple(past))[2]
        if z:
            more = near_a_half(r, z, r.randrange(3))
    if case == 'scale':
        more = r.choice([{'a': 1_000 * b, 'b': b} for b in (1, 7, 10**6)] + [{'a': 1, 'b': B}, {'a': B, 'b': B}])
    return finish(r, 'gamma', {**from_totals(r, x, past, long=case == 'long'), 'least': least}, more)


DEVIATION_DECK = 'plain reason half half beside mean reason ends any long scale large small half reason reason'.split()


def make_deviation(r, turn):
    case, again = DEVIATION_DECK[turn % len(DEVIATION_DECK)], turn // len(DEVIATION_DECK)
    more = scale_of_rain(r)
    past = years(r, r.choice([2, 3, 5, 10, 30, 43]))
    x, spread = r.choice([*years(r, 2, width=0.5), 0]), r.choice(['n', 'n-1'])
    if case == 'reason':
        return finish(r, 'deviation', by_reason(r, again, 'deviation'), more)
    if case == 'any':
        return finish(r, 'deviation', any_days(r), more)
    if case in ('half', 'beside'):                       # √V is s
        s = r.choice([1, 2, 5, 40]) * r.choice([1, 20_000]) if case == 'half' else r.choice([10**12, 2 * 10**13])
        m = r.choice([5, 6, 9]) * s
        past = r.choice([[m - s, m + s] * r.randint(1, 4), [m + p * s // 2 for p in (-3, -1, -1, -1, 0, 0, 2, 4)] if s % 2 == 0 else [m - s, m + s]])
        if spread == 'n-1':
            past = [m - s, m, m + s]
        a, b = more['a'], more['b'] = r.choice([(1, 1), (1, 1), (2, 1), (5, 1), (7, 7), (1, 2), (B // 2, B // 2)])
        v = m + Fraction(s * r.choice([-7, -3, -1, 1, 3, 5]) * b, 2 * a)
        if v.denominator > 1:                            # all numbers times this
            past, v = [p * v.denominator for p in past], v * v.denominator
        x = int(v) + (r.choice([-1, 1]) if case == 'beside' else 0)
        x = max(x, 0)
    if case == 'mean':
        x = sum(past[:-1])
        past = [x + p for p in (-3, 3, *r.choice([(), (0,), (-1, 1)]))] if x > 3 else [0, 4]
        x = sum(past) // len(past)
    if case == 'ends':
        n = r.choice([200, 200, 1, 1, 2])
        past = years(r, n)
        return finish(r, 'deviation', {**from_totals(r, x, past, plain=True), 'least': max(2, r.choice([n, 200, 2]))}, more, spread)
    if case == 'scale':
        more = r.choice([{'a': 1_000 * b, 'b': b} for b in (1, 7, 10**6)] + [{'a': 1, 'b': B}, {'a': B, 'b': B}])
    if case == 'large':
        middle = r.choice([10**14, 3 * 10**15])
        past = [middle, middle + 1, middle + r.randint(0, 5)]
        x = r.choice([0, 1, 3 * middle, middle + 1])
    if case == 'small':
        past, x = [r.randint(0, 3) for _ in range(r.randint(2, 6))], r.randint(0, 4)
    q = from_totals(r, x, past, long=case == 'long')
    return finish(r, 'deviation', {**q, 'least': r.choice([2, len(past), min(3, len(past))])}, more, spread)


def finish(r, method, q, scale, spread=None):
    q['least'] = max(2, q['least'])
    return {'weights': q['weights'], 'days': q['days'], 'now': q['now'], 'past': q['past'], 'method': method, 'least': q['least'],
            'spread': spread or r.choice(['n', 'n-1']), **scale}


def both_ends(name, low, high):
    return [f'{name} is {low:,}', f'{name} is {high:,}']


def ends(tags, name, v, low, high):
    for end in (low, high):
        if v == end:
            tags.add(f'{name} is {end:,}')


def look_at_rain(tags, q, found, way):
    windows = [q['now'], *q['past']]
    ends(tags, 'a', q['a'], 1, B)
    ends(tags, 'b', q['b'], 1, B)
    ends(tags, 'least', q['least'], 2, 200)
    ends(tags, 'past windows', len(q['past']), 1, 200)
    if q['a'] == 1_000 * q['b']:
        tags.add('a is 1,000 · b')
    if len(q['past']) == 2:
        tags.add('past windows is 2')
    for w in q['weights']:
        ends(tags, 'a weight', w, 1, B)
    if not q['days']:
        tags.add('no day of rain')
    tags.add('one cell' if len(q['weights']) == 1 else 'several cells')
    for (d, e), name in zip(windows, ['now', *['past'] * len(q['past'])]):
        for v, end, what in ((d, 0, 'begins on day 0'), (e, LAST, 'ends at day 84,005'), (e - d, 1, 'has 1 day'), (e - d, 366, 'has 366 days')):
            if v == end:
                tags.add(f'a window {what}')
        if e - d > 1:
            tags.add('a window has several days')
    if len(set(q['past'])) < len(q['past']):
        tags.add('the same past window twice')
    if q['now'] in q['past']:
        tags.add('`now` is also a past window')
    if any(d < f < e for d, e in set(windows) for f, _ in windows):
        tags.add('two windows overlap')
    if any(d2 < d1 for (d1, _), (d2, _) in zip(q['past'], q['past'][1:])):
        tags.add('the past windows are not in the order of time')
    if q['now'][0] < max(d for d, _ in q['past']):
        tags.add('`now` is before a past window')
    covered = {day for d, e in set(windows) for day in range(d, e)}
    outside = [cells for day, cells in q['days'] if day not in covered]
    if outside:
        tags.add('a day outside all windows')
        if any(None in cells for cells in outside):
            tags.add('`M` on a day outside all windows')
    if any(v == RAIN for _, cells in q['days'] for v in cells):
        tags.add('the rain is 10,000,000')
    for one, two in combinations(way['held'], 2):
        tags.add(f'reasons {one} and {two} both hold')
    tags.add(f'reason {found["reason"]}')
    if found['reason'] in (1, 2):
        table = dict(q['days'])
        for name, some in (('now', windows[:1]), ('a past window', windows[1:])):
            its = [table.get(day) for d, e in some for day in range(d, e)]
            if None in its:
                tags.add(f'a day of {name} is not there')
            if any(cells and None in cells and any(v is not None for v in cells) for cells in its):
                tags.add(f'one cell of several is missing in {name}')
            if any(cells and None in cells for cells in its):
                tags.add(f'`M` in {name}')
    x, past, w = way['x'], way['past'], found['wet']
    count = w if q['method'] == 'gamma' else len(past)
    if found['reason'] == 3 and count == q['least'] - 1:
        tags.add('one too few for `least`')
    if found['reason'] in (0, 4) and count == q['least']:
        tags.add('just enough for `least`')
    if found['reason'] == 3 and q['method'] == 'gamma' and len(past) >= q['least']:
        tags.add('enough past windows, but too few are wet')
    if found['reason'] == 4 and q['method'] == 'gamma' and len(set(past)) > 1:
        tags.add('all wet totals are equal, and one is dry')
    if found['reason']:
        return
    score = found['score']
    tags.add('the score is ' + ('below 0' if score < 0 else '0' if score == 0 else 'above 0'))
    tags.add('x is 0' if x == 0 else 'x is above 0')
    tags.add('a past total is 0' if 0 in past else 'no past total is 0')
    tags.add(f'`spread` is `{q["spread"]}`')
    if x in past:
        tags.add('x is a past total')
    if q['method'] == 'deviation':
        if way['mean']:
            tags.add('x is the mean')
        if way['tie']:
            tags.add('a half ' + ('above' if score > 0 else 'below') + f' 0 goes up, `{q["spread"]}`')
        if way['beside']:
            tags.add('beside a half, ' + ('above it' if way['above'] else 'below it'))
        if abs(score) > 10**9:
            tags.add('the score is beyond 10^9')
        return
    alpha, share, away = way['alpha'], way['share'], way['away']
    tags.add('H is ' + ('cut to 0.000001' if way['cut'] < 0 else 'cut to 0.999999' if way['cut'] > 0 else 'not cut'))
    if not way['cut'] and min(share, 1 - share) < Fraction(1_001, 10**9):
        tags.add('H is just not cut')
    if x == 0:
        tags.add('x is 0, and ' + ('a past total is 0' if 0 in past else 'none of the past is'))
        if share == HALF:
            tags.add('H is 1/2')
    elif 0 in past:
        tags.add('x is above 0, and a past total is 0')
    for low, high in combinations_of_shapes():
        if low < alpha < high:
            tags.add(f'the shape is from {low:,} to {high:,}')
            if x == 0:
                tags.add('x is 0, with a shape beyond 1 or 10,000' if high == 1 or low >= 10_000 else 'x is 0, with a usual shape')
    unusual = x > 0 and not 1 < alpha < 10_000
    if way['near']:
        tags.add('nearer than 10^-12 to a half' + (', with x = 0' if x == 0 else ''))
        if not unusual:
            tags.add('reason 5 is allowed only for a half that is near')
    elif away < Fraction(1, 10**11):
        tags.add('from 10^-12 to 10^-11 beside a half' + (', with x = 0' if x == 0 else ''))
    elif away < Fraction(1, 10**9):
        tags.add('from 10^-11 to 10^-9 beside a half')
    if away < Fraction(1, 10**9):
        tags.add('nearer than 10^-9 to a half, ' + ('above' if way['above'] else 'below') + ' it')
    if unusual or way['near']:
        tags.add(REASON_5)


SHAPES = (Fraction(0), Fraction(9, 10), 1, Fraction(11, 10), Fraction(5, 2), 15, 100, 9_000, 10_000, 11_000, 10**9, 10**20, 10**40)


def combinations_of_shapes():
    return zip(SHAPES, SHAPES[1:])


RAIN_CASES = [
    *both_ends('a', 1, B), *both_ends('b', 1, B), 'a is 1,000 · b', *both_ends('least', 2, 200), *both_ends('past windows', 1, 200), 'past windows is 2', *both_ends('a weight', 1, B),
    'one cell', 'several cells', *[f'a window {what}' for what in ('begins on day 0', 'ends at day 84,005', 'has 1 day', 'has 366 days', 'has several days')],
    'the same past window twice', '`now` is also a past window', 'two windows overlap', 'the past windows are not in the order of time', '`now` is before a past window',
    'a day outside all windows', '`M` on a day outside all windows', 'the rain is 10,000,000', *[f'reasons {i} and {j} both hold' for i, j in combinations((1, 2, 3, 4), 2)],
    *[f'reason {n}' for n in range(5)], *[f'{what} {name}' for name in ('now', 'a past window') for what in ('one cell of several is missing in', '`M` in')],
    'a day of now is not there', 'a day of a past window is not there', 'one too few for `least`', 'just enough for `least`', 'the score is below 0', 'the score is 0',
    'the score is above 0', 'x is 0', 'x is above 0', 'a past total is 0', 'no past total is 0', '`spread` is `n`', '`spread` is `n-1`', 'x is a past total']
GAMMA_CASES = [
    *RAIN_CASES, 'enough past windows, but too few are wet', 'all wet totals are equal, and one is dry', 'H is cut to 0.000001', 'H is cut to 0.999999', 'H is not cut', 'H is just not cut',
    'x is 0, and a past total is 0', 'x is 0, and none of the past is', 'x is above 0, and a past total is 0', 'H is 1/2', *[f'the shape is from {i:,} to {j:,}' for i, j in combinations_of_shapes()],
    'x is 0, with a shape beyond 1 or 10,000', 'x is 0, with a usual shape', 'nearer than 10^-12 to a half', 'nearer than 10^-12 to a half, with x = 0',
    'reason 5 is allowed only for a half that is near', 'from 10^-12 to 10^-11 beside a half', 'from 10^-12 to 10^-11 beside a half, with x = 0', 'from 10^-11 to 10^-9 beside a half',
    'nearer than 10^-9 to a half, above it', 'nearer than 10^-9 to a half, below it', REASON_5]
DEVIATION_CASES = [
    *RAIN_CASES, 'x is the mean', *[f'a half {side} 0 goes up, `{spread}`' for side in ('above', 'below') for spread in ('n', 'n-1')], 'beside a half, above it', 'beside a half, below it',
    'the score is beyond 10^9']


# ------------------------------------------------ greenness: the answers, worked out in another way

CHOICES = {
    'third': ('shortwave', 'green'), 'zero': ('none', 'zero'), 'clouds': ('last', 'never', 'all'), 'figure': ('largest', 'mean'), 'past_clouds': ('count', 'leave'),
    'flat': ('none', 'zero'), 'one': ('other', 'none'), 'gone': ('leave', 'zero'), 'round': ('down', 'nearest')}


def index_of(q, u, v):
    """(top, under) with under above 0, or None."""
    if u is None or v is None or not (q['lo'] <= u <= q['hi'] and q['lo'] <= v <= q['hi']):
        return None
    if u == -v:
        return (0, 1) if q['zero'] == 'zero' else None
    return (u - v, u + v) if u > -v else (v - u, -v - u)


def is_clear(quality):
    digits = 'M' if quality is None else format(quality, '016b')[::-1]
    return digits[:2] in ('00', '11') and digits[2] + digits[10] == '00'


def look_at_window(q, pixel, window, second):
    """The value of a window for one index, whether it is cloudy, and notes for the cases."""
    d, e = window
    clear, dull, notes = [], [], set()
    for f, (red, near, other, quality) in zip(q['images'], pixel):
        common = min(e, f + 8) - max(d, f)               # days of the image that are days of the window
        if q['inside'] == 'start':
            belongs = d <= f < e
            notes |= {name for v, name in ((d, 'with `start`, on the first day'), (e - 1, 'with `start`, on the last day'), (d - 1, 'with `start`, one day too early'),
                                           (e, 'with `start`, one day too late')) if f == v}
        else:
            belongs = common >= q['inside']
            if common in (q['inside'], q['inside'] - 1) and common > 0:
                notes.add(('just enough' if belongs else 'one too few') + ' days inside, ' + ('the window is short' if f <= d and e <= f + 8 and e - d < 8 else 'early' if f < d else 'late' if f + 8 > e else 'all of it'))
        if not belongs:
            continue
        pair = (near, red) if not second else (other, near) if q['third'] == 'green' else (near, other)
        v = index_of(q, *pair)
        notes.add('an image without a value' if v is None else 'a clear image' if is_clear(quality) else 'an image that is not clear')
        if v:
            (clear if is_clear(quality) else dull).append(v)
    if q['clouds'] == 'all':
        clear, dull = clear + dull, []
    if clear and dull:
        notes.add('clear and other images in one window')
    taken, cloudy = (clear, False) if clear else (dull, True) if q['clouds'] == 'last' and dull else ([], False)
    if not taken:
        return None, False, notes
    if len(taken) > 1:
        notes.add(f'several images are taken, `{q["figure"]}`')
    if q['figure'] == 'largest':
        best = taken[-1]
        for v in taken:
            best = v if v[0] * best[1] > best[0] * v[1] else best
        return Fraction(*best), cloudy, notes
    common = lcm(*(under for _, under in taken))
    return Fraction(sum(top * (common // under) for top, under in taken), common * len(taken)), cloudy, notes


def expected_greenness(q):
    kept, notes = [], set()
    for w, pixel in zip(q['weights'], q['pixels']):
        both, clouds = [], []
        for second in (False, True):
            seen = [look_at_window(q, pixel, window, second) for window in q['windows']]
            notes |= {('the season: ' if i == len(seen) - 1 else 'a past window: ') + note for i, each in enumerate(seen) for note in each[2]}
            season, season_cloudy, _ = seen[-1]
            known = sorted(v for v, cloudy, _ in seen if v is not None and (q['past_clouds'] == 'count' or not cloudy))
            clouds.append(season_cloudy)
            if any(cloudy for _, cloudy, _ in seen[:-1]):
                notes.add(f'a past window is cloudy, `{q["past_clouds"]}`')
            if season is None:
                notes.add('the season has no value')
                both.append(None)
                continue
            if season_cloudy:
                notes.add(f'the season is cloudy, `{q["past_clouds"]}`')
            if len(known) == q['least'] - 1:
                notes.add('one value too few for `least`')
            if len(known) < q['least']:
                both.append(None)
                continue
            if len(known) == q['least']:
                notes.add('just enough values for `least`')
            if known[0] == known[-1]:
                notes.add(f'the range is one number, `{q["flat"]}`')
                if season != known[0]:
                    notes.add('the range is one number, and the season another')
                if len(known) > 1:
                    notes.add('several values, all equal')
                both.append(0 if q['flat'] == 'zero' else None)
                continue
            notes |= {name for holds, name in ((season < known[0], 'below 0, cut'), (season > known[-1], 'above 1, cut'), (season == known[0], 'the season is the smallest'),
                                               (season == known[-1], 'the season is the largest'), (known[0] < season < known[-1], 'the season is between')) if holds}
            both.append(0 if season <= known[0] else 1 if season >= known[-1] else 1 - (known[-1] - season) / (known[-1] - known[0]))
        there = [v for v in both if v is not None]
        if len(there) == 1:
            notes.add(f'only the {"first" if both[0] is not None else "second"} index has a condition, `{q["one"]}`')
        if len(there) == 2:
            notes.add('the conditions are ' + ('equal' if there[0] == there[1] else 'not equal, the first smaller' if there[0] < there[1] else 'not equal, the second smaller'))
        if not there or None in both and q['one'] == 'none':
            notes.add('a pixel has no condition')
            continue
        if True in clouds:
            notes.add('cloudy for ' + ('both indices' if all(clouds) else 'one index alone'))
            if any(c and v is None for c, v in zip(clouds, both)) and not any(c and v is not None for c, v in zip(clouds, both)):
                notes.add('cloudy for an index alone that has no condition')
        kept.append((w, Fraction(sorted(there)[0]), True in clouds))
    if not kept:
        return {'vci': None, 'reason': 1, 'weight': 0, 'cloudy': 0}, {'notes': notes}
    common = lcm(*(v.denominator for _, v, _ in kept))
    top = 100 * q['a'] * sum(w * v.numerator * (common // v.denominator) for w, v, _ in reversed(kept))
    weight = sum(w for w, _, _ in kept)
    under = q['b'] * common * (weight if q['gone'] == 'leave' else sum(q['weights']))
    vci = top // under if q['round'] == 'down' else (2 * top + under) // (2 * under)
    if len(kept) < len(q['weights']):
        notes.add(f'a pixel is gone and another is not, `{q["gone"]}`')
    if 2 * top % under == 0 and top % under:
        notes.add(f'the answer is a half, `{q["round"]}`')
    return {'vci': vci, 'reason': 0, 'weight': weight, 'cloudy': sum(w for w, _, cloudy in kept if cloudy)}, {'notes': notes}


# ------------------------------------------------ greenness: the questions

PAIRS = [(2, 3), (2, 3), (3, 7), (3, 7), (1, 4), (1, 4), (5, 5), (4_000, 16_000), (300, 2_900), (7, 3)]
ODD_PAIRS = [(0, 0), (M, 3), (2, M), (-1, 3), (4_001, 16_001), (-3, 3), (3, -3), (-5, 2), (-5, 2), (32_767, 32_767), (-32_768, 32_767), (32_767, -32_768), (-3, 3), (3, -3), (0, 5), (5, 0), (-28_672, -28_672)]
DULL = (1, 2, 4, 1_024, 65_535, M, 7, 1_027)
BRIGHT = (0, 3, 8, 11, 64_504, 65_535 - 1_028, 0, 0)


def some_image(r, odd, dull):
    red, near = r.choice(ODD_PAIRS if r.random() < odd else PAIRS)
    third = r.choice([red, red, r.choice([0, 1, 2, 3, 7, 9]), M, 16_000, 16_001, 32_767, -32_768] if r.random() < 0.3 + odd else [red, red, 1, 2, 3, 6])
    return red, near, third, r.choice(DULL if r.random() < dull else BRIGHT)


GREEN_DECK = 'cloudy leave odd edges flat half gone edges leave ends odd long edges leave half ends edges long leave edges leave gone half edges half leave edges gone long'.split()


def make_greenness(r, turn):
    case, again = GREEN_DECK[turn % len(GREEN_DECK)], turn // len(GREEN_DECK)
    q = {name: r.choice(words) for name, words in CHOICES.items()}
    odd = {'plain': 0.02, 'odd': 0.5, 'ends': 0.4, 'gone': 0.3}.get(case, 0.05)
    dull = {'cloudy': 0.6, 'leave': 0.2, 'odd': 0.3}.get(case, 0.05)
    count = r.choice([1, 1, 2, 3])
    number = r.choice([1, 2, 3, 3, 4, 5, 6])
    first = r.choice([0, 0, 10_000, LAST - 8 * number])
    windows = [(first + 8 * i, first + 8 * i + 8) for i in range(number)]
    images = [d + r.choice([0, 0, 0, 0, 1, -1] if case != 'edges' else [0, 3, 4, -4, 5]) for d, _ in windows]
    inside = r.choice([4, 4, 'start', r.randint(1, 7)])
    lo, hi = r.choice([(0, 16_000), (0, 16_000), (-32_768, 32_767), (0, 32_767), (-28_671, 32_767)])
    least = r.choice([1, 1, 2, 2, number, 3])
    a, b = r.choice([(100, 1), (100, 1), (1, 1), (10, 7), (1, 40), (1, 200), (B, 1), (1, B), (r.randint(1, B), r.randint(1, B))])
    weights = [r.choice([1, 1, 3, 2, B]) for _ in range(count)]
    if case in ('cloudy', 'leave'):                      # two images in a window
        number = max(3, number) if case == 'leave' else number
        first = min(first, LAST - 100)
        windows = [(first + 16 * i, first + 16 * i + 16) for i in range(number)]
        if windows[-1][1] > LAST:
            windows = [(8 * i, 8 * i + 16) for i in range(number)]
        images = [d + k for d, _ in windows for k in (0, 8) if r.random() < 0.85]
        if case == 'leave':
            q['clouds'], q['past_clouds'] = 'last', r.choice(['leave', 'leave', 'leave', 'count'])
            least = r.choice([1, 1, 2])
            lo, hi = 0, r.choice([16_000, 32_767])
    if case == 'edges':
        inside = r.choice(['start', 'start', 'start', *range(1, 9)])
        start = r.choice([100, 5_000])
        windows = [(start + 40 * i, start + 40 * i + r.choice([24, 28, 29, 6, 1])) for i in range(r.choice([1, 2, 3]))]
        need = 1 if inside == 'start' else inside
        images = []
        for d, e in windows:
            if inside == 'start':
                images += [r.choice([d - 1, d]), r.choice([e - 1, e])]
                continue
            images += [r.choice([d - 8 + need, d - 9 + need] * 2 + [d - 1, d]), r.choice([e - need, e - need + 1] * 2 + [e - 1, e])]
        if r.random() < 0.34:                            # windows shorter than an image
            inside = r.choice([1, 2, 5, 7, 8])
            windows = [(start + 40 * i, start + 40 * i + max(1, inside - r.choice([0, 1]))) for i in range(r.choice([1, 2, 3]))]
            images = [d - r.randint(0, 8 - (e - d)) for d, e in windows]
        q['flat'], least = r.choice(['zero', 'none']), r.choice([1, 2])
    if case == 'ends':
        lo, hi = r.choice([(-32_768, 32_767), (-32_768, -32_768), (32_767, 32_767), (32_767, 32_767), (32_767, 32_767), (32_767, 32_767), (-32_768, -32_768), (-32_768, -32_768), (-32_768, -32_768), (5, 5), (4_000, 16_000)])
        first = r.choice([0, LAST - 366])
        windows = [r.choice([(first, first + 366), (first, first + 1), (LAST - 8, LAST), (first + 5, first + 40)]) for _ in range(number)]
        images = [r.choice([first, 0]), first + 7, first + 20, *r.choice([(), (LAST - 1,), (LAST - 8, LAST - 1)])]
        q['clouds'] = r.choice(['last', 'all'])
        weights = [r.choice([1, B]) for _ in range(count)]
    if case == 'long':                                   # many windows, some the same
        number = r.choice([200, 200, 200, 30]) if again % 5 < 3 else 0
        if number:
            windows = [r.choice([(8 * i, 8 * i + 8) for i in range(12)]) for _ in range(number)]
            images, count = [8 * i for i in range(12)], 1
            least = r.choice([1, 200, 200, number])
        else:
            images = r.choice([[], [], images[:1]])
        weights = weights[:count]
    images = sorted({f for f in images if 0 <= f < LAST})
    if r.random() < 0.3:
        past = windows[:-1]
        r.shuffle(past)
        windows = past + windows[-1:]
    pixels = [[some_image(r, odd, dull) for _ in images] for _ in range(count)]
    if case == 'flat':
        same = [some_image(r, 0, 0)[:3] for _ in pixels]
        pixels = [[(*its, r.choice([0, 0, 0, 1])) for _ in images] for its in same]
        if r.random() < 0.7 and images:                  # a cloudy season beside a range of one number
            for i, pixel in enumerate(pixels):
                pixel[-1] = (*r.choice(PAIRS), 6, 1)
            q['past_clouds'], q['clouds'] = 'leave', 'last'
    if case == 'half':                                   # a condition of 0, 1/2 or 1
        windows, images = [(0, 8), (8, 16), (16, 24)], [0, 8, 16]
        pixels = [[(*r.choice([(2, 3), (3, 7), (1, 4)]), 0) for _ in images] for _ in weights]
        pixels = [[(red, near, red, 0) for red, near, _ in pixel] for pixel in pixels]
        a, b = r.choice([(1, 100), (1, 4), (1, 20), (3, 100), (1, 100)])
        q['round'] = CHOICES['round'][again % 2]
        weights, least = [1] * count, 2
        if r.random() < 0.8:
            pixels[0] = [(*its, its[0], 0) for its in r.choice([[(2, 3), (1, 4), (3, 7)], [(1, 4), (2, 3), (3, 7)]])]
    if case == 'leave' and images:                       # `season` are the images that can be taken for it
        season = [i for i, f in enumerate(images) if f + 7 >= windows[-1][0] and f < windows[-1][1]]
        how = r.choice(['dull', 'dull', 'one index', 'one index', 'one index alone', 'one index alone', 'one index alone', 'any'])
        for pixel in pixels[:r.choice([1, 3])]:
            if how != 'any':
                for i in season:                         # a cloudy season
                    red, near = r.choice([(1, 9), (1, 9), (9, 1), (9, 1), (9, 1), (9, 1)])
                    pixel[i] = (red, near, red, 1)
            if how in ('one index', 'one index alone') and season:
                pixel[season[0]] = (*r.choice([(2, 3), (3, 7)]), M, 0)
            if how == 'one index alone':                 # no past value for the second index
                pixel[:] = [each if i in season else (*each[:2], M, each[3]) for i, each in enumerate(pixel)]
    if case == 'gone':                                   # a pixel without a value for both indices, or for the first alone
        gone = r.randrange(count)
        both = count > 1 and r.random() < 0.5
        pixels[gone] = [(M, near, M if both else third, quality) for _, near, third, quality in pixels[gone]]
    return {'weights': weights, 'images': images, 'pixels': pixels, 'windows': windows, 'inside': inside, 'lo': lo, 'hi': hi, 'least': least, **q, 'a': a, 'b': b}


def look_at_greenness(tags, q, found, way):
    tags |= way['notes']
    tags.add(f'reason {found["reason"]}')
    tags.add('no image' if not q['images'] else 'one image' if len(q['images']) == 1 else 'several images')
    tags.add('one pixel' if len(q['weights']) == 1 else 'several pixels')
    tags.add(f'`inside` is {q["inside"]}')
    for name in CHOICES:
        tags.add(f'`{name}` is `{q[name]}`' + (', reason 0' if found['reason'] == 0 else ', reason 1'))
    ends(tags, 'a', q['a'], 1, B)
    ends(tags, 'b', q['b'], 1, B)
    ends(tags, 'least', q['least'], 1, 200)
    ends(tags, 'windows', len(q['windows']), 1, 200)
    ends(tags, 'lo', q['lo'], -32_768, 32_767)
    ends(tags, 'hi', q['hi'], -32_768, 32_767)
    if q['lo'] == q['hi']:
        tags.add('lo is hi')
    for w in q['weights']:
        ends(tags, 'a weight', w, 1, B)
    for d, e in q['windows']:
        for v, end, what in ((d, 0, 'begins on day 0'), (e, LAST, 'ends at day 84,005'), (e - d, 1, 'has 1 day'), (e - d, 366, 'has 366 days')):
            if v == end:
                tags.add(f'a window {what}')
    if q['images']:
        ends(tags, 'the day of an image', q['images'][0], 0, LAST - 1)
        ends(tags, 'the day of an image', q['images'][-1], 0, LAST - 1)
        if any(g - f < 8 for f, g in zip(q['images'], q['images'][1:])):
            tags.add('two images have a day in common')
    if len(set(q['windows'])) < len(q['windows']):
        tags.add('the same window twice')
    if q['windows'][-1] in q['windows'][:-1]:
        tags.add('the season is also a past window')
    if q['windows'][-1][0] < max(d for d, _ in q['windows']):
        tags.add('the season is before a past window')
    for pixel in q['pixels']:
        for red, near, other, quality in pixel:
            tags.add('an image is ' + ('clear' if is_clear(quality) else 'not clear'))
            for one in range(16):
                if quality == 1 << one:
                    tags.add(f'digit {one} alone is 1' if one in (0, 1, 2, 10) else 'another digit alone is 1')
            if quality is None:
                tags.add('the quality is `M`')
            ends(tags, 'the quality', quality, 0, 65_535)
            if quality is not None and quality & 3 == 3 and is_clear(quality):
                tags.add('clear, with the digits 0 and 1 both 1')
            if quality is not None and is_clear(quality) and quality > 3:
                tags.add('clear, with another digit')
            for v, name in ((red, 'red'), (near, 'near infrared'), (other, 'the third band')):
                ends(tags, name, v, -32_768, 32_767)
                if v is None:
                    tags.add(f'{name} is `M`')
                else:
                    for end, beyond, what in ((q['lo'], -1, 'lo'), (q['hi'], 1, 'hi')):
                        if v == end:
                            tags.add(f'{name} is at {what}')
                        if (v - end) * beyond == 1:
                            tags.add(f'a band is one beyond {what}')
            if near is not None and red == -near and q['lo'] <= min(red, near) and max(red, near) <= q['hi']:
                tags.add(f'red and near infrared add up to 0, `{q["zero"]}`')
                if near:
                    tags.add('red and near infrared add up to 0, and neither is 0')
            if near is not None and red is not None and q['lo'] <= min(red, near) and max(red, near) <= q['hi'] and red + near < 0:
                tags.add('red and near infrared add up to a number below 0')
    if found['reason']:
        return
    tags.add('the VCI is ' + ('0' if found['vci'] == 0 else 'above 0'))
    tags.add('the cloudy weight is ' + ('0' if not found['cloudy'] else 'the whole' if found['cloudy'] == found['weight'] else 'a part'))


BANDS = ('red', 'near infrared', 'the third band')
GREENNESS_CASES = [
    'reason 0', 'reason 1', 'no image', 'one image', 'several images', 'one pixel', 'several pixels', *[f'`inside` is {n}' for n in ('start', *range(1, 9))],
    *[f'`{name}` is `{word}`, reason {n}' for name, words in CHOICES.items() for word in words for n in (0, 1)], *both_ends('a', 1, B), *both_ends('b', 1, B), *both_ends('least', 1, 200),
    *both_ends('windows', 1, 200), *both_ends('lo', -32_768, 32_767), *both_ends('hi', -32_768, 32_767), 'lo is hi', *both_ends('a weight', 1, B),
    *[f'a window {what}' for what in ('begins on day 0', 'ends at day 84,005', 'has 1 day', 'has 366 days')], *both_ends('the day of an image', 0, LAST - 1), 'two images have a day in common',
    'the same window twice', 'the season is also a past window', 'the season is before a past window', 'an image is clear', 'an image is not clear', *[f'digit {k} alone is 1' for k in (0, 1, 2, 10)],
    'another digit alone is 1', 'the quality is `M`', *both_ends('the quality', 0, 65_535), 'clear, with the digits 0 and 1 both 1', 'clear, with another digit',
    *[case for name in BANDS for case in (*both_ends(name, -32_768, 32_767), f'{name} is `M`', f'{name} is at lo', f'{name} is at hi')], 'a band is one beyond lo', 'a band is one beyond hi',
    *[f'red and near infrared add up to 0, `{word}`' for word in ('none', 'zero')], 'red and near infrared add up to 0, and neither is 0', 'red and near infrared add up to a number below 0',
    *[f'the season: with `start`, {what}' for what in ('on the first day', 'on the last day', 'one day too early', 'one day too late')],
    *[f'{window}: {how} days inside, {side}' for window in ('the season', 'a past window') for how in ('just enough', 'one too few') for side in ('early', 'late', 'the window is short')],
    *[f'{window}: {what}' for window in ('the season', 'a past window') for what in ('an image without a value', 'a clear image', 'an image that is not clear', 'clear and other images in one window',
                                                                                    'several images are taken, `largest`', 'several images are taken, `mean`')],
    *[f'a past window is cloudy, `{word}`' for word in ('count', 'leave')], *[f'the season is cloudy, `{word}`' for word in ('count', 'leave')], 'the season has no value',
    'one value too few for `least`', 'just enough values for `least`', 'the range is one number, `none`', 'the range is one number, `zero`', 'the range is one number, and the season another',
    'several values, all equal', 'below 0, cut', 'above 1, cut', 'the season is the smallest', 'the season is the largest', 'the season is between',
    *[f'only the {name} index has a condition, `{word}`' for name in ('first', 'second') for word in ('other', 'none')], 'the conditions are equal', 'the conditions are not equal, the first smaller',
    'the conditions are not equal, the second smaller', 'a pixel has no condition', 'cloudy for both indices', 'cloudy for one index alone', 'cloudy for an index alone that has no condition',
    'a pixel is gone and another is not, `leave`', 'a pixel is gone and another is not, `zero`', 'the answer is a half, `down`', 'the answer is a half, `nearest`', 'the VCI is 0', 'the VCI is above 0',
    'the cloudy weight is 0', 'the cloudy weight is a part', 'the cloudy weight is the whole']


# ------------------------------------------------ faults

def put(**arguments):
    return lambda r, q: q.update(arguments)


def beyond_ends(refusal, name, low, high):
    return [(refusal, f'{name} {v:,}', put(**{name: v})) for v in (low - 1, high + 1)]


def change_one(name, v):
    """One entry of a list."""
    def change(r, q):
        q[name] = list(q[name])
        q[name][r.randrange(len(q[name]))] = v
    return change


def bad_windows(name):
    return [('Window', f'{name}: {what}', change_one(name, window) if name != 'now' else put(now=window)) for what, window in (
        ('d is -1', (-1, 5)), ('e is 84,006', (84_000, LAST + 1)), ('d is e', (5, 5)), ('367 days', (0, 367)), ('e is before d', (9, 5)), ('d is e, at 84,006', (LAST + 1, LAST + 1)))]


def many_cells(r, q):
    """1,001 cells. The few days that stay keep the length of the lists."""
    q['weights'] = [1] * 1_001
    q['days'] = [(day, [M] * 1_001) for day, _ in q['days'][:r.choice([0, 1])]]


def no_cells(r, q):
    q['weights'] = []
    q['days'] = [(day, []) for day, _ in q['days'][:r.choice([0, 2])]]


def a_rain(v, how):
    """In a window or on a day outside, alone or beside `M`."""
    def change(r, q):
        q['days'] = days = [(day, list(cells)) for day, cells in q['days']]
        if not days:
            days.append((0, [0] * len(q['weights'])))
        place = r.randrange(len(days))
        if how == 'outside':
            free = max(day for day, _ in days) + 1
            if free < LAST and not any(d <= free < e for d, e in [q['now'], *q['past']]):
                days.append((free, [0] * len(q['weights'])))
                place = len(days) - 1
        cells = days[place][1]
        if how == 'beside':
            cells[:] = [M] * len(cells)
        cells[r.randrange(len(cells))] = v
    return change


def bad_days(name):
    """`days` holds (day, cells), `images` a day alone. New entries have nothing in them."""
    def with_days(change):
        def inside(r, q):
            days = change(r)
            if name == 'days':
                q['days'] = [(day, [M] * len(q['weights'])) for day in days]
            else:
                q['images'], q['pixels'] = days, [[(M, M, M, M) for _ in days] for _ in q['pixels']]
        return inside
    return [('Day', what, with_days(change)) for what, change in (
        ('day -1', lambda r: r.choice([[-1], [-1, 5]])), ('day 84,005', lambda r: r.choice([[LAST], [5, LAST]])), ('the same day twice', lambda r: r.choice([[8, 8], [3, 8, 8], [LAST - 1, LAST - 1]])),
        ('a day before the last one', lambda r: r.choice([[9, 8], [1, 9, 3], [LAST - 1, 0]])))]


def least_and_scale(low, factor=None):
    found = beyond_ends('Least', 'least', low, 200)
    found += [('Scale', what, put(a=a, b=b)) for what, a, b in (('a 0', 0, 1), ('a 1,000,000,001', B + 1, B), ('b 0', 1, 0), ('b 1,000,000,001', 1, B + 1))]
    return found + ([('Scale', 'a is 1,000 · b + 1', lambda r, q: q.update(r.choice([{'a': 1_001, 'b': 1}, {'a': 7_001, 'b': 7}])))] if factor else [])


WEIGHT_FAULTS = [('Weight', f'a weight {v:,}', change_one('weights', v)) for v in (0, B + 1)]
RAIN_FAULTS = [
    ('Size', 'no cell', no_cells), ('Size', '1,001 cells', many_cells), ('Size', 'no past window', put(past=[])), ('Size', '201 past windows', put(past=[(0, 1)] * 201)),
    ('Size', '201 past windows and no day of rain', put(past=[(0, 1)] * 201, days=[])), *bad_windows('now'), *bad_windows('past'), *bad_days('days'),
    *[('Rain', f'the rain {v:,}, {how}', a_rain(v, how)) for v in (-1, RAIN + 1) for how in ('in a window', 'outside', 'beside')], *WEIGHT_FAULTS, *least_and_scale(2, 1_000)]


def no_pixel(r, q):
    q['weights'], q['pixels'] = [], []


def many_pixels(r, q):
    q['weights'], q['pixels'], q['images'] = [1] * 1_001, [[] for _ in range(1_001)], []


def many_images(r, q):
    q['weights'], q['images'], q['pixels'] = [1], [*range(5_001)], [[(M, M, M, M)] * 5_001]


def a_band(place, v):
    """`v` in one image, where the other bands and the quality can be missing."""
    def change(r, q):
        if not q['images']:
            q['images'], q['pixels'] = [r.choice([0, 50_000])], [[(M, M, M, M)] for _ in q['pixels']]
        q['pixels'] = [list(pixel) for pixel in q['pixels']]
        pixel = r.choice(q['pixels'])
        i = r.randrange(len(pixel))
        its = list(pixel[i])
        if r.random() < 0.4 and all(v is None or -32_768 <= v <= 32_767 for v in its[:3]):          # an earlier fault stays
            its = [M] * 4
        its[place] = v
        pixel[i] = tuple(its)
    return change


GREENNESS_FAULTS = [
    ('Size', 'no pixel', no_pixel), ('Size', '1,001 pixels', many_pixels), ('Size', 'no window', put(windows=[])), ('Size', '201 windows', put(windows=[(0, 8)] * 201)), ('Size', '5,001 images', many_images),
    *bad_windows('windows'), *beyond_ends('Window', 'inside', 1, 8), *bad_days('images'), *[('Band', f'{name} {v:,}', a_band(k, v)) for k, name in enumerate(BANDS) for v in (-32_769, 32_768)],
    ('Band', 'lo -32,769', put(lo=-32_769)), ('Band', 'hi 32,768', put(hi=32_768)), ('Band', 'lo is hi + 1', put(lo=6, hi=5)), ('Band', 'lo and hi are 32,768', put(lo=32_768, hi=32_768)),
    *[('Quality', f'the quality {v:,}', a_band(3, v)) for v in (-1, 65_536)], *WEIGHT_FAULTS, *least_and_scale(1)]
ALONE = {'no cell', '1,001 cells', 'no past window', 'no pixel', '1,001 pixels', 'no window', '5,001 images'}      # a second fault may have no place there
FOLLOWED = {'1,001 cells', '1,001 pixels', '5,001 images'}

RAIN_ORDER = ('Size', 'Window', 'Day', 'Rain', 'Weight', 'Least', 'Scale')
GREENNESS_ORDER = ('Size', 'Window', 'Day', 'Band', 'Quality', 'Weight', 'Least', 'Scale')
KINDS = {                         # how to make one, its answer, how to look at it, its cases, its faults, the order of its refusals, the arguments that a refusal is crossed with
    'gamma': (make_gamma, expected_rain, look_at_rain, GAMMA_CASES, RAIN_FAULTS, RAIN_ORDER, {'spread': ('n', 'n-1')}),
    'deviation': (make_deviation, expected_rain, look_at_rain, DEVIATION_CASES, RAIN_FAULTS, RAIN_ORDER, {'spread': ('n', 'n-1')}),
    'greenness': (make_greenness, expected_greenness, look_at_greenness, GREENNESS_CASES, GREENNESS_FAULTS, GREENNESS_ORDER, CHOICES)}


@lru_cache(maxsize=None)
def spoilers(kind):
    """What is built in to be refused, in 2,000 questions: (refusal, cases, faults). Each two
    refusals come 21 times at once, and each fault 21 times, alone or as the first of two."""
    faults, order, crossed = KINDS[kind][4:]
    of_name = {name: [f for f in faults if f[0] == name] for name in order}
    plans, seen = [], Counter()
    for one, two in combinations(order, 2):
        first, second = ([f for f in of_name[name] if f[1] not in ALONE] for name in (one, two))
        if one == 'Size' and two in ('Least', 'Scale'):  # these have a place beside every fault of the size
            first = of_name[one]
        for i in range(21):
            (_, what, change), (_, _, change_too) = first[(i + seen[one, 'pairs']) % len(first)], second[i % len(second)]
            seen[what, one] += 1
            plans.append((one, (f'refused, {one} before {two}', f'refused, {one}: {what}'), (change, change_too)))
        seen[one, 'pairs'] += 21
    for name, what, change in faults:
        plans += [(name, (f'refused, {name}: {what}',), (change,))] * max(2, 21 - seen[what, name], 66 // len(of_name[name]) - seen[what, name])
    random.Random(kind).shuffle(plans)
    # the other arguments take each of their values in turn
    count, found = Counter(), []
    for name, tags, change in plans:
        c = count[name]
        count[name] += 1
        found.append((name, tags, change, {argument: words[(c + c // 6 * j) % len(words)] for j, (argument, words) in enumerate(crossed.items())}))
    return found


def made(kind, seed, count):
    """Each question with the names of its cases and its answer, all from this file alone."""
    make, expected, look = KINDS[kind][:3]
    crossed = KINDS[kind][6]
    plans = spoilers(kind)
    share = min(1, len(plans) / 2000)
    turn = 0                                             # counts the questions without a fault
    for i in range(count):
        r = random.Random(f'{seed} {kind} {i}')
        q = {'question': 'greenness' if kind == 'greenness' else 'rain', **make(r, turn)}
        k = int(i * share)
        if int((i + 1) * share) > k:
            name, tags, faults, others = plans[k % len(plans)]
            q.update(others)
            for change in faults:                        # in the order of the refusals: a later fault keeps the earlier
                change(r, q)
            yield q, {*tags, *(f'refused, {name}, with `{argument}` = `{q[argument]}`' for argument in crossed)}, {'refused': name}
            continue
        turn += 1
        tags = set()
        found, way = expected(q)
        look(tags, q, found, way)
        yield q, tags, found


def questions(kind, seed, count, answer=None):
    """Each question with the answer of the function `answer` and the names of its cases."""
    if answer is None:
        from image_scores import answer
    for q, tags, _ in made(kind, seed, count):
        yield q, answer(q), tags


def cases(kind):
    cases_of, _, order, crossed = KINDS[kind][3:]
    names = {tag: None for plan in spoilers(kind) for tag in plan[1]}
    return [*cases_of, *names, *[f'refused, {name}, with `{argument}` = `{word}`' for name in order for argument, words in crossed.items() for word in words]]


def large(seed=1):
    """A few questions with long lists: (name, question, answer)."""
    r = random.Random(f'{seed} large')
    kept = {'method': 'gamma', 'least': 20, 'spread': 'n-1', 'a': 100, 'b': 1}
    windows = [(d, d + 29) for d in range(182, 84_005 - 29, 365)][:201]
    found = []
    for name, cells, days in (('84,005 days, which are all there are', 1, LAST), ('1,000 cells and 300 days', 1_000, 300)):
        table = [(day, [r.choice([0, 0, r.randint(0, 90_000)]) for _ in range(cells)]) for day in range(days)]
        its = windows if days == LAST else [(d, d + 28) for d in range(0, 271, 9)]
        found.append((name, {'question': 'rain', 'weights': [r.randint(1, B) for _ in range(cells)], 'days': table, 'now': its[-1], 'past': its[:-1][:200], **kept}))
    # the largest totals: 366 days of 1,000 cells, and one thousandth of a mm less in the lightest cell
    full = [(day, [RAIN] * 1_000) for day in range(732)]
    full[0] = (0, [RAIN - 1] + [RAIN] * 999)
    weights = [1] + [B] * 999
    found += [(f'the largest shape, `now` is {name}', {'question': 'rain', 'weights': weights, 'days': full, 'now': now, 'past': [(0, 366)] + [(366, 732)] * 199, **kept})
              for name, now in (('the smaller one', (0, 366)), ('the larger one', (366, 732)))]
    half = [*full, (732, [RAIN // 2] * 1_000), (733, [RAIN] * 1_000), (734, [RAIN] * 1_000)]
    found += [(f'the largest shape, `now` has {name}', {'question': 'rain', 'weights': weights, 'days': half, 'now': now, 'past': [(0, 366)] + [(366, 732)] * 199, **kept})
              for name, now in (('one day', (732, 733)), ('half a day less', (369, 735)))]
    few = [(0, [1] + [0] * 999), *[(day, [RAIN] * 1_000) for day in range(1, 367)]]
    found.append(('the smallest shape', {'question': 'rain', 'weights': weights, 'days': few, 'now': (0, 1), 'past': [(0, 1)] * 199 + [(1, 367)], **kept}))
    long = {'inside': 4, 'lo': 0, 'hi': 16_000, 'least': 10, 'third': 'shortwave', 'zero': 'none', 'clouds': 'last', 'figure': 'mean', 'past_clouds': 'leave', 'flat': 'none', 'one': 'other',
            'gone': 'leave', 'round': 'down', 'a': 100, 'b': 1}
    for pixels, images in ((200, 5_000), (1_000, 1_000)):
        table = [[(r.randint(1, 9_000), r.randint(1, 9_000), r.randint(1, 9_000), r.choice([0, 0, 1])) for _ in range(images)] for _ in range(pixels)]
        found.append((f'{pixels:,} pixels and {images:,} images', {
            'question': 'greenness', 'weights': [r.randint(1, B) for _ in range(pixels)], 'images': [8 * i for i in range(images)], 'pixels': table,
            'windows': [(d, d + 28) for d in range(100, 8 * images - 30, 365)][:200], **long}))
    for name, q in found:
        yield name, q, (expected_rain if q['question'] == 'rain' else expected_greenness)(q)[0]
    q = {'question': 'greenness', 'weights': [1] * 1_000, 'images': [*range(1_001)], 'pixels': [[(M, M, M, M)] * 1_001] * 1_000, 'windows': [(0, 8)], **long}
    yield '1,000 pixels and 1,001 images', q, {'refused': 'Size'}
    q = {'question': 'rain', 'weights': [1], 'days': [(day, [M]) for day in range(84_006)], 'now': (0, 1), 'past': [(0, 1)], **kept}
    yield '84,006 days', q, {'refused': 'Size'}
    yield '84,005 days, all that there are, without a rain', {**q, 'days': q['days'][:-1]}, {'score': None, 'reason': 1, 'there': 0, 'wet': 0}


def main():
    from image_scores import answer, may_be_undecided
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    few = []
    for kind in arguments[2:] or KINDS:
        seen = Counter()
        for i, (q, tags, expected) in enumerate(made(kind, seed, count)):
            got = answer(q)
            if '--write' in sys.argv:
                print(json.dumps([q, got]))
            elif got != expected or may_be_undecided(q) != (REASON_5 in tags):
                sys.exit(f'{kind} {i}: {q}\nhas the answer {got}, and here {expected}, {sorted(tags)}')
            seen.update(tags)
        if '--write' in sys.argv:
            continue
        print(f'\n{kind}, {count:,} questions')
        names = cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = seen[name] * 2000 < 20 * count and name in names
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
            if low:
                few.append(name)
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
