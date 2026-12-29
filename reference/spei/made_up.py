"""Made-up questions for the drought index SPEI, and what they reach.

    python made_up.py [SEED [COUNT]]
    python made_up.py SEED COUNT --write

Makes COUNT (default 2,000) questions and prints in how many of them each case occurs. It ends with an
error when a case of the list occurs in less than 20 of 2,000 questions, or when an answer of spei.py is
not the one that is worked out here. With --write it prints instead one line of JSON for each
question, with its answer. A question depends only on the seed and its number.

For another program:

    made(seed, count)                 gives (question, cases, answer)
    questions(seed, count, answer)    gives (question, answer(question), cases)
    large(seed)                       gives (name, question, answer) for a few long series
    may_be_undecided(question)        gives for each entry whether the rule allows reason 5 there

`made` and `large` use no other module: questions, cases and answers come from this file alone, in
another way than in spei.py. The three means are taken over all pairs and all threes, and the
functions are worked out with decimal numbers of 90 digits, without bounds. z is estimated, and then the
edges beside it are looked at. The program stops when an edge is nearer than 10^-45 to E.
"""
import json
import random
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import exp, floor
from statistics import NormalDist

M = None
V = 10**9
DIGITS = 90
SMALL = Decimal(10)**-75
NEAR = Decimal(10)**-12
LISTS = {'one': 1, 'three': 3, 'twelve': 12}


# ------------------------------------------------ the functions, in decimal numbers

def with_digits(function):
    def inside(*arguments):
        with localcontext() as context:
            context.prec = DIGITS
            return function(*arguments)
    return inside


def decimal(v):
    return Decimal(v.numerator) / Decimal(v.denominator)


@lru_cache(maxsize=None)
@with_digits
def pi():
    """By the mean of Gauss and Legendre."""
    a, b, t, p = Decimal(1), 1 / Decimal(2).sqrt(), Decimal(1) / 4, 1
    for _ in range(8):
        a, b, t, p = (a + b) / 2, (a * b).sqrt(), t - p * ((a - b) / 2)**2, 2 * p
    return (a + b)**2 / (4 * t)


def sine(x):
    total, term, n = x, x, 1
    while abs(term) > SMALL * abs(x) / 10**10:
        n += 2
        term = -term * x * x / (n * (n - 1))
        total += term
    return total


@lru_cache(maxsize=4096)
@with_digits
def first_part(t):
    """ln(πt / sin(πt))."""
    t = abs(t)
    return (pi() * decimal(t) / sine(pi() * decimal(min(t, 1 - t)))).ln()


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


def tail(e):
    """1 - N(e) for e ≥ 0. With the bell f(e) = e^(-e²/2) / √(2π) it is f(e) / (e + 1/(e + 2/(e + 3/...))),
    and for a small e it is 1/2 - f(e) · e / (1 - e²/(3 + 2e²/(5 - 3e²/(7 + ...))))."""
    bell = (-e * e / 2).exp() / (2 * pi()).sqrt()

    def far():
        n = 0
        while True:
            n += 1
            yield n, e

    def close():
        n = 0
        while True:
            n += 1
            yield (-n if n % 2 else n) * e * e, 2 * n + 1

    return bell / continued(e, far()) if e > 2 else Decimal('0.5') - bell * e / continued(Decimal(1), close())


@lru_cache(maxsize=None)
@with_digits
def edge(e):
    """Λ(e) = ln(N(e) / (1 - N(e)))."""
    if e < 0:
        return -edge(-e)
    above = tail(decimal(e))
    return ((1 - above) / above).ln()


# ------------------------------------------------ the answers, worked out in another way

def three_means(those):
    """L₁, L₂ and L₃ by all pairs and all threes."""
    those, m = sorted(those), len(those)                 # so that each pair and three comes in its order
    pairs = sum(v - u for u, v in combinations(those, 2))
    threes = sum(w - 2 * v + u for u, v, w in combinations(those, 3))
    return Fraction(sum(those), m), Fraction(pairs, m * (m - 1)), Fraction(2 * threes, m * (m - 1) * (m - 2))


@with_digits
def scored(L, t, s, a, b, far):
    """(index, cut), and what is near: r, k, and for each edge of the rule beside E the number Λ(e) - E."""
    r = 1 + t * (s - L[0]) / L[1]
    if r <= 0:
        return (-far, 1) if t > 0 else (far, 1), {'r': r}
    E = decimal((s - L[0]) / L[1]) if t == 0 else (first_part(t) + decimal(r).ln()) / decimal(t)
    if abs(E) > 200:
        k = 10**6 if E > 0 else -10**6
        return (max(-far, min(far, k)), 1), {'r': r, 'k': k, 'edges': {}}
    z = NormalDist().inv_cdf(1 / (1 + exp(abs(E)))) * (-1 if E > 0 else 1)
    k = floor(z * a / b + 0.5)

    def beyond(j):                                       # Λ(e) - E
        return edge(Fraction((2 * j - 1) * b, 2 * a)) - E

    if abs(k) > far + 2:                                 # the edges at the two ends say enough
        k = far + 2 if k > 0 else -far - 2
        if beyond(k) > 0 if k > 0 else beyond(k + 1) <= 0:
            sys.exit('a wrong estimate')
    else:
        while beyond(k) > 0:
            k -= 1
        while beyond(k + 1) <= 0:
            k += 1
    edges = {j: beyond(j) for j in (k, k + 1) if -far <= j <= far + 1}
    for away in edges.values():
        if abs(away) < Decimal(10)**-45 or abs(abs(away) - NEAR) < Decimal(10)**-45:
            sys.exit(f'too near: {L} {t} {s} {a} {b}')
    return (max(-far, min(far, k)), int(abs(k) > far)), {'r': r, 'k': k, 'edges': edges, 'E': E}


def expected(q):
    """The answer, and for each entry what stands behind it."""
    v, first, a, b, far = (q[name] for name in ('v', 'first', 'a', 'b', 'far'))
    Y = len(v) // 12
    found, seen = {}, {}
    for name, K in LISTS.items():
        found[name], seen[name] = [], []
        by_month = {}                                    # calendar month -> year -> sum
        for i in range(K - 1, len(v)):
            its = v[i - K + 1:i + 1]
            if M not in its:
                by_month.setdefault(i % 12, {})[first + i // 12] = sum(its)
        curves = {}
        for y, month in ((y, month) for y in range(1 if K == 12 else 0, Y + 1 if K == 12 else Y) for month in ({1: range(12), 3: (2, 5, 8, 11), 12: (5,)}[K])):
            year, its = first + y, by_month.get(month, {})
            reference = [s for when, s in its.items() if q['from'] <= when <= q['to']]
            s, m = its.get(year), len(reference)
            if month not in curves:
                equal = m > 0 and len(set(reference)) == 1
                L = three_means(reference) if m >= max(3, q['least']) and not equal else None
                curves[month] = equal, L, L and L[2] / L[1]
            equal, L, t = curves[month]
            order = sorted(reference)
            one_apart = m > 2 and not equal and (order[0] == order[-2] or order[1] == order[-1])
            held = [reason for reason, holds in ((1, s is M), (2, m < q['least']), (3, equal), (4, one_apart)) if holds]
            more = {'K': K, 'held': held, 't': t, 'm': m, 'year': year, 'month': month, 'inside': q['from'] <= year <= q['to'], 'its': its, 'far': far, 'L': L, 's': s}
            if held:
                entry = [M, held[0], 0, m]
            else:
                (index, cut), near = scored(L, t, s, a, b, far)
                entry = [index, 0, cut, m]
                more.update(near)
            found[name].append(entry)
            seen[name].append(more)
    return found, seen


def may_be_undecided(q):
    return {name: [any(abs(away) <= NEAR for away in each.get('edges', {}).values()) for each in entries] for name, entries in expected(q)[1].items()}


# ------------------------------------------------ the questions

SCALES = [(100, 1)] * 6 + [(10, 1), (1, 1), (1, 1), (1_000, 1), (1_000, 1_000), (1, 8), (7, 3), (125, 1_000), (1_000, 7)]


@lru_cache(maxsize=None)
def close_ones(k, m, wanted):
    """(d, s): with the reference -d, 0, ..., 0, d of m sums L₁ = L₃ = 0 and L₂ = 2d/m, so E = s·m / (2d). s is
    such that Λ(e) - E, for the edge e of k in hundredths, has the sign of `wanted` and is from 0 to
    10^-12 for ±1, and from 10^-12 to 3 · 10^-12 for ±2."""
    unit = 10**60
    size = int(edge(Fraction(2 * k - 1, 200)) * unit)
    r = random.Random(f'{k} {m} {wanted}')
    most = min(V, int(V * m * unit // (2 * max(abs(size), unit))))
    for _ in range(3_000_000):
        d = r.randint(most // 2, most)
        exact = 2 * d * size // m                        # s, in parts of 10^60
        s = (exact + unit // 2) // unit
        away = (exact - s * unit) * m * 10**12 // (2 * d)                     # Λ(e) - E, in parts of 10^12 · 10^60
        if (away > 0) == (wanted > 0) and (abs(away) < unit * 99 // 100 if abs(wanted) == 1 else unit * 101 // 100 < abs(away) < 3 * unit) and abs(s) <= V:
            return d, s
    raise ValueError('none was found')


def close_questions():
    """For examples.py: at a distance below and above 10^-12."""
    for name, wanted in (('at less than 10^-12', 1), ('at less than 10^-12, on the other side', -1), ('not beyond', 2), ('not beyond, on the other side', -2)):
        d, s = close_ones(63, 5, wanted)
        v = [0] * 78
        for y, value in enumerate([-d, 0, 0, 0, d, s]):
            v[12 * y] = value
        # The sixth January is in the list only with a seventh year.
        yield name, {'question': 'spei', 'v': v + [0] * 12, 'first': 2001, 'from': 2001, 'to': 2005, 'least': 4, 'a': 100, 'b': 1, 'far': 300}


def curve_of(those):
    L = three_means(those)
    return L, L[2] / L[1]


def one_month(r, how, m, count):
    """`m` sums of a reference and `count` others of the same calendar month."""
    size = r.choice([5, 100, 60_000, 60_000, V // 2, V])
    plain = [r.randint(-size, size) for _ in range(m)]
    others = [r.randint(-size, size) for _ in range(count)]
    if how == 'plain' or m < 4 and how not in ('equal', 'one apart'):
        return plain, others
    if how == 'equal':
        v = r.choice([0, 0, 7_000, -V])
        return [v] * m, [r.choice([v, v + 1, 0]) for _ in range(count)]
    if how == 'one apart':
        v, w = r.sample([0, 7, -7, 1, size], 2)
        return [v] * (m - 1) + [w], [r.choice([v, w, 3]) for _ in range(count)]
    if how == 't is 0':
        middle, half = r.randint(-size // 2, size // 2), [r.randint(1, size // 2) for _ in range(m // 2)]
        return [middle] * (m % 2) + [middle + d for d in half] + [middle - d for d in half], [middle, *others][:count]
    if how == 't is near 0':
        half = [r.randint(V // 2, V - 9) for _ in range(m // 2)]
        found = [0] * (m % 2) + half + [-d for d in half]
        found[r.choice([-1, m % 2])] += r.choice([1, -1])
        return found, others
    if how == 't is near an end':
        sign, w = r.choice([1, -1]), r.choice([10**5, 10**8, V])
        return [sign * v for v in [0] * (m - 2) + [r.choice([1, 2, 30]), w]], [r.choice([0, sign * w, -sign * r.randint(1, 5), sign * r.randint(1, w)]) for _ in range(count)]
    if how == 'r is 0':
        for _ in range(100):
            small = [r.randint(-6, 6) for _ in range(m)]
            if len(set(small)) < 3 or not abs(curve_of(small)[1]) < 1 or curve_of(small)[1] == 0:
                continue
            L, t = curve_of(small)
            end = L[0] - L[1] / t
            times = end.denominator * r.choice([1, 1, 10])
            if abs(end * times) < V and 6 * times < V:
                return [v * times for v in small], [int(end * times) + r.choice([0, 0, 0, 0, 1, -1]) for _ in range(count)]
        return plain, others
    raise ValueError(how)


HOWS = ['plain', 'plain', 'plain', 't is 0', 't is near 0', 't is near an end', 'r is 0', 'r is 0', 'equal', 'one apart']


def years_of(r, Y, how):
    """`first`, `from` and `to` for a series that begins in `first` and ends in the June of first + Y."""
    first = r.choice([2_001, 2_001, 2_001, 1, 9_000, r.randint(1, 9_000)])
    last = first + Y
    start, end = {
        'whole': (first, last), 'most': (first, last - 1), 'inside': (first + r.randint(0, max(0, Y - 5)), last - r.choice([1, 1, 2])), 'before too': (first - r.randint(1, 30), last - r.choice([1, 2])),
        'after too': (first + r.choice([0, 1]), last + r.randint(1, 30)), 'on both sides': (first - r.randint(1, 30), last + r.randint(1, 30)), 'ends': (1, 9_999),
        'before': (first - r.randint(2, 40), first - 1), 'after': (last + 1, last + r.randint(1, 40)), 'one year': (first + r.randint(0, Y),) * 2}[how]
    start, end = max(1, start), min(9_999, end)
    return (first, start, end) if start <= end else (first, first, last)


DECK = 'any months close only only close any months twelve any only months twelve close few close long any months close only twelve ends bent bent bent only twelve'.split()


def make(r, turn):
    case, again = DECK[turn % len(DECK)], turn // len(DECK)
    again = again * DECK.count(case) + DECK[:turn % len(DECK)].count(case)
    Y = {'few': r.choice([1, 1, 2, 3]), 'long': 200, 'ends': r.choice([1, 5])}.get(case, r.choice([5, 5, 6, 6, 7, 8]))
    how = r.choice(['whole', 'most', 'most', 'inside', 'inside', 'before too', 'after too', 'on both sides', 'ends'])
    if case in ('any', 'few'):
        how = r.choice([how, how, 'before', 'after', 'one year'])
    first, start, end = years_of(r, Y, how)
    a, b = r.choice(SCALES)
    v = [0] * (12 * Y + 6)

    def fill(month, how, skip=0):
        """Writes the numbers of one calendar month. The first `skip` years are left out."""
        places = range(month + 12 * skip, len(v), 12)
        inside = [i for i in places if start <= first + i // 12 <= end]
        others = [i for i in places if i not in inside]
        for some, values in zip((inside, others), one_month(r, how, len(inside), len(others))):
            r.shuffle(values)
            for i, value in zip(some, values):
                v[i] = value

    far = None
    if case in ('any', 'few', 'ends'):
        size = r.choice([3, 1_000, 60_000, 60_000, V])
        v = [r.randint(-size, size) for _ in v]
        if case == 'ends':
            v = [r.choice([V, -V, V, r.randint(-V, V)]) for _ in v]
    elif case == 'months':                               # each calendar month in another way
        for month in range(12):
            fill(month, HOWS[(again + month) % len(HOWS)])
    elif case == 'only':                                 # one month of the year, so sums of 3 months are the same numbers
        start, end = r.choice([(first, first + 4), (first, first + 3), (max(1, first - 3), first + 4), (start, end)])
        fill(r.randrange(12), [*HOWS, 'one apart', 'r is 0'][again % (len(HOWS) + 2)])
    elif case == 'twelve':                               # as above, but for the reference of the sums of 12 months
        start, end = r.choice([(first, first + 4), (first + 1, first + 4), (first + 2, first + Y), (start, end)])
        month = r.randrange(6)
        fill(month, [*HOWS, 'equal', 'equal', 'equal'][again % (len(HOWS) + 3)], 1)
        v[month] = r.choice([0, 5_000])
    elif case == 'close':
        a, b, m = 100, 1, r.choice([4, 5, 6])
        far = r.choice([300, 800])
        wanted = (1, -1, 2, -2)[again % 4]
        k = [r.choice([1, 0, 63, -118, 170, -62]), far + 1, -far, far + 2, -far - 1][again // 4 % 5]
        if far == 800 and abs(k) > 700:
            k, far = k - 500 * (1 if k > 0 else -1), 300
        d, s = close_ones(k, m, wanted)
        Y = m + r.randint(2, 3)
        v = [0] * (12 * Y + 6)
        start, end = first, first + m - 1
        month = r.randrange(12)
        values = [-d, d, *[0] * (m - 2)]
        r.shuffle(values)
        for y, value in enumerate([*values, *[s] * (Y - m)]):
            v[12 * y + month] = value
    elif case == 'bent':                                 # a sum between the edge for t = 0 and the edge for the true t, which is small
        a, b, m, Y = 100, 1, 5, 7
        far, start, end = 800, first, first + 4
        d, k = r.randint(V // 4, V // 2), r.choice([1, -1]) * r.randint(60, 400)
        values = [-d, 0, 0, 0, d + r.choice([1, -1]) * (r.choice([10**4, 10**6]) if again % 5 == 0 else r.randint(100, 400))]
        L, t = curve_of(values)
        e = Fraction(edge(Fraction(2 * k - 1, 200)))
        s = round(L[0] + L[1] * (e + t * e * e / 4))     # without t the edge is at e, and with t at about e + t·e²/2
        r.shuffle(values)
        month = r.randrange(12)
        v = [0] * (12 * Y + 6)
        for y, value in enumerate([*values, s if abs(s) <= V else 0, 0]):
            v[12 * y + month] = value
    else:                                                # 200 years, and all but one month of the year alike
        start = first + r.randint(0, 190)
        end = start + r.randint(4, 9)
        fill(r.randrange(12), r.choice(HOWS[:8]))
    p = r.choice([0, 0, 0, 0.01, 0.03, 0.15]) if case not in ('close', 'bent') else 0
    if case == 'few' and r.random() < 0.6:
        p = 1
    if case in ('only', 'twelve', 'long'):
        p = r.choice([0, 0, 0, 0.01, 0.03])
    v = [M if p and r.random() < p else each for each in v]
    m = end - start + 1
    least = 4 if case in ('close', 'bent') else r.choice([4, 4, 4, 4, 4, 5, 6, min(200, max(4, m)), 20, 200])
    most = 8 * a // b
    q = {'v': v, 'first': first, 'from': start, 'to': end, 'least': least, 'a': a, 'b': b, 'far': far or r.choice([most, most, most, 1, max(1, 3 * a // b), r.randint(1, most)])}
    if case in ('any', 'months', 'only', 'twelve') and r.random() < 0.3:      # `far` at an index, or one below it
        ks = [abs(each[0]) for entries in expected({**q, 'far': most})[0].values() for each in entries if each[1] == 0 and each[2] == 0 and each[0]]
        if ks:
            q['far'] = max(1, r.choice(ks) - r.choice([0, 0, 1]))
    return q


# ------------------------------------------------ the cases

def look(tags, q, found, seen):
    v, first, start, end = q['v'], q['first'], q['from'], q['to']
    Y = len(v) // 12
    for name, value, low, high in (('Y', Y, 1, 200), ('first', first, 1, 9_000), ('from', start, 1, None), ('to', end, None, 9_999), ('least', q['least'], 4, 200), ('a', q['a'], 1, 1_000), ('b', q['b'], 1, 1_000), ('far', q['far'], 1, None)):
        tags |= {f'{name} is {limit:,}' for limit in (low, high) if value == limit}
    if (q['far'] + 1) * q['b'] > 8 * q['a']:
        tags.add('far is the largest that is allowed')
    tags |= {f'a month is {limit:,}' for limit in (-V, V) if limit in v}
    tags.add('a month is missing' if M in v else 'no month is missing')
    if set(v) == {M}:
        tags.add('all months are missing')
    tags |= {name for name, holds in (
        ('the reference begins before the series', start < first <= end), ('the reference ends after the series', start <= first + Y < end), ('the reference is before the series', end < first), ('the reference is after the series', start > first + Y),
        ('the reference is one year', start == end), ('the reference has the last half year', start <= first + Y <= end), ('the reference is shorter than the series on both sides', first < start and end < first + Y - 1)) if holds}
    for entries, seen_ones in zip(found.values(), seen.values()):
        for (index, reason, cut, m), its in zip(entries, seen_ones):
            K, months = its['K'], f'{its["K"]} month' + ('s' if its['K'] > 1 else '')
            tags.add(f'{months}: reason {reason}')
            tags |= {f'reasons {i} and {j} both hold' for i, j in combinations(its['held'], 2)}
            if reason == 1:
                window = v[max(0, 12 * (its['year'] - first) + its['month'] - K + 1):12 * (its['year'] - first) + its['month'] + 1]
                if K > 1 and len(window) == K:
                    holes = [i for i, each in enumerate(window) if each is M]
                    if len(holes) == 1:
                        tags.add(f'{months}: one month is missing, the {"first" if holes[0] == 0 else "last" if holes[0] == K - 1 else "one in the middle" if K == 3 else "one between"}')
            if reason in (0, 3, 4) and m == q['least']:
                tags.add('m is `least`')
            if reason == 2 and m == q['least'] - 1:
                tags.add('m is one below `least`')
            if reason == 2 and m == 0:
                tags.add('m is 0')
            if K == 12 and reason != 1 and start <= first <= end:
                tags.add('12 months: the first year of the reference has no sum')
            if first + Y in its['its'] and start <= first + Y <= end and K < 12 and reason == 0:
                tags.add('the sum of the last half year is in the reference and not in the list')
            t = its['t']
            if reason:
                continue
            tags.add(f'{months}: {"in" if its["inside"] else "outside"} the reference')
            if t == 0:
                tags.add(f'{months}: t is 0')
            else:
                sign = 'above' if t > 0 else 'below'
                if abs(t) < Fraction(1, 100) and its['r'] > 0:
                    other = scored(its['L'], Fraction(0), its['s'], q['a'], q['b'], q['far'])[0]
                    if other != (index, cut):
                        tags.add('t is not 0 but below 1/100, and t = 0 would give another entry')
                        if abs(t) < Fraction(1, 10**6):
                            tags.add('t is not 0 but below a millionth, and t = 0 would give another entry')
                tags.add(f'{months}: t is {sign} 0')
                if abs(t) < Fraction(1, 10**8):
                    tags.add(f't is nearer than 10^-8 to 0, {sign}')
                if abs(t) <= Fraction(1, 10**6):
                    tags.add('t is not 0, and nearer to 0 than a millionth')
                if 1 - abs(t) < Fraction(1, 10**4):
                    tags.add(f't is nearer than 10^-4 to {1 if t > 0 else -1}')
                r = its['r']
                tags.add(f'r is {"0" if r == 0 else "above 0" if r > 0 else "below 0"}, t {sign} 0')
                if r and abs(r) < Fraction(1, 10**2):
                    tags.add(f'r is nearer than 1/100 to 0, {"above" if r > 0 else "below"} it')
                if its['inside'] and r <= 0:
                    tags.add('a sum of the reference is beyond its own curve')
            tags.add('the index is ' + ('above 0' if index > 0 else 'below 0' if index < 0 else '0'))
            side = 'above' if index > 0 else 'below'
            if its['r'] <= 0:
                tags.add(f'cut, as z is infinite, {side}')
                continue
            if cut:
                tags.add(f'cut, and z is a number, {side}')
            if abs(its['k']) == its['far']:
                tags.add(f'k is {"far" if index > 0 else "-far"}, not cut')
            if abs(its['k']) == its['far'] + 1:
                tags.add(f'k is one beyond {"far" if index > 0 else "-far"}, cut')
            for j, away in its['edges'].items():
                if abs(away) <= NEAR:
                    tags.add('reason 5 is allowed, E is ' + ('below' if away > 0 else 'above') + ' the edge')
                    if j in (its['far'] + 1, -its['far']):
                        tags.add('reason 5 is allowed at the edge of ' + ('far + 1' if j > 0 else '-far'))
                elif abs(away) <= 4 * NEAR:
                    tags.add('an edge is from 10^-12 to 4 · 10^-12 away, E is ' + ('below' if away > 0 else 'above') + ' it')
            if len(its['edges']) < 2 and 'E' in its:
                for j in (its['far'] + 2, -its['far'] - 1):
                    if abs(edge(Fraction((2 * j - 1) * q['b'], 2 * q['a'])) - its['E']) <= NEAR:
                        tags.add('nearer than 10^-12 to an edge beyond those of the rule')


MONTHS = ('1 month', '3 months', '12 months')
CASES = [
    'Y is 1', 'Y is 200', 'first is 1', 'first is 9,000', 'from is 1', 'to is 9,999', 'least is 4', 'least is 200', 'a is 1', 'a is 1,000', 'b is 1', 'b is 1,000', 'far is 1', 'far is the largest that is allowed',
    f'a month is {-V:,}', f'a month is {V:,}', 'a month is missing', 'no month is missing', 'all months are missing', 'the reference begins before the series', 'the reference ends after the series',
    'the reference is before the series', 'the reference is after the series', 'the reference is one year', 'the reference has the last half year', 'the reference is shorter than the series on both sides',
    *[f'{months}: reason {n}' for months in MONTHS for n in range(5)], *[f'reasons {i} and {j} both hold' for i, j in ((1, 2), (1, 3), (1, 4), (2, 3), (2, 4))],
    *[f'3 months: one month is missing, the {which}' for which in ('first', 'one in the middle', 'last')], *[f'12 months: one month is missing, the {which}' for which in ('first', 'one between', 'last')],
    'm is `least`', 'm is one below `least`', 'm is 0', '12 months: the first year of the reference has no sum', 'the sum of the last half year is in the reference and not in the list',
    *[f'{months}: {where} the reference' for months in MONTHS for where in ('in', 'outside')], *[f'{months}: t is {what}' for months in MONTHS for what in ('0', 'above 0', 'below 0')],
    't is nearer than 10^-8 to 0, above', 't is nearer than 10^-8 to 0, below', 't is not 0, and nearer to 0 than a millionth', 't is not 0 but below 1/100, and t = 0 would give another entry', 't is not 0 but below a millionth, and t = 0 would give another entry', 't is nearer than 10^-4 to 1', 't is nearer than 10^-4 to -1',
    *[f'r is {what}, t {sign} 0' for what in ('0', 'above 0', 'below 0') for sign in ('above', 'below')], 'r is nearer than 1/100 to 0, above it', 'r is nearer than 1/100 to 0, below it', 'a sum of the reference is beyond its own curve',
    'the index is above 0', 'the index is below 0', 'the index is 0', *[f'cut, {how}, {side}' for how in ('as z is infinite', 'and z is a number') for side in ('above', 'below')],
    'k is far, not cut', 'k is -far, not cut', 'k is one beyond far, cut', 'k is one beyond -far, cut', 'reason 5 is allowed, E is below the edge', 'reason 5 is allowed, E is above the edge',
    'reason 5 is allowed at the edge of far + 1', 'reason 5 is allowed at the edge of -far', 'an edge is from 10^-12 to 4 · 10^-12 away, E is below it', 'an edge is from 10^-12 to 4 · 10^-12 away, E is above it',
    'nearer than 10^-12 to an edge beyond those of the rule']


# ------------------------------------------------ faults

def put(**arguments):
    return lambda r, q: q.update(arguments)


def of_length(change):
    def inside(r, q):
        size = change(len(q['v']) // 12)
        q['v'] = (q['v'] * (size // len(q['v']) + 1))[:size]
    return inside


def a_month(value, where):
    def change(r, q):
        v = q['v'] = list(q['v']) or [0]
        free = [i for i in range(len(v)) if not q['from'] <= q['first'] + i // 12 <= q['to']] if where else [*range(len(v))]
        v[r.choice(free or [len(v) - 1])] = value
    return change


FAULTS = [
    *[('Size', what, of_length(change)) for what, change in (('no month', lambda Y: 0), ('6 months', lambda Y: 6), ('whole years', lambda Y: 12 * Y), ('one month too few', lambda Y: 12 * Y + 5), ('one month too many', lambda Y: 12 * Y + 7), ('201 years', lambda Y: 2_418))],
    *[('Year', f'{name} {v:,}', put(**{name: v})) for name, v in (('first', 0), ('first', 9_001), ('from', 0), ('to', 10_000))], ('Year', 'from is to + 1', lambda r, q: q.update({'from': q['to'] + 1} if q['to'] < 9_999 else {'to': q['from'] - 1} if q['from'] > 1 else {'from': 9, 'to': 8})),
    ('Year', 'from and to are 10,000', put(**{'from': 10_000, 'to': 10_000})), ('Year', 'from and to are 0', put(**{'from': 0, 'to': 0})),
    *[('Balance', f'a month is {v:,}{", outside the reference" if where else ""}', a_month(v, where)) for v in (-V - 1, V + 1) for where in (False, True)],
    ('Least', 'least 3', put(least=3)), ('Least', 'least 201', put(least=201)), *[('Scale', f'{name} {v:,}', put(**{name: v})) for name in 'ab' for v in (0, 1_001)],
    ('Far', 'far 0', put(far=0)), ('Far', 'far is one too large', lambda r, q: q.update(far=8 * q['a'] // q['b'] + 1)), ('Far', 'no far is small enough', lambda r, q: q.update(a=1, b=9, far=1))]
ORDER = ('Size', 'Year', 'Balance', 'Least', 'Scale', 'Far')


def plans():
    """What is built in to be refused, in 2,000 questions: (name, cases, changes)."""
    found = []
    for name, what, change in FAULTS:
        found += [(name, (f'refused, {name}: {what}',), (change,))] * 21
    for one, two in combinations(ORDER, 2):
        first, second = ([fault for fault in FAULTS if fault[0] == name] for name in (one, two))
        if one == 'Size':                                # so that the fault of a month stays
            first = [fault for fault in first if fault[1] != 'no month']
        if (one, two) == ('Scale', 'Far'):
            second = [fault for fault in second if fault[1] == 'far 0']
        if (one, two) == ('Size', 'Balance'):
            second = [(two, '', lambda r, q: q.update(v=[V + 1] * len(q['v'])))]
        for i in range(21):
            found.append((one, (f'refused, {one} before {two}',), (first[i % len(first)][2], second[i % len(second)][2])))
    random.Random(1).shuffle(found)
    return found


PLANS = plans()
REFUSED = list(dict.fromkeys(tag for _, tags, _ in PLANS for tag in tags))
ALL_CASES = CASES + REFUSED


def made(seed, count):
    refused = accepted = 0
    for turn in range(count):
        r = random.Random(f'{seed} {turn}')
        spoiled = (turn + 1) * len(PLANS) // 2_000 > turn * len(PLANS) // 2_000
        q = make(r, turn if spoiled else accepted)
        if spoiled:
            name, tags, changes = PLANS[refused % len(PLANS)]
            refused += 1
            for change in reversed(changes):             # the first of two is put in last
                change(r, q)
            yield {'question': 'spei', **q}, set(tags), {'refused': name}
            continue
        accepted += 1
        tags = set()
        found, seen = expected(q)
        look(tags, q, found, seen)
        yield {'question': 'spei', **q}, tags, found


def questions(seed, count, answer=None):
    if answer is None:
        from spei import answer
    for q, tags, _ in made(seed, count):
        yield q, answer(q), tags


def large(seed):
    r = random.Random(f'large {seed}')
    usual = {'first': 1_901, 'from': 1_901, 'to': 2_101, 'least': 4, 'a': 100, 'b': 1, 'far': 800}

    def rain(years, size=60_000):
        return [int(r.gauss(0, size)) for _ in range(12 * years + 6)]

    for name, v, more in (
            ('21 years, all in the reference', rain(21), {'to': 1_921}), ('100 years, a reference of 21', rain(100), {'from': 1_991, 'to': 2_011, 'a': 1_000, 'far': 3_000}),
            ('200 years, all but Januaries alike, `least` 200', [each if i % 12 == 0 else 0 for i, each in enumerate(rain(200))], {'least': 200, 'far': 300}),
            ('60 years of large numbers', [r.choice([V, -V, r.randint(-V, V)]) for _ in range(726)], {})):
        q = {'v': v, **usual, **more}
        yield name, {'question': 'spei', **q}, expected(q)[0]


def main():
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    from spei import answer
    reached = Counter()
    for q, tags, wanted in made(seed, count):
        got = answer(q)
        if got != wanted:
            sys.exit(f'DIFFERS: {q}\nspei.py {got}\nmade_up.py {wanted}')
        if write:
            print(json.dumps([q, got]))
        reached.update(tags)
    if write:
        return
    few = 0
    for name in ALL_CASES + sorted(set(reached) - set(ALL_CASES)):
        low = name in ALL_CASES and reached[name] * 2_000 < 20 * count
        few += low
        print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in ALL_CASES else '  (not in the list)'))
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
