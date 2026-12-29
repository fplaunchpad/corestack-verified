"""Scores of a season against past years: a plain program for the words of
experiments/coverage/images/rule_7.md.

Every number is a whole number or a fraction; there is no floating-point number. `None` is the
mark for missing. `Refused` is raised where the rule refuses a question, with the name of the
refusal. `answer` takes a question as a dictionary, which README.md describes, and gives its
answer as one.

In the part on the gamma method a real number stands between two whole numbers `low` and
`high`, counted in units of 2^-p. Every step rounds `low` down and `high` up.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, factorial, floor, isqrt

BILLION = 10**9
LAST = 84_005                                            # the largest end of a window


class Refused(Exception):
    pass


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def no_question_if(bad, why):
    """What the rule calls no question at all is no refusal either."""
    if bad:
        raise ValueError(why)


def one_of(word, words):
    no_question_if(word not in words, f'{word!r} is none of {words}')


def outside(v, low, high):
    return not low <= v <= high


def nearest(v):
    return floor(v + Fraction(1, 2))


def is_no_window(window):
    d, e = window
    return outside(d, 0, LAST) or outside(e, 0, LAST) or outside(e - d, 1, 366)


def are_no_days(days):
    return any(outside(day, 0, LAST - 1) for day in days) or any(b <= a for a, b in zip(days, days[1:]))


# ------------------------------------------------ section 2: rain against past years

def rain(weights, days, now, past, method, least, spread, flat, a, b):
    """`days` is a list of (day, the rain of each cell)."""
    x, totals = totals_of_rain(weights, days, now, past, method, least, spread, flat, a, b)
    there = [p for p in totals if p is not None]
    wet = [p for p in there if p > 0]
    if method == 'deviation':
        score, reason = score_by_deviation(x, totals, least, spread, flat, a, b)
    else:
        score, reason = None, reason_of_rain(x, totals, wet, least)
        if reason == 0:
            score = Gamma(x, totals).score(a, b)
            reason = 5 if score is None else 0
    return {'score': score, 'reason': reason, 'there': len(there), 'wet': len(wet)}


def totals_of_rain(weights, days, now, past, method, least, spread, flat, a, b):
    """The refusals, and then the total of `now` and those of the past windows."""
    one_of(method, ('gamma', 'deviation'))
    refuse_rain(weights, days, now, past, least, spread, flat, a, b)
    return totals_of({day: None if None in cells else sum(w * v for w, v in zip(weights, cells)) for day, cells in days}, now, past)


def refuse_rain(weights, days, now, past, least, spread, flat, a, b, fine=1):
    one_of(spread, ('n', 'n-1'))
    one_of(flat, ('none', 'zero'))
    no_question_if(any(len(cells) != len(weights) for _, cells in days), 'a day without one rain for each cell')
    refuse_if(outside(len(weights), 1, 1_000) or len(days) > 84_005 or outside(len(past), 1, 200), 'Size')
    refuse_if(any(is_no_window(window) for window in [now, *past]), 'Window')
    refuse_if(are_no_days([day for day, _ in days]), 'Day')
    refuse_if(any(v is not None and outside(v, 0, 10**7) for _, cells in days for v in cells), 'Rain')
    refuse_if(any(outside(w, 1, BILLION) for w in weights), 'Weight')
    refuse_if(outside(least, 2, 200), 'Least')
    refuse_if(outside(a, 1, BILLION) or outside(b, 1, BILLION) or a > 1_000 * b or outside(fine, 1, 10**12), 'Scale')


def totals_of(of_day, now, past):
    """`of_day` has the rain of each day, or None. Windows that are the same are added up once."""
    found = {}
    for window in {tuple(now), *map(tuple, past)}:
        its = [of_day.get(day) for day in range(*window)]
        found[window] = None if None in its else sum(its)
    return found[tuple(now)], [found[tuple(window)] for window in past]


def reason_of_rain(x, totals, used, least):
    """`used` are the wet totals for `gamma`, and all of them for `deviation`."""
    if x is None:
        return 1
    if None in totals:
        return 2
    if len(used) < least:
        return 3
    return 4 if len(set(used)) == 1 else 0


def score_by_deviation(x, totals, least, spread, flat, a, b):
    """The score or None, and the reason."""
    reason = reason_of_rain(x, totals, totals, least)
    if reason == 4 and flat == 'zero':
        return 0, 0
    return (None, reason) if reason else (deviation(x, totals, spread, a, b), 0)


def deviation(x, totals, spread, a, b):
    """With n past totals and their sum s, z = (n · x - s) / √(n · Σp² - s²) for `n`, and that
    times √((n - 1) / n) for `n-1`. So 4 · (z · a / b)² is a fraction. From it comes the largest
    whole j ≤ 2 · z · a / b, and k ≤ z · a / b + 1/2 says 2k - 1 ≤ j."""
    n, s = len(totals), sum(totals)
    distance = n * x - s
    square = Fraction(4 * distance**2 * a**2, (n * sum(p * p for p in totals) - s**2) * b**2)
    if spread == 'n-1':
        square *= Fraction(n - 1, n)
    j = isqrt(floor(square))
    if distance < 0:
        j = -j if j**2 == square else -j - 1
    return (j + 1) // 2


# ------------------------------------------------ section 2b: the mean of the scores of the cells

def cells(weights, days, now, past, least, spread, flat, short, fine, a, b):
    """`days` is a list of (day, the rain of each cell)."""
    one_of(short, ('leave', 'none'))
    refuse_rain(weights, days, now, past, least, spread, flat, a, b, fine)
    weight = top = flat_weight = 0                       # K, S and the weight of the flat cells
    for i, w in enumerate(weights):
        x, totals = totals_of({day: its[i] for day, its in days}, now, past)
        score, _ = score_by_deviation(x, totals, least, spread, flat, fine, 1)
        if score is not None:
            weight += w
            top += w * score
        if reason_of_rain(x, totals, totals, least) == 4:
            flat_weight += w
    mean, reason = None, 0
    if weight == 0:
        reason = 1
    elif short == 'none' and weight < sum(weights):
        reason = 2
    else:
        mean = nearest(Fraction(top, fine * weight) * a / b)
    return {'mean': mean, 'reason': reason, 'weight': weight, 'flat': flat_weight}


# ------------------------------------------------ four functions between bounds

def down(top, under):
    return top // under


def up(top, under):
    return -(-top // under)


def bounds_of_area_tangent(top, under, p):
    """artanh(top / under) for 0 ≤ top / under ≤ 1/3, by z + z³/3 + z⁵/5 + ...

    Each power is at most 1/9 of the one before, so what follows a power of at most one unit
    is less than one unit."""
    low = low_power = (top << p) // under
    high = high_power = up(top << p, under)
    n, top, under = 1, top * top, under * under
    while high_power > 1:
        n += 2
        low_power, high_power = down(low_power * top, under), up(high_power * top, under)
        low, high = low + low_power // n, high + up(high_power, n)
    return low, high + 1


@lru_cache(maxsize=None)
def bounds_of_ln_2(p):
    return tuple(2 * v for v in bounds_of_area_tangent(1, 3, p))


def bounds_of_ln(top, under, p):
    """ln(top / under) for two whole numbers above 0.

    The fraction is 2^k · r with r from 2/3 to 4/3, and ln r = 2 · artanh((r - 1) / (r + 1)),
    where (r - 1) / (r + 1) is from -1/5 to 1/7."""
    k = top.bit_length() - under.bit_length()
    top, under = top << max(0, -k), under << max(0, k)   # the fraction is above 1/2 and below 2
    if 3 * top > 4 * under:
        k, under = k + 1, 2 * under
    elif 3 * top < 2 * under:
        k, top = k - 1, 2 * top
    low, high = (2 * v for v in bounds_of_area_tangent(abs(top - under), top + under, p))
    if top < under:
        low, high = -high, -low
    twos = [k * v for v in bounds_of_ln_2(p)]
    return low + min(twos), high + max(twos)


def bounds_of_exp(low, high, p, more=1):
    """(L, H) with L ≤ more_low · e^v · 2^p ≤ more_high · e^v · 2^p ≤ H for every v from low to
    high. `more` is a pair (more_low, more_high) of whole numbers from 0 on, or one for both.

    Each end is v = k · ln 2 + r, with r not much more than from 0 to ln 2. The series
    1 + r + r²/2 + ... ends where a term is at most one unit and each later one is less than
    half of the one before it. So the rest is less than one unit. A lower bound of r below 0
    comes from the rounding alone, and there e^r ≥ 1 + r."""
    unit = 1 << p
    twos = bounds_of_ln_2(p)
    results = []
    for v, factor, divide in zip((low, high), more if isinstance(more, tuple) else (more, more), (down, up)):
        if v < -4 * p * unit:                            # e^v · 2^p < 2^(-4p), and a multiple of ln 2 so large is not exact
            results.append(divide(factor, 1 << 4 * p) if divide is up else 0)
            continue
        k = v // twos[v >= 0]
        r = v - (max if divide is down else min)(k * two for two in twos)
        total = term = unit
        n = 0
        if r < 0:
            total, term = unit + r, 0
        while term > (0 if divide is down else 1) or 2 * r > (n + 1) * unit:
            n += 1
            term = divide(term * r, unit * n)
            total += term
        total = factor * (total if divide is down else total + 1)
        if k < -total.bit_length() - 1:                  # less than one unit
            k = -total.bit_length() - 1
        results.append(total << k if k >= 0 else divide(total, 1 << -k))
    return tuple(results)


@lru_cache(maxsize=None)
def bounds_of_root_of_two_pi(p):
    """π = 16 · arctan(1/5) - 4 · arctan(1/239) (Machin). In the series of an arctangent the
    signs alternate and the terms shrink, so the sum lies between two partial sums. Each term
    is rounded by less than one unit."""
    def arctan(n):
        power, total, k = (1 << p) // n, 0, 0            # the power is below the true one by less than 1 unit
        while power:
            total += (-1)**k * (power // (2 * k + 1))
            k, power = k + 1, power // (n * n)
        return total - 2 * k - 2, total + 2 * k + 2

    five, more = arctan(5), arctan(239)
    low, high = 16 * five[0] - 4 * more[1], 16 * five[1] - 4 * more[0]
    return isqrt(2 * low << p), isqrt(2 * high << p) + 1


def bounds_of_normal(top, under, p):
    """N(top / under), with under above 0.

    N(-e) = 1 - N(e). For e > 0, N(e) = 1/2 + e^(-e²/2) / √(2π) · (e + e³/3 + e⁵/(3·5) + ...):
    both sides are 1/2 at 0 and have the same slope. All terms are above 0. The sum ends where
    a term is at most one unit and each later one is less than half of the one before it.
    For a large e, 1 - N(e) ≤ e^(-e²/2)."""
    unit = 1 << p
    if top == 0:
        return unit // 2, unit // 2
    square, below = top * top, under * under
    size = 2 * below
    small, large = bounds_of_exp(down(-square << p, size), up(-square << p, size), p)
    if square > 2 * p * below:                           # e²/2 > p, so e^(-e²/2) is less than one unit
        low, high = unit - large, unit
    else:
        low_term, high_term = down(abs(top) << p, under), up(abs(top) << p, under)
        low, high, n = low_term, high_term, 1
        while high_term > 1 or 2 * square > (n + 2) * below:
            n += 2
            low_term, high_term = down(low_term * square, below * n), up(high_term * square, below * n)
            low, high = low + low_term, high + high_term
        high += 1
        root = bounds_of_root_of_two_pi(p)
        low, high = unit // 2 + low * small // root[1], unit // 2 + up(high * large, root[0])
        high = min(high, unit)
    return (low, high) if top > 0 else (unit - high, unit - low)


# ------------------------------------------------ the gamma distribution between bounds

MORE = 16                                                # bits that `by_the_curve` works with beyond those asked for


def bounds_of_gamma(shape, y, s, p):
    """P(α, y), the share of the integral of t^(α - 1) · e^(-t) that lies between 0 and y, for
    α = shape / 2^s > 0 and y / 2^s ≥ 0. Neither way needs the function Γ."""
    if y <= 0:
        return 0, 0
    terms = terms_of_the_curve(shape, s, p + MORE)
    return by_the_curve(shape, y, s, p, terms) if terms else by_the_series(shape, y, s, p)


def by_the_series(shape, y, s, p):
    """The integral from 0 to y is y^α · e^(-y) · S(y) with S(y) = 1/α + y/(α(α+1)) + ...

    (differentiate). For X above α - 1 the integral from X on is at most
    X^α · e^(-X) / (X - max(α, 1) + 1): for α ≥ 1, t^(α-1) ≤ X^(α-1) · e^((α-1)(t/X - 1)), and
    for α < 1, t^(α-1) ≤ X^(α-1). So with X above y

        P(α, y) = (y/X)^α · e^(X - y) · S(y) / (S(X) + T),   0 ≤ T ≤ 1 / (X - max(α, 1) + 1).

    X is α + √(2αL) + L with L about p · ln 2, where the integral from X on is less than e^(-L)
    of the whole. That is only a good choice: the bounds hold for every X. For y above X,
    P(α, y) lies between P(α, X) and 1."""
    p += 24 + max(0, (shape >> s).bit_length())
    unit, one = 1 << p, 1 << s
    far = 7 * p // 10 + 10
    end = (shape >> s) + 1 + isqrt(2 * ((shape >> s) + 1) * far) + 1 + far
    all_low, all_high = sum_of_series(shape, end << s, s, p)
    all_high += up(one << p, (end << s) - max(shape, one) + one)
    if y >= end << s:
        low, high = down(all_low << p, all_high), unit
    else:
        low, high = sum_of_series(shape, y, s, p)
        ln = bounds_of_ln(y, end << s, p)
        rest = ((end << s) - y) << p
        low, high = bounds_of_exp(down(shape * ln[0] + rest, one), up(shape * ln[1] + rest, one), p, (low, high))
        low, high = low // all_high, min(unit, up(high, all_low))
    back = 1 << p - (p - 24 - max(0, (shape >> s).bit_length()))
    return down(low, back), up(high, back)


def sum_of_series(shape, y, s, p):
    """S(y). It ends where a term is at most one unit and each later one is less than half of
    the one before it."""
    one = 1 << s
    low = low_term = (one << p) // shape
    high = high_term = up(one << p, shape)
    under = shape
    while high_term > 1 or 2 * y > under:
        under += one
        low_term = low_term * y // under
        high_term = -(-high_term * y // under)
        low += low_term
        high += high_term
    return low, high + 1


def terms_of_the_curve(shape, s, p):
    """The j for `by_the_curve`, or None when that way has no bounds as close as one unit."""
    if shape < 10_000 << s or 44 * shape < 1_000 * (p + 10) << s:
        return None
    # the largest j is 100; `rest` is (32/3) · 8^j · j! / α^j in units
    rest = Fraction(32 << p, 3)
    alpha = Fraction(shape, 1 << s)
    for j in range(1, 101):
        rest = ceil(rest * 8 * j / alpha)
        if rest <= 1:
            return j
    return None


@lru_cache(maxsize=None)
def factors_of_the_curve(count):
    """c₀, c₁, ... of `by_the_curve`. b are the coefficients of s = h + b₂h² + ..., from
    s · s' = h · (1 + s), and c those of h / s."""
    b = [Fraction(0), Fraction(1)]
    for n in range(2, count + 2):
        b.append(b[n - 1] / (n + 1) - sum(b[i] * b[n + 1 - i] for i in range(2, n)) * Fraction(1, 2))
    c = [Fraction(1)]
    for n in range(1, count):
        c.append(-sum(b[i + 1] * c[n - i] for i in range(1, n + 1)))
    return c


def by_the_curve(shape, y, s, p, j):
    """For α from 10,000 on, also for one of 45 digits.

    *Another variable.* With t = α(1 + s) the integrand is, but for a constant factor,
    e^(-α(s - ln(1 + s))) ds / (1 + s). Let h have the sign of s and h²/2 = s - ln(1 + s).
    Then h dh = s ds / (1 + s), and the integrand is e^(-αh²/2) · f(h) dh with f(h) = h / s.

    *The series of f.* From s · s' = h(1 + s): (n + 1)bₙ = bₙ₋₁ - (n + 1)/2 · Σ bᵢbₙ₊₁₋ᵢ over
    i = 2 ... n - 1. Take all signs as plus. That gives larger numbers Bₙ, and U = B₂h² + ...
    has h · U = ∫ h(h + U) dh + U²/2. For a partial sum with U ≤ c · h² on 0 ≤ h ≤ 1/2 the next
    has U ≤ h² · (1/3 + c · h/4 + c² · h/2), as U/h² grows with h. For c = 1/2 and h ≤ 1/2 that
    is 11/24 · h², again at most c · h². So the series of s converges for every complex h with
    |h| ≤ 1/2, there |s/h - 1| ≤ |h|/2 ≤ 1/4 and |f| ≤ 4/3. By Cauchy |cₖ| ≤ 4/3 · 2^k, and for
    |h| ≤ 1/4 the terms from K on add up to at most 8/3 · |2h|^K.

    *Integrals.* With v = h · √α let Jₖ = ∫ h^k e^(-v²/2) dv from minus infinity to v₀, which
    belongs to s = y/α - 1. Then J₀ = √(2π) · N(v₀), J₁ = -e^(-v₀²/2) / √α and
    Jₖ = -h₀^(k-1) · e^(-v₀²/2) / √α + (k - 1) / α · Jₖ₋₂. P(α, y) is the sum of cₖ · Jₖ over k < K,
    divided by the same sum with v₀ infinite. The numbers p and j here are those with MORE bits.

    *What is left out*, in both sums, with K = 2j + 1:
    - for |h| ≤ 1/4 at most √α · 8/3 · ∫ |2h|^K e^(-αh²/2) dh = 32/3 · 8^j · j! / α^j / √α. The j
      of `terms_of_the_curve` makes that less than one unit;
    - for |h| > 1/4, f ≤ 4|h| for h > 0, where s ≥ h, and f ≤ 32/7 · |h| for h < 0, where
      |s| ≥ 1/4 - 1/32. That is less than 5/√α · e^(-α/32) on each side;
    - for |h| > 1/4 a term of the sum is at most 4/3 · |4h|^K, and |4h|^K ≤ e^(K(16h² - 1)/2).
      With K ≤ 201 < α/32 its integral is at most (8/α) · e^(-α/32), so all terms together are less
      than 201 · 4/3 · 8/√α · e^(-α/32) < 22 · e^(-α/32) on each side.
    The last two are less than one unit, as 64 · e^(-α/32) < 2^(6 - 44α/1000) ≤ 2^(-p - 4).

    *Far away.* P(α, y) ≤ e^(-v₀²/2) for y < α, and 1 - P(α, y) ≤ e^(-v₀²/2) for y > α (Chernoff).
    This serves where v₀²/2 ≥ 0.7p. Elsewhere v₀²/2 < 0.7p < 0.0308α < α/32, so |h₀| < 1/4."""
    outer, p = p, p + MORE
    unit, one = 1 << p, 1 << s
    # half = v₀²/2 = α · (y/α - 1 - ln(y/α)), in units of 2^-2p so that its root is good
    fine = 2 * p
    more = (shape >> s).bit_length() + 1
    ln = bounds_of_ln(y, shape, fine + more)
    half = [down(((y - shape) << fine + more) - shape * ln[1], one << more), up(((y - shape) << fine + more) - shape * ln[0], one << more)]
    half[0] = max(half[0], 0)
    tail = Span(*bounds_of_exp(down(-half[1], unit), up(-half[0], unit), p), p)
    if 10 * half[0] >= 7 * p << fine:
        low, high = (0, tail.high) if y < shape else (unit - tail.high, unit)
    else:
        ends = isqrt(2 * half[0]), isqrt(2 * half[1]) + 1
        v = Span(*ends, p) if y >= shape else Span(-ends[1], -ends[0], p)
        root = Span(*bounds_of_root_of_two_pi(p), p)
        step = Span(isqrt((one << 2 * p) // shape), isqrt(up(one << 2 * p, shape)) + 1, p)
        h, slope, inverse = v * step, tail * step, Fraction(one, shape)
        whole = [root, Span(0, 0, p)]
        part = [root * Span(bounds_of_normal(v.low, unit, p)[0], bounds_of_normal(v.high, unit, p)[1], p), -slope]
        for n in range(2, 2 * j + 1):
            slope = slope * h
            whole.append(whole[n - 2].times((n - 1) * inverse))
            part.append(part[n - 2].times((n - 1) * inverse) - slope)
        top = under = Span(-3, 3, p)                     # what is left out
        for c, one_part, one_whole in zip(factors_of_the_curve(20 * (j // 10 + 1) + 1), part, whole):
            top, under = top + one_part.times(c), under + one_whole.times(c)
        low, high = max(0, down(top.low << p, under.high)), min(unit, up(max(0, top.high) << p, under.low))
    return low >> p - outer, up(high, 1 << p - outer)


class Span:
    """All numbers from low to high, in units of 2^-p."""

    def __init__(self, low, high, p):
        self.low, self.high, self.p = low, high, p

    def __neg__(self):
        return Span(-self.high, -self.low, self.p)

    def __add__(self, other):
        return Span(self.low + other.low, self.high + other.high, self.p)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        ends = [u * v for u in (self.low, self.high) for v in (other.low, other.high)]
        return Span(min(ends) >> self.p, up(max(ends), 1 << self.p), self.p)

    def times(self, c):
        """c is an exact fraction."""
        ends = self.low * c.numerator, self.high * c.numerator
        return Span(min(ends) // c.denominator, up(max(ends), c.denominator), self.p)


# ------------------------------------------------ the gamma method

CUT = Fraction(1, 10**6)
NEAR = Fraction(1, 10**12)
MOST = 5_000                                             # bits. The first 96 were enough for all made-up questions


class Gamma:
    """The score of one total x against the past totals, not all equal among the wet ones."""

    def __init__(self, x, totals):
        self.x, self.wet = x, [p for p in totals if p > 0]
        self.dry = Fraction(len(totals) - len(self.wet), len(totals))
        self.known = {}

    def shape(self, p):
        """(low, high, s): α in units of 2^-s, with an error of about α · 2^-p.

        w · g = ln(m^w / the product of the wet totals), one logarithm of an exact fraction R
        above 1. ln R is more than (R - 1) / R, which says how fine a unit has to be. α falls
        when g grows."""
        w, total = len(self.wet), sum(self.wet)
        product = 1
        for v in self.wet:
            product *= v
        top, under = total**w, w**w * product
        size = max(0, top.bit_length() - (top - under).bit_length() + 1)
        q = p + size + w.bit_length() + 4
        low, high = (Fraction(v, w << q) for v in bounds_of_ln(top, under, q))
        s = p + 8
        root_low = Fraction(isqrt(floor((1 + 4 * low / 3) * 4**s)), 1 << s)
        root_high = Fraction(isqrt(floor((1 + 4 * high / 3) * 4**s)) + 1, 1 << s)
        # with the larger g both the larger root and the smaller 1/g stand in α: each bound takes the worse of both
        return floor((1 + root_low) / (4 * high) * 2**s), ceil((1 + root_high) / (4 * low) * 2**s), s

    def share(self, p):
        """H between two fractions.

        P(α, y) grows with y and falls when α grows: a gamma variable of the shape α + d is the
        sum of one of the shape α and one that is above 0. So the lower bound takes the largest
        α and the smallest α · x / m, and the upper bound the other two."""
        if p not in self.known:
            low = high = Fraction(0)
            if self.x > 0:
                ratio = Fraction(self.x * len(self.wet), sum(self.wet))
                more = max(0, ratio.denominator.bit_length() - ratio.numerator.bit_length())
                rough = self.shape(8)
                small, large, s = self.shape(p + 8 + more + (rough[1] >> rough[2]).bit_length() // 2)
                low = Fraction(bounds_of_gamma(large, floor(small * ratio), s, p)[0], 1 << p)
                high = Fraction(bounds_of_gamma(small, ceil(large * ratio), s, p)[1], 1 << p)
            self.known[p] = tuple(max(CUT, min(1 - CUT, self.dry + (1 - self.dry) * v)) for v in (low, high))
        return self.known[p]

    def side(self, k, a, b, p):
        """1 when N(e) ≤ H for the e of k, -1 when not, 0 when the bounds do not tell."""
        e = Fraction((2 * k - 1) * b, 2 * a)
        if abs(e) >= 5:                                  # N(-5) < 3 · 10^-7, and H is not below 10^-6
            return 1 if e < 0 else -1
        low, high = self.share(p)
        small, large = bounds_of_normal(e.numerator, e.denominator, p)
        return 1 if Fraction(large, 1 << p) <= low else -1 if Fraction(small, 1 << p) > high else 0

    def score(self, a, b):
        """The largest k with N(e) ≤ H. The bounds are made closer until they decide. If they
        have not at MOST bits, N(e) and H are nearer than 10^-12 for sure, and the rule lets the
        answer be None with the reason 5."""
        p = 96
        while p <= MOST:
            first, last = -ceil(Fraction(5 * a, b)) - 1, ceil(Fraction(5 * a, b)) + 1       # first holds, last does not
            while last - first > 1:
                middle = (first + last) // 2
                side = self.side(middle, a, b, p)
                if side == 0:
                    break
                first, last = (middle, last) if side > 0 else (first, middle)
            else:
                return first
            p *= 2
        return None

    def is_near(self, a, b):
        """Whether some k has |N(e) - H| ≤ 10^-12. N(e) grows with k, so only the last k that
        holds and the first that does not can be so near."""
        k = self.score(a, b)
        if k is None:
            return True
        return any(self.is_within(Fraction((2 * j - 1) * b, 2 * a)) for j in (k, k + 1))

    def is_within(self, e):
        if abs(e) >= 5:                                  # N(-5) < 3 · 10^-7, and H is not below 10^-6
            return False
        p = 96
        while True:
            low, high = self.share(p)
            small, large = (Fraction(v, 1 << p) for v in bounds_of_normal(e.numerator, e.denominator, p))
            if max(large - low, high - small) <= NEAR:
                return True
            if small - high > NEAR or low - large > NEAR:
                return False
            if p > MOST:
                raise ArithmeticError('a distance of 10^-12, as far as can be seen')
            p *= 2

    def is_unusual(self):
        """Whether α is below 1 or above 10,000. It is neither of the two, as g would be a
        fraction, and ln R is none for a fraction R other than 1."""
        p = 32
        while True:
            low, high, s = self.shape(p)
            if high < 1 << s or low > 10_000 << s:
                return True
            if low > 1 << s and high < 10_000 << s:
                return False
            p *= 2


def may_be_undecided(question):
    """Whether the rule lets a program answer `M` with reason 5 here."""
    if question['question'] != 'rain' or question['method'] != 'gamma':
        return False
    arguments = {name: v for name, v in question.items() if name != 'question'}
    try:
        x, totals = totals_of_rain(**arguments)
    except Refused:
        return False
    if reason_of_rain(x, totals, [p for p in totals if p], question['least']):
        return False
    its = Gamma(x, totals)
    return x > 0 and its.is_unusual() or its.is_near(question['a'], question['b'])


# ------------------------------------------------ section 3: greenness against past years

def greenness(weights, images, pixels, windows, inside, third, lo, hi, zero, clouds, figure, past_clouds, least, flat, one, gone, round,
              a, b):
    """`images` are the first days. `pixels` has for each pixel and each image (red, near
    infrared, third band, quality)."""
    if isinstance(inside, str):
        one_of(inside, ('start',))
    for word, words in ((third, ('shortwave', 'green')), (zero, ('none', 'zero')), (clouds, ('last', 'never', 'all')),
                        (figure, ('largest', 'mean')), (past_clouds, ('count', 'leave')), (flat, ('none', 'zero')),
                        (one, ('other', 'none')), (gone, ('leave', 'zero', 'always')), (round, ('down', 'nearest'))):
        one_of(word, words)
    no_question_if(len(weights) != len(pixels) or any(len(pixel) != len(images) for pixel in pixels), 'lists of different length')
    refuse_if(len(images) > 5_000 or outside(len(pixels), 1, 1_000) or outside(len(windows), 1, 200)
              or len(pixels) * len(images) > 1_000_000, 'Size')
    refuse_if(any(is_no_window(window) for window in windows) or inside != 'start' and outside(inside, 1, 8), 'Window')
    refuse_if(are_no_days(images), 'Day')
    refuse_if(any(v is not None and outside(v, -32_768, 32_767) for pixel in pixels for *bands, _ in pixel for v in bands)
              or outside(lo, -32_768, 32_767) or outside(hi, -32_768, 32_767) or lo > hi, 'Band')
    refuse_if(any(q is not None and outside(q, 0, 65_535) for pixel in pixels for *_, q in pixel), 'Quality')
    refuse_if(any(outside(w, 0, BILLION) for w in weights), 'Weight')      # 0 for a pixel without cropland
    refuse_if(outside(least, 1, 200), 'Least')
    refuse_if(outside(a, 1, BILLION) or outside(b, 1, BILLION), 'Scale')

    # step 1: for each window the places of its images
    def belongs(f, window):
        if inside == 'start':
            return f in range(*window)
        return sum(day in range(*window) for day in range(f, f + 8)) >= inside

    members = [[i for i, f in enumerate(images) if belongs(f, window)] for window in windows]

    def index(u, v):                                     # step 2
        if None in (u, v) or outside(u, lo, hi) or outside(v, lo, hi):
            return None
        if u + v == 0:
            return Fraction(0) if zero == 'zero' else None
        return Fraction(u - v, u + v)

    def value(member, values, clear):                    # step 4: the value of a window, and whether it is cloudy
        taken = [i for i in member if values[i] is not None]
        cloudy = False
        if clouds != 'all':
            clear_ones = [i for i in taken if clear[i]]
            if clear_ones:
                taken = clear_ones
            elif clouds == 'last':
                cloudy = bool(taken)                     # a window without a value is missing, and not cloudy
            else:
                taken = []
        if not taken:
            return None, False
        found = [values[i] for i in taken]
        return (max(found) if figure == 'largest' else sum(found) / len(found)), cloudy

    def condition(values, clear):                        # step 5 for one index
        found = [value(member, values, clear) for member in members]
        season, cloudy = found[-1]
        in_range = [v for v, is_cloudy in found if v is not None and not (past_clouds == 'leave' and is_cloudy)]
        if season is None or len(in_range) < least:
            return None, cloudy
        low, high = min(in_range), max(in_range)
        if low == high:
            return (Fraction(0) if flat == 'zero' else None), cloudy
        return min(Fraction(1), max(Fraction(0), (season - low) / (high - low))), cloudy

    top, weight, cloudy_weight = Fraction(0), 0, 0
    for w, pixel in zip(weights, pixels):
        clear = [q is not None and is_clear(q) for *_, q in pixel]
        first = [index(near, red) for red, near, _, _ in pixel]
        second = [index(near, other) if third == 'shortwave' else index(other, near) for _, near, other, _ in pixel]
        found = [condition(values, clear) for values in (first, second)]
        there = [v for v, _ in found if v is not None]
        if not there or len(there) == 1 and one == 'none':
            continue
        top += w * min(there)
        weight += w
        if any(cloudy for _, cloudy in found):
            cloudy_weight += w
    if weight == 0:                                      # step 6: no pixel with a weight above 0 has a condition
        return {'vci': 0 if gone == 'always' else None, 'reason': 0 if gone == 'always' else 1, 'weight': 0, 'cloudy': 0}
    v = 100 * top / (weight if gone == 'leave' else sum(weights)) * a / b
    return {'vci': floor(v) if round == 'down' else nearest(v), 'reason': 0, 'weight': weight, 'cloudy': cloudy_weight}


def is_clear(quality):                                   # step 3
    def digit(k):
        return quality >> k & 1

    return digit(2) == digit(10) == 0 and digit(0) == digit(1)


# ------------------------------------------------ a question and its answer

QUESTIONS = {'rain': rain, 'cells': cells, 'greenness': greenness}


def answer(question):
    """`question` has the name of the question under 'question', and the arguments of its
    function under their names. The answer is a dictionary, {'refused': name} for a refusal."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}
