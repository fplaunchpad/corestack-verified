"""The drought index SPEI: a plain program for section 5 of experiments/coverage/images/rule_8.md.

    answer(question)            the answer, or {'refused': name}
    may_be_undecided(question)  for each entry of the answer whether the rule allows reason 5 there

README.md gives the form of a question and of its answer. Every number is a whole number or an exact
fraction. The logarithms, the sine and the normal distribution are kept between two bounds, which are
made closer until they decide. The argument for each bound stands at its function.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, isqrt

LENGTHS = (1, 3, 12)
NEAR = Fraction(1, 10**12)
MOST = 3_000                                             # bits. Beyond them reason 5 is given


class Refused(Exception):
    """The question is refused. The text is the name."""


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def outside(v, low, high):
    return not low <= v <= high


# ------------------------------------------------ functions between bounds, in units of 2^-p

def up(top, under):
    return -(-top // under)


def bounds_of_area_tangent(top, under, p):
    """artanh(top / under) for 0 ≤ top / under ≤ 1/3, by z + z³/3 + z⁵/5 + ... Each power is at most
    1/9 of the one before, so what follows a power of at most one unit is less than one unit."""
    low = low_power = (top << p) // under
    high = high_power = up(top << p, under)
    n, top, under = 1, top * top, under * under
    while high_power > 1:
        n += 2
        low_power, high_power = low_power * top // under, up(high_power * top, under)
        low, high = low + low_power // n, high + up(high_power, n)
    return low, high + 1


@lru_cache(maxsize=None)
def bounds_of_ln_2(p):
    return tuple(2 * v for v in bounds_of_area_tangent(1, 3, p))


def bounds_of_ln(top, under, p):
    """ln(top / under) for two whole numbers above 0. The fraction is 2^k · r with r from 2/3 to 4/3,
    and ln r = 2 · artanh((r - 1) / (r + 1)), where (r - 1) / (r + 1) is from -1/5 to 1/7."""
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


@lru_cache(maxsize=None)
def bounds_of_pi(p):
    """π = 16 · arctan(1/5) - 4 · arctan(1/239) (Machin). In the series of an arctangent the signs
    alternate and the terms shrink, so the sum lies between two partial sums. Each term is rounded by
    less than one unit."""
    def arctan(n):
        power, total, k = (1 << p) // n, 0, 0            # the power is below the true one by less than 1 unit
        while power:
            total += (-1)**k * (power // (2 * k + 1))
            k, power = k + 1, power // (n * n)
        return total - 2 * k - 2, total + 2 * k + 2

    five, more = arctan(5), arctan(239)
    return 16 * five[0] - 4 * more[1], 16 * five[1] - 4 * more[0]


def bounds_of_ratio(t, p):
    """x / sin(x) for x = πt, for a fraction t with 0 < t ≤ 1/2, as two fractions.

    sin(x) / x = B(1) with B(k) = 1 - w / (2k(2k + 1)) · B(k + 1) and w = x² < 2.5. Each B(k) is an
    alternating series that begins with 1 and has falling terms, so it is between 0 and 1. That is
    where the bounds begin, at a large k, and each step down keeps them."""
    unit = 1 << p
    pi = bounds_of_pi(p)
    small, large = pi[0]**2 * t.numerator**2 // (unit * t.denominator**2), up(pi[1]**2 * t.numerator**2, unit * t.denominator**2)
    count, size = 1, large
    while size:                                          # what the brackets beyond `count` can change is below one unit
        size = size * large // (2 * count * (2 * count + 1) * unit)
        count += 1
    low, high = 0, unit
    for k in range(count, 0, -1):
        under = 2 * k * (2 * k + 1) * unit
        low, high = unit - up(large * high, under), unit - small * low // under
    return Fraction(unit, high), Fraction(unit, low)


@lru_cache(maxsize=4096)
def bounds_of_first_part(t, p):
    """ln(πt / sin(πt)) for a fraction t with 0 < |t| < 1. It is the same for -t. For |t| above 1/2,
    sin(πt) = sin(π(1 - t)), so the fraction is t / (1 - t) times that of 1 - t."""
    t = abs(t)
    if t <= Fraction(1, 2):
        low, high = bounds_of_ratio(t, p + 4)
    else:
        low, high = (v * t / (1 - t) for v in bounds_of_ratio(1 - t, p + 4))
    return bounds_of_ln(low.numerator, low.denominator, p)[0], bounds_of_ln(high.numerator, high.denominator, p)[1]


def bounds_of_exp(low, high, p):
    """e^(v / 2^p) for v from `low` to `high`, both at most 0. e^v = (e^(v / 2^h))^(2^h). For x from 0 to
    1/2 the sum 1 - x + x²/2 - ... has falling terms with alternating signs, so it lies between two
    partial sums that follow each other."""
    q = p + 40
    unit = 1 << q
    found = []
    for v, is_low in ((low, True), (high, False)):
        halves = max(0, (-v).bit_length() - p + 1)
        x = up(-v << q - p, 1 << halves) if is_low else (-v << q - p) >> halves
        total, term, n = unit, unit, 0
        while term:
            n += 1
            term = term * x // (n * unit)                # below the true term by less than 2 units
            total += -term if n % 2 else term
        total += -(3 * n + 3) if is_low else 3 * n + 3
        for _ in range(halves):
            total = max(total, 0)**2 // unit if is_low else up(total * total, unit)
        found.append(max(total, 0) >> 40 if is_low else min(1 << p, up(total, 1 << 40)))
    return tuple(found)


def bounds_of_tail(e, p):
    """1 - N(e) for a fraction e ≥ 0, in units of 2^-p.

    N(e) = 1/2 + e^(-e²/2) / √(2π) · (e + e³/3 + e⁵/(3·5) + ...): both sides are 1/2 at 0 and have the
    same slope. All terms are above 0. The sum ends where a term is at most one unit and each later
    one is less than half of the one before it."""
    unit = 1 << p
    if e == 0:
        return unit // 2, unit // 2
    square, below = e.numerator**2, e.denominator**2
    low = low_term = (e.numerator << p) // e.denominator
    high = high_term = up(e.numerator << p, e.denominator)
    n = 1
    while high_term > 1 or 2 * square > (n + 2) * below:
        n += 2
        low_term, high_term = low_term * square // (below * n), up(high_term * square, below * n)
        low, high = low + low_term, high + high_term
    high += 1
    # e^(-e²/2) / √(2π) = the root of e^(-e²) / (2π), a number of 2p binary digits
    small, large = bounds_of_exp(-up(square << 2 * p, below), -((square << 2 * p) // below), 2 * p)
    pi = bounds_of_pi(2 * p)
    bell = isqrt((small << 2 * p) // (2 * pi[1])), isqrt((large << 2 * p) // (2 * pi[0])) + 1
    return unit // 2 - up(high * bell[1], unit), unit // 2 - low * bell[0] // unit


@lru_cache(maxsize=None)
def bounds_of_edge(e, p):
    """Λ(e) = ln(N(e) / (1 - N(e))) for a fraction e, with Λ(-e) = -Λ(e). The tail 1 - N(e) is a small
    number for a large e, so it is worked out with more digits: 1 - N(e) > e^(-e²/2) / (√(2π) · (e + 1)). The sum in
    `bounds_of_tail` is as large as that is small, and takes as many digits once more."""
    if e < 0:
        low, high = bounds_of_edge(-e, p)
        return -high, -low
    q = p + 16 + ceil(e * e * 3 / 2) + ceil(e + 1).bit_length()
    low, high = bounds_of_tail(e, q)
    unit = 1 << q
    return bounds_of_ln(unit - high, high, p)[0], bounds_of_ln(unit - low, low, p)[1]


# ------------------------------------------------ steps 1 to 4

def sums(v, K):
    """For each month the sum of it and the K - 1 before, or None."""
    return [None if i < K - 1 or None in v[i - K + 1:i + 1] else sum(v[i - K + 1:i + 1]) for i in range(len(v))]


def three_means(those):
    """L₁, L₂ and L₃ of three sums or more, by the sorted list."""
    x, m = sorted(those), len(those)
    b0 = Fraction(sum(x), m)
    b1 = Fraction(sum(i * v for i, v in enumerate(x)), m * (m - 1))
    b2 = Fraction(sum(i * (i - 1) * v for i, v in enumerate(x)), m * (m - 1) * (m - 2))
    return b0, 2 * b1 - b0, 6 * b2 - 6 * b1 + b0


class Reference:
    def __init__(self, those, least):
        self.m = len(those)
        self.reason = 0
        if self.m < least:
            self.reason = 2
        elif min(those) == max(those):
            self.reason = 3
        else:
            self.L1, self.L2, L3 = three_means(those)
            self.t = L3 / self.L2
            if abs(self.t) == 1:
                self.reason = 4

    def place(self, s):
        """y and r of step 4."""
        y = (s - self.L1) / self.L2
        return y, 1 + self.t * y

    def bounds(self, y, r, p):
        """E for r > 0, as two fractions that are about 2^-p apart. When t is small, both parts are divided by it."""
        if self.t == 0:
            return y, y
        q = p + max(0, self.t.denominator.bit_length() - abs(self.t.numerator).bit_length()) + 2
        one, two = bounds_of_first_part(self.t, q), bounds_of_ln(r.numerator, r.denominator, q)
        ends = [Fraction(u + v, 1 << q) / self.t for u, v in zip(one, two)]
        return min(ends), max(ends)


def index_of(reference, s, a, b, far):
    """(index, reason, cut) by step 5 and the answer, for a sum with a curve."""
    y, r = reference.place(s)
    if r <= 0:
        return (-far if reference.t > 0 else far), 0, 1
    known = {}                                           # E between bounds, by the number of bits

    def holds(k):
        """Whether z ≥ e, that is Λ(e) ≤ E. None when the bounds do not tell."""
        e = Fraction((2 * k - 1) * b, 2 * a)
        p = 64
        while p <= MOST:
            if p not in known:
                known[p] = reference.bounds(y, r, p)
            low, high = known[p]
            small, large = (Fraction(v, 1 << p) for v in bounds_of_edge(e, p))
            if large <= low:
                return True
            if small > high:
                return False
            p *= 2
        return None

    low, high = -far - 1, far + 2                        # k = -far - 1 stands for all below -far, far + 1 for all above
    while high - low > 1:
        middle = (low + high) // 2
        is_so = holds(middle)
        if is_so is None:
            return None, 5, 0
        low, high = (middle, high) if is_so else (low, middle)
    return max(-far, min(far, low)), 0, int(abs(low) > far)


def is_near(reference, s, a, b, far):
    """Whether |Λ(e) - E| ≤ 10^-12 for an edge e of a k from -far to far + 1."""
    y, r = reference.place(s)
    if r <= 0:
        return False
    k, _, cut = index_of(reference, s, a, b, far)
    ks = (far + 1,) if cut and k > 0 else (-far,) if cut else (k, k + 1)
    for e in (Fraction((2 * j - 1) * b, 2 * a) for j in ks):
        p = 64
        while True:
            low, high = reference.bounds(y, r, p)
            small, large = (Fraction(v, 1 << p) for v in bounds_of_edge(e, p))
            if max(large - low, high - small) <= NEAR:
                return True
            if small - high > NEAR or low - large > NEAR:
                break
            if p > MOST:
                raise ArithmeticError('a distance of 10^-12, as far as can be seen')
            p *= 2
    return False


# ------------------------------------------------ the question

def spei(v, first, least, a, b, far, entry=None, **years):
    """`years` has `from` and `to`, as `from` is a word of Python. `entry` works out one entry from
    the reference, the sum, a, b and far."""
    entry = entry or index_of
    start, end = years.pop('from'), years.pop('to')
    if years:
        raise ValueError('no question')
    refuse_if(len(v) % 12 != 6 or outside(len(v) // 12, 1, 200), 'Size')
    refuse_if(outside(first, 1, 9_000) or outside(start, 1, 9_999) or outside(end, 1, 9_999) or start > end, 'Year')
    refuse_if(any(each is not None and outside(each, -10**9, 10**9) for each in v), 'Balance')
    refuse_if(outside(least, 4, 200), 'Least')
    refuse_if(outside(a, 1, 1_000) or outside(b, 1, 1_000), 'Scale')
    refuse_if(far < 1 or far * b > 8 * a, 'Far')
    Y = len(v) // 12
    found = []
    for K in LENGTHS:
        s = sums(v, K)
        references = {}
        for month in range(0, 12, 3) if K == 3 else [5] if K == 12 else range(12):
            month += 2 if K == 3 else 0                  # 0 is January
            references[month] = Reference([s[i] for i in range(month, len(v), 12) if s[i] is not None and start <= first + i // 12 <= end], least)
        entries = []
        for i in range(12, len(v)) if K == 12 else range(12 * Y):
            if i % 12 not in references:
                continue
            reference = references[i % 12]
            reason = 1 if s[i] is None else reference.reason
            its = (None, reason, 0) if reason else entry(reference, s[i], a, b, far)
            entries.append([*its, reference.m] if entry is index_of else reason == 0 and its)
        found.append(entries)
    return dict(zip(('one', 'three', 'twelve'), found))


def answer(question):
    arguments = dict(question)
    if arguments.pop('question') != 'spei':
        raise ValueError('no such question')
    try:
        return spei(**arguments)
    except Refused as why:
        return {'refused': str(why)}


def may_be_undecided(question):
    arguments = {name: v for name, v in question.items() if name != 'question'}
    return spei(entry=is_near, **arguments)
