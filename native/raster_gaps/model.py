"""Section 2 of rule_8.md once more, from its words, in Python with fractions. For the tests only: it was written by the author of the proof, so it finds
slips and no wrong reading. Each gap looks at all cells of the raster. The sum of roots is decided in another way than in root_plain.ml: a number under a
root is split into a square and a number without a square in it. The sum is 0 exactly when the factors of each such number add up to 0, as the roots of
different ones are independent. If it is not 0, the roots are worked out to more and more digits until the sign is clear."""
import functools, json, math
from fractions import Fraction as F
MOST = 10 ** 15
TIES = 'mean', 'column', 'row'; NAMES = {11: 'Size', 12: 'Reach', 13: 'Low', 14: 'Value', 15: 'Scale'}

def answer(q):
    """The answer to a question of the seven members, as a value of JSON."""
    rows = q['cells']; wide = len(rows[0]) if rows else 0
    if any(len(r) != wide for r in rows): return None
    v = values([q['low'], None if q['reach'] == 'size' else q['reach'], TIES.index(q['tie']), q['a'], q['b'], wide, len(rows), *(c for r in rows for c in r)])
    if len(v) == 1: return {'refused': NAMES[v[0]]}
    return {name: [[v[1 + k + 2 * (j * wide + i)] for i in range(wide)] for j in range(len(rows))] for k, name in enumerate(('values', 'marks'))}
def text(x): return json.dumps(x)

def values(words):
    """The answer to the words of a line, as in question_spec.ml: a list of whole numbers and None for M."""
    if len(words) < 7 or any(words[k] is None for k in (0, 2, 3, 4, 5, 6)): return [2]
    low, reach, tie, a, b, wide, high = words[:7]; cells = words[7:]
    if tie not in (0, 1, 2) or wide < 0 or high < 0 or len(cells) != wide * high: return [2]
    if not (1 <= wide <= 4000 and 1 <= high <= 4000): return [11]
    if reach is not None and not 1 <= reach <= 10_000: return [12]
    if abs(low) > MOST: return [13]
    if any(v is not None and abs(v) > MOST for v in cells): return [14]
    if not (1 <= a <= 10 ** 9 and 1 <= b <= 10 ** 9): return [15]
    if reach is None: reach = max(wide, high)
    valid = [(k % wide, k // wide, v) for k, v in enumerate(cells) if v is not None and v >= low]; known = {(x, y): v for x, y, v in valid}; out = [0]
    for j in range(high):
        for i in range(wide):
            if (i, j) in known: out += [math.floor(F(known[i, j] * a, b) + F(1, 2)), 0]; continue
            parts = []
            for left in (True, False):
                for upper in (True, False):
                    quarter = [((x - i) ** 2 + (y - j) ** 2, abs(x - i), abs(y - j), v) for x, y, v in valid if (x <= i) == left and (y <= j) == upper]
                    if not quarter: continue
                    n = min(q[0] for q in quarter)
                    if n > reach ** 2: continue
                    same = [q for q in quarter if q[0] == n]
                    parts.append((n, F(sum(q[3] for q in same), len(same)) if tie == 0 else F(min(same, key=lambda q: q[tie])[3])))
            out += [nearest(parts, F(a, b)), 1] if parts else [None, 2]
    return out

@functools.cache
def split(n):
    """n = r^2 s, without a square in s."""
    r = 1; p = 2; s = n
    while p * p <= s:
        while s % (p * p) == 0: s //= p * p; r *= p
        p += 1
    return r, s

def not_below(parts, e):
    """Whether the sum of (v - e) / √n is at least 0."""
    sums = {}
    for n, v in parts: r, s = split(n); sums[s] = sums.get(s, 0) + (v - e) * F(r, n)       # 1 / √n = √n / n = r √s / n
    sums = {s: c for s, c in sums.items() if c}
    if not sums: return True
    unit = math.lcm(*(c.denominator for c in sums.values())); sums = {s: int(c * unit) for s, c in sums.items()}; digits = 20
    while True:
        roots = {s: math.isqrt(s * 100 ** digits) for s in sums}; low = sum(c * (roots[s] + (c < 0)) for s, c in sums.items()); high = sum(c * (roots[s] + (c > 0)) for s, c in sums.items())
        if low > 0 or high < 0: return low > 0
        digits *= 2

def nearest(parts, scale):
    """The largest whole number k with k - 1/2 at most the value times the scale."""
    parts = [(n, v * scale) for n, v in parts]; low = math.floor(min(v for _, v in parts)); high = math.ceil(max(v for _, v in parts)) + 1
    # k = low is reached and k = high + 1 is not.
    while low < high:
        k = (low + high + 1) // 2
        if not_below(parts, k - F(1, 2)): low = k
        else: high = k - 1
    return low
