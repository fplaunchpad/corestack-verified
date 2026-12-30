"""A month of evapotranspiration, section 6 of rule_11.md, in Python with fractions, for a line of numbers. By the author of the proof, so it finds slips and no wrong
reading. [et] answers the numbers of a line, None for M. The place and the cells of the weather are worked out here. The windows and the reading of trees are those of
chains.py."""
import math
from fractions import Fraction as F
from chains import month
G, DAY = 10 ** 9, 86_400_000; mean, off = month.mean, month.off

def read(words):
    w = month.Words(words); q = dict(w=w.numbers(6), x=w.number(), y=w.number(), block=w.numbers(4), degree=w.flag(), leave=w.flag(), a=w.number(), b=w.number())
    q['scenes'] = w.many(lambda: (w.number(), [w.value() for _ in range(8)])); size = max(0, q['block'][2]) * max(0, q['block'][3])
    def image():
        t = w.number()
        if 17 * size > len(words): raise month.NoQuestion
        return t, [[w.value() for _ in range(size)] for _ in range(17)]
    def node():
        k = w.number()
        if k not in (0, 1): raise month.NoQuestion
        return tuple(w.numbers(4)) if k else w.number()
    def tree():
        n = w.number()
        if n == -1:
            t = w.many(w.number)
            if any(not 0 <= c <= 255 for c in t): raise month.NoQuestion
            return month.forest.said(''.join(map(chr, t))) or []
        w.i -= 1; return w.many(node)
    q['weather'] = w.many(image); q['trees'] = w.many(tree); w.end(); return q

# {1 The place and its cells}
def corners(q):
    """The column and row of each cell with a weight above 0, and the weight."""
    per = 1 if q['degree'] else 4; c, l = per * (180 + F(q['x'], G)) - F(1, 2), per * (90 - F(q['y'], G)) - F(1, 2); k, r = math.floor(c), math.floor(l); u, d = c - k, l - r
    return {(i, j): w for i, j, w in ((k, r, (1 - u) * (1 - d)), (k + 1, r, u * (1 - d)), (k, r + 1, (1 - u) * d), (k + 1, r + 1, u * d)) if w}
def below(q, i, j): return [(4 * i + a, 4 * j + b) for b in range(4) for a in range(4)] if q['degree'] else [(i, j)]
def stored(q, i, j): k, r, w, h = q['block']; return (j - r) * w + i - k if k <= i < k + w and r <= j < r + h else None
def quantity(q, day, k):
    """The mean of the cells by their weights. In each image a cell of a whole degree has the mean of those of its 16 numbers that are there, and then the images have theirs."""
    top = low = F(0)
    for (i, j), w in corners(q).items():
        there = [mean([n for c in below(q, i, j) if (n := l[k][stored(q, *c)]) is not None]) for l in day]; v = mean([m for m in there if m is not None])
        if v is not None: top += w * v; low += w
        elif not q['leave']: return None
    return top / low / G if low else None
def value(q, t0, bands):
    day = [l for t, l in q['weather'] if t0 - DAY // 2 <= t < t0 + DAY // 2]
    if None in bands or not day: return None
    features = [quantity(q, day, k) for k in range(17)]; leaves = []
    if None in features: return None
    for t in q['trees']:
        n = t[0]
        while not isinstance(n, int): n = t[n[2] if month.forest.at_most(None, bands, features, n[0], n[1]) else n[3]]
        leaves.append(n)
    return mean(leaves)

# {1 The answer}
def faults(q):
    """The numbers of all that is wrong behind the windows, in their order."""
    times = [t for t, _ in q['weather']]; k, r, w, h = q['block']; earth = abs(q['x']) <= 180 * G and abs(q['y']) <= 60 * G
    if len(q['scenes']) > 400 or len(times) > 5000: yield 13
    if any(off(0, v, 65_535) for _, l in q['scenes'] for v in l): yield 14
    if any(off(0, t, 10 ** 13) for t in [*times, *(t for t, _ in q['scenes'])]) or any(s >= t for s, t in zip(times, times[1:])): yield 15
    if not earth: yield 16
    if off(1, w, 400) or off(1, h, 400) or off(0, k, 1440 - w) or off(0, r, 600 - h): yield 17
    if any(off(-10 ** 18, v, 10 ** 18) for _, lists in q['weather'] for l in lists for v in l): yield 18
    if earth and any(stored(q, *c) is None for cell in corners(q) for c in below(q, *cell)): yield 19
    if off(1, len(q['trees']), 1000) or not all(map(month.forest.is_tree, q['trees'])): yield 20
    if off(1, q['a'], G) or off(1, q['b'], G): yield 21
def et(words):
    try: q = read(words); windows = month.chains.windows(q['w'], 0)
    except month.NoQuestion: return [2]
    if isinstance(windows, int): return [windows]
    if why := next(faults(q), 0): return [why]
    l = [(t, value(q, t, v)) for t, v in q['scenes']]; out = [0]
    for f, t in windows:
        here = [v for s, v in l if f * DAY <= s < t * DAY]; known = [v for v in here if v is not None]
        out += [math.floor(mean(known) * F(q['a'], q['b']) + F(1, 2)) if known else None, 0 if known else 2 if here else 1, len(here), len(known)]
    return out
