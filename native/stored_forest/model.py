"""Section 3 of rule_8.md in Python, with fractions, for a line of numbers. By the author of the proof, so it finds slips and no wrong reading.
A question is a dictionary with the names of the arguments below; [line] makes its words, [values] answers words."""
import math
from fractions import Fraction as F

NODE = {0: 1, 1: 4}
def tree(nodes): return [w for n in nodes for w in ([0, n] if isinstance(n, int) else [1, *n])]
def line(q):
    l = [q['leave'], q['a'], q['b'], q['time'], *q['place'], len(q['zones']), *q['zones'], len(q['images'])]
    for t, cells in q['images']: assert len(cells) == 17 and all(len(c) == 4 for c in cells); l += [t, *(v for c in cells for v in c)]
    l.append(len(q['forests']))
    for zone, trees in q['forests']:
        l += [zone, len(trees)]
        for n in trees: l += [len(n), *tree(n)]
    return l + [len(q['pixels']), *(v for p in q['pixels'] for v in p)]
def text(l): return ' '.join('M' if v is None else str(v) for v in l)

class NoQuestion(Exception): pass
def read(words):
    """The question of a line: None is the mark, and anything but a number or the mark is '?'."""
    i = 0
    def value():
        nonlocal i
        if i >= len(words) or words[i] == '?': raise NoQuestion
        i += 1; return words[i - 1]
    def number():
        v = value()
        if v is None: raise NoQuestion
        return v
    def several(what):
        n = number()
        if n < 0 or n > len(words): raise NoQuestion
        return [what() for _ in range(n)]
    def node():
        k = number()
        if k not in NODE: raise NoQuestion
        n = [number() for _ in range(NODE[k])]; return n if k else n[0]
    leave = number()
    if leave not in (0, 1): raise NoQuestion
    q = dict(leave=leave, a=number(), b=number(), time=number(), place=[number() for _ in range(4)], zones=several(number))
    q['images'] = several(lambda: (number(), [[value() for _ in range(4)] for _ in range(17)])); q['forests'] = several(lambda: (number(), several(lambda: several(node))))
    q['pixels'] = several(lambda: [number(), number(), *(value() for _ in range(8))])
    if i != len(words): raise NoQuestion
    return q

def refusal(q):
    inside = lambda v, lo, hi: v is None or lo <= v <= hi
    if len(q['images']) > 100 or len(q['zones']) > 20 or len(q['forests']) > 20: return 11
    if not all(inside(v, 0, 65535) for p in q['pixels'] for v in p[2:]): return 12
    times = [t for t, _ in q['images']]
    if not all(inside(t, -10**14, 10**14) for t in [q['time'], *times]) or any(s >= t for s, t in zip(times, times[1:])): return 13
    if not all(inside(v, -10**18, 10**18) for _, l in q['images'] for c in l for v in c): return 14
    x1, x2, y1, y2 = q['place']; xs = [p[0] for p in q['pixels']]; ys = [p[1] for p in q['pixels']]
    if not all(inside(v, -10**12, 10**12) for v in q['place']) or x1 >= x2 or y1 >= y2 or not all(x1 <= x <= x2 for x in xs) or not all(y1 <= y <= y2 for y in ys): return 15
    for l in (q['zones'], [z for z, _ in q['forests']]):
        if not all(1 <= z <= 100 for z in l) or len(set(l)) != len(l): return 16
    for _, trees in q['forests']:
        if not 1 <= len(trees) <= 1000: return 17
        for t in trees:
            if not 1 <= len(t) <= 100_000: return 17
            for i, n in enumerate(t):
                if isinstance(n, int): ok = abs(n) <= 10**12
                else: f, limit, first, second = n; ok = 0 <= f <= 25 and abs(limit) <= 10**18 and i < first < len(t) and i < second < len(t)
                if not ok: return 17
            if sorted(k for n in t if not isinstance(n, int) for k in n[2:]) != list(range(1, len(t))): return 17
    return 0 if 1 <= q['a'] <= 10**9 and 1 <= q['b'] <= 10**9 else 18

def share(u, v): return F(u - v, u + v) if u + v else F(0)
def quantity(q, x, y, day, k):
    x1, x2, y1, y2 = q['place']; top = low = F(0)
    for c, w in enumerate(((x2 - x) * (y2 - y), (x - x1) * (y2 - y), (x2 - x) * (y - y1), (x - x1) * (y - y1))):
        if not w: continue
        there = [l[k][c] for l in day if l[k][c] is not None]
        if there: top += w * F(sum(there), len(there)); low += w
        elif not q['leave']: return None
    return top / low / 10**9 if low else None
def at_most(q, v, weather, n, limit):
    """Whether feature n is at most the limit. Feature 0 without a root: it is so when the quadratic with this root as its smaller one is not above 0 at the limit, or the limit
    lies behind its lowest point."""
    b1, b2, b3, b4, b5, b6, b7, t = v; limit = F(limit, 10**9)
    if n == 0: return limit >= F(2 * b5 + 1, 2) or limit * limit - (2 * b5 + 1) * limit + 2 * (b5 - b4) <= 0
    return [None, lambda: share(b5, b6), lambda: share(b5, b4), lambda: share(b3, b5), lambda: F(3, 2) * (b5 - b4) / (b5 + b4 + F(1, 2)), lambda: share(b6, b5), lambda: share(b5, b7),
            lambda: (F('0.356') * b1 + F('0.130') * b2 + F('0.373') * b3 + F('0.085') * b4 + F('0.072') * b5 - F('0.018')) / F('1.016'), lambda: F('0.00341802') * t + 149][n]() <= limit if n < 9 else weather[n - 9] <= limit
def pixel(q, p):
    if not q['zones']: return [None, 1, None]
    zone = q['zones'][0]; trees = dict((z, t) for z, t in q['forests']).get(zone)
    if trees is None: return [None, 2, zone]
    if None in p[2:]: return [None, 3, zone]
    day = [l for t, l in q['images'] if q['time'] - 43_200_000 <= t < q['time'] + 43_200_000]
    if not day: return [None, 4, zone]
    weather = [quantity(q, p[0], p[1], day, k) for k in range(17)]
    if None in weather: return [None, 5, zone]
    leaves = []
    for t in trees:
        i = 0
        while not isinstance(t[i], int): f, limit, first, second = t[i]; i = first if at_most(q, p[2:], weather, f, limit) else second
        leaves.append(t[i])
    return [math.floor(F(sum(leaves), len(leaves)) * F(q['a'], q['b']) + F(1, 2)), 0, zone]
def values(words):
    try: q = read(words)
    except NoQuestion: return [2]
    why = refusal(q); return [why] if why else [0, *(v for p in q['pixels'] for v in pixel(q, p))]
