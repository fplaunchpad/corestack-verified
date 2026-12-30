"""Sections 4 to 6 of rule_11.md for a day in Python, with fractions, for a line of numbers. By the author of the proof, so it finds slips and no wrong reading.
[day] answers the numbers of a line: None is the mark, and anything but a number or the mark is '?'. The texts of trees and the features are those of trees.py."""
import math
from fractions import Fraction as F
from trees import forest
HALF_DAY, UNIT = 43_200_000, 10 ** 15
NAMES = 'Size Scene Time Position Block Weather Cells Outline Zone Tree Scale'.split()

# {1 Reading}
class NoQuestion(Exception): pass
class Words:
    """The words of a line, one after the other."""
    def __init__(self, words): self.words, self.i = words, 0
    def value(self):
        if self.i >= len(self.words) or self.words[self.i] == '?': raise NoQuestion
        self.i += 1; return self.words[self.i - 1]
    def number(self):
        if (v := self.value()) is None: raise NoQuestion
        return v
    def flag(self):
        if (v := self.number()) not in (0, 1): raise NoQuestion
        return v
    def several(self, what, many=None):
        n = self.number() if many is None else many
        if not 0 <= n <= len(self.words): raise NoQuestion
        return [what() for _ in range(n)]
    def outline(self): return self.several(lambda: self.several(lambda: self.several(lambda: (self.number(), self.number()))))
    def node(self): return tuple(self.number() for _ in range(4)) if self.flag() else self.number()
    def tree(self):
        n = self.number()
        if n != -1: return self.several(self.node, n)
        signs = self.several(self.number)
        if not all(0 <= c <= 255 for c in signs): raise NoQuestion
        return ''.join(map(chr, signs))
def read(words):
    w = Words(words); q = dict(time=w.number(), bands=[w.value() for _ in range(8)]); way = w.flag(); q['place'] = [w.number() for _ in range(6 if way else 3)]; q['way'] = way
    q['block'] = [w.number() for _ in range(4)]; q['degree'], q['code'], q['leave'] = w.flag(), w.flag(), w.flag(); q['a'], q['b'] = w.number(), w.number(); size = max(0, q['block'][2]) * max(0, q['block'][3])
    q['weather'] = w.several(lambda: (w.number(), [w.several(w.value, size) for _ in range(17)])); q['area'] = w.outline(); q['zones'] = w.several(lambda: (w.number(), w.outline()))
    q['forests'] = [(z, [(forest.said(t) or []) if isinstance(t, str) else t for t in l]) for z, l in w.several(lambda: (w.number(), w.several(w.tree)))]
    if w.i != len(words): raise NoQuestion
    return q

# {1 The place}
def position(q):
    """Longitude and latitude, or None when a number is out of its range."""
    if q['way']:
        west, north, size, under, column, row = q['place']
        if not (1 <= size <= 10 ** 18 and 1 <= under <= 10 ** 18 and 0 <= column <= 10 ** 7 and 0 <= row <= 10 ** 7): return None
        x, y = F(west, under) + F(size, under) * (column + F(1, 2)), F(north, under) - F(size, under) * (row + F(1, 2))
    else:
        x, y, under = q['place']
        if not 1 <= under <= 10 ** 18: return None
        x, y = F(x, under), F(y, under)
    return (x, y) if abs(x) <= 180 and abs(y) <= 60 else None
def corners(q):
    """The column and row of each cell with a weight above 0, and the weight."""
    x, y = position(q); per = 1 if q['degree'] else 4; c, l = per * (180 + x) - F(1, 2), per * (90 - y) - F(1, 2); k, r = math.floor(c), math.floor(l); u, d = c - k, l - r
    return {(i, j): w for i, j, w in ((k, r, (1 - u) * (1 - d)), (k + 1, r, u * (1 - d)), (k, r + 1, (1 - u) * d), (k + 1, r + 1, u * d)) if w}
def stored(q, i, j):
    """The place in the list of a cell of GLDAS, or None when it is not in the block."""
    k, r, w, h = q['block']; return (j - r) * w + i - k if k <= i < k + w and r <= j < r + h else None
def below(q, i, j): return [(4 * i + a, 4 * j + b) for b in range(4) for a in range(4)] if q['degree'] else [(i, j)]

# {1 The weather}
WEIGHT = {1: (1, 64), 2: (2, 128), 3: (3, 191), 4: (4, 255)}
def number(q, l, i, j):
    """The number of a cell in one list, or None."""
    if not q['degree']: return l[stored(q, i, j)]
    top = low = F(0)
    for a in (0, 2):
        for b in (0, 2):
            there = [v for v in (l[stored(q, 4 * i + a + c, 4 * j + b + d)] for c in (0, 1) for d in (0, 1)) if v is not None]
            if there: w = WEIGHT[len(there)][q['code']]; top += w * F(sum(there), len(there)); low += w
    return top / low if low else None
def quantity(q, images, k):
    top = low = F(0)
    for (i, j), w in corners(q).items():
        there = [v for v in (number(q, lists[k], i, j) for lists in images) if v is not None]
        if there: top += w * sum(there) / len(there); low += w
        elif not q['leave']: return None
    return top / low / 10 ** 9 if low else None

# {1 The zone}
def sides(o): return [(r[i - 1], r[i]) for part in o for r in part for i in range(len(r))]
def turn(a, b, p): v = (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]); return (v > 0) - (v < 0)
def lies(p, s): a, b = s; return turn(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
def meet(s, t): return any(lies(p, t) for p in s) or any(lies(p, s) for p in t) or turn(*s, t[0]) * turn(*s, t[1]) < 0 and turn(*t, s[0]) * turn(*t, s[1]) < 0
def inside(p, o):
    """In some part: the sides that a line to the east meets are odd in number."""
    return any(sum((a[1] > p[1]) != (b[1] > p[1]) and turn(*((a, b) if a[1] < b[1] else (b, a)), p) > 0 for a, b in sides([part])) % 2 for part in o)
def touch(o, r): return any(meet(s, t) for s in sides(o) for t in sides(r)) or any(inside(s[0], r) for s in sides(o)) or any(inside(s[0], o) for s in sides(r))

# {1 The answer}
def faults(q):
    """The numbers of all that is wrong with a question, in their order."""
    ok = lambda v, low, high: v is None or low <= v <= high; times = [t for t, _ in q['weather']]; rings = [r for o in [q['area'], *(o for _, o in q['zones'])] for part in o for r in part]
    if len(times) > 100 or len(q['zones']) > 100 or len(q['forests']) > 20 or sum(map(len, rings)) > 10 ** 6: yield 11
    if not all(ok(v, 0, 65_535) for v in q['bands']): yield 12
    if not all(ok(t, -10 ** 14, 10 ** 14) for t in [q['time'], *times]) or any(s >= t for s, t in zip(times, times[1:])): yield 13
    if position(q) is None: yield 14
    k, r, w, h = q['block']
    if not (1 <= w <= 400 and 1 <= h <= 400 and 0 <= k <= 1440 - w and 0 <= r <= 600 - h): yield 15
    if not all(ok(v, -10 ** 18, 10 ** 18) for _, lists in q['weather'] for l in lists for v in l): yield 16
    if position(q) and any(stored(q, *c) is None for (i, j) in corners(q) for c in below(q, i, j)): yield 17
    if not all(abs(x) <= 180 * UNIT and abs(y) <= 60 * UNIT for r in rings for x, y in r): yield 18
    if any(not all(1 <= z <= 100 for z in l) or len(set(l)) != len(l) for l in ([z for z, _ in q['zones']], [z for z, _ in q['forests']])): yield 19
    if any(not 1 <= len(trees) <= 1000 or not all(map(forest.is_tree, trees)) for _, trees in q['forests']): yield 20
    if not (1 <= q['a'] <= 10 ** 9 and 1 <= q['b'] <= 10 ** 9): yield 21
def told(q, zone):
    if zone is None: return [None, 1]
    trees = dict(q['forests']).get(zone); images = [lists for t, lists in q['weather'] if q['time'] - HALF_DAY <= t < q['time'] + HALF_DAY]
    if trees is None: return [None, 2]
    if None in q['bands']: return [None, 3]
    if not images: return [None, 4]
    weather = [quantity(q, images, k) for k in range(17)]; leaves = []
    if None in weather: return [None, 5]
    for t in trees:
        i = 0
        while not isinstance(t[i], int): f, limit, first, second = t[i]; i = first if forest.at_most(q, q['bands'], weather, f, limit) else second
        leaves.append(t[i])
    return [math.floor(F(sum(leaves), len(leaves)) * F(q['a'], q['b']) + F(1, 2)), 0]
def day(words):
    try: q = read(words)
    except NoQuestion: return [2]
    why = next(faults(q), 0)
    if why: return [why]
    zone = next((z for z, o in q['zones'] if touch(q['area'], o)), None); return [0, *told(q, zone), zone]
