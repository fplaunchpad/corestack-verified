"""The rule a third time, in Python and from the words, to compare the program with: it is no part of the proof. Fractions are exact and the calendar is
that of Python. A line is a list of numbers and None for M. [answer] gives the values of the line that is given out for it."""
from collections import Counter
from fractions import Fraction as F
import datetime, math
DAY = 86_400_000; BIG = 10 ** 12; EPOCH = datetime.date(1970, 1, 1).toordinal(); OUT = 'out'
SIZE, ZONE, TIME, VALUE, CLASS, LEAST, RANGE, NEED, VOTE, LABEL, FIGURE, STEP, YEAR = 13, 12, 14, 15, 18, 20, 24, 25, 26, 27, 28, 29, 30
NO, SKIP, SURE, ALL = range(4)
class Refused(Exception): pass
def refuse(code, wrong):
    if wrong: raise Refused(code)
def need(ok): refuse(2, not ok)
def numbers(l): need(None not in l); return l
def beyond(v, low, high): return v is not None and not low <= v <= high
def anybeyond(l, low, high): return any(beyond(v, low, high) for v in l)

class Words:
    """The words of a line, taken from the front."""
    def __init__(self, l): self.l, self.at = list(l), 0
    def take(self, n): need(0 <= n <= len(self.l) - self.at); self.at += n; return self.l[self.at - n:self.at]
    def number(self): return numbers(self.take(1))[0]
    def groups(self, n, k): return [self.take(k) for _ in range(n)] if n >= 0 else need(False)
    def end(self): need(self.at == len(self.l))

# {1 Votes}
def vote(v, *ranges): return None if v is None else int(any(p <= v <= q for p, q in ranges))
def ask_vote(w):
    v, = w.take(1); n = w.number(); need(n >= 0); r = w.groups(n, 2); [numbers(x) for x in r]; w.end()
    refuse(SIZE, not 1 <= n <= 20); refuse(RANGE, any(p > q or p < -BIG or q > BIG for p, q in r)); refuse(VALUE, beyond(v, -BIG, BIG)); return [vote(v, *r)]
def count(votes, needs, gap):
    c = Counter(votes); yes, no, gone = c[1], c[0], c[None]; n = len(votes); there = yes + no if gap == SKIP else n
    if not there: return [None, 2 if n else 1, yes, no, gone, None]
    k = needs[there - 1]; could = {int(yes + more >= k) for more in range(gone + 1)}
    if gap == ALL and gone: return [None, 3, yes, no, gone, k]
    if gap == SURE and len(could) == 2: return [None, 4, yes, no, gone, k]
    return [int(yes >= k), 0, yes, no, gone, k]
def ask_count(w):
    gap, n, k = numbers(w.take(3)); need(0 <= gap <= 3); votes = w.take(n); needs = numbers(w.take(k)); w.end()
    refuse(SIZE, n > 100 or n != k); refuse(NEED, anybeyond(needs, 1, 100)); refuse(VOTE, anybeyond(votes, 0, 1)); return count(votes, needs, gap)

# {1 Steps}
TESTS = [lambda x, y: x < y, lambda x, y: x <= y, lambda x, y: x > y, lambda x, y: x >= y, lambda x, y: x == y]
def take_steps(w, m):
    out = []
    for _ in range(m): among = numbers(w.take(w.number())); s = numbers(w.take(5)); need(0 <= s[1] <= 4 and 0 <= s[4] <= 1); out.append((among, *s))
    return out
def bad_step(s, n): among, place, _, limit, to, _ = s; return not 1 <= len(among) <= 256 or anybeyond([*among, to], 0, 255) or not 1 <= place <= n or beyond(limit, -BIG, BIG)
def run(label, figures, steps):
    last = 0; told = []
    for i, (among, place, test, limit, to, drop) in enumerate(steps, 1):
        v = figures[place - 1]; far = None
        if label is None: state = 5
        elif label not in among: state = 0
        elif v is None: state = 4 if drop else 3; label = None if drop else label
        else: state = 2 if TESTS[test](v, limit) else 1; far = v - limit; label = to if state == 2 else label
        last = i if state in (2, 4) else last; told += [state, far]
    return [label, last, *told]
def ask_steps(w):
    start, = w.take(1); n, m = numbers(w.take(2)); figures = w.take(n); need(m >= 0); steps = take_steps(w, m); w.end()
    refuse(SIZE, n > 100 or m > 100); refuse(LABEL, beyond(start, 0, 255)); refuse(FIGURE, anybeyond(figures, -BIG, BIG)); refuse(STEP, any(bad_step(s, n) for s in steps)); return run(start, figures, steps)

# {1 The nearest centre}
def ask_nearest(w):
    n, m, j, least = numbers(w.take(4)); series = w.take(n); leave = numbers(w.take(j)); need(m >= 0); centres = [(w.number(), w.take(n)) for _ in range(m)]; w.end(); M = 10 ** 6
    refuse(SIZE, not 1 <= n <= 1000 or m > 1000 or j > 256); refuse(CLASS, anybeyond([*leave, *(c for c, _ in centres)], 0, 255)); refuse(VALUE, anybeyond([*series, *(v for _, l in centres for v in l)], -M, M)); refuse(LEAST, not 1 <= least <= n)
    dates = [i for i, v in enumerate(series) if v is not None]; k = len(dates); none = [None] * 4
    if k < least: return [None, 1, *none, k]
    use = sorted((sum((series[i] - l[i]) ** 2 for i in dates), q, c) for q, (c, l) in enumerate(centres, 1) if c not in leave and all(l[i] is not None for i in dates))
    if not use: return [None, 2, *none, k]
    d, q, c = use[0]; other = [x for x in use if x[2] != c]; return [c, 0, q, d, *((other[0][2], other[0][0]) if other else (None, None)), k]

# {1 Water and trees}
def water(gap, dry, index, votes):
    seasons = [count(votes[i:i + 4], [k] * 4, gap)[0] for i, k in ((0, 3), (4, 2), (8, 2))]
    return [*seasons, *run(0, [*seasons, index], [([0], 1, 4, 1, 2, dry), ([0, 2], 2, 4, 1, 3, 0), ([0, 2, 3], 3, 4, 1, 4, 0), ([2, 3, 4], 4, 0, 150_000, 0, 0)])]
def ask_water(w):
    gap, dry = numbers(w.take(2)); need(0 <= gap <= 3 and 0 <= dry <= 1); index, = w.take(1); votes = w.take(12); w.end(); refuse(VOTE, anybeyond(votes, 0, 1)); refuse(FIGURE, beyond(index, -BIG, BIG)); return water(gap, dry, index, votes)
def take_trees(w):
    y = w.number(); classes = w.take(3); years = numbers(w.take(3)); needs = numbers(w.take(3)); bands, gap = numbers(w.take(2)); need(0 <= bands <= 3 and 0 <= gap <= 3); return y, classes, years, needs, bands, gap
def trees(y, classes, years, needs, bands, gap, world):
    last, from_world, from_sat = years; glc = [vote(classes[i], (51, 92)) for i in (0, 1) if y + i <= last]
    votes = [count(glc, [1, 1], bands)[0] if glc else OUT, vote(world, (1, 1)) if y >= from_world else OUT, vote(classes[2], (6, 6), (13, 13)) if y >= from_sat else OUT]
    said = [v for v in votes if v != OUT]; return [*(2 if v == OUT else v for v in votes), *count(said, needs[:len(said)], gap)]
def refuse_trees(y, classes, years, needs): refuse(YEAR, not 2000 <= y <= 2199 or anybeyond(years, 2000, 2200)); refuse(CLASS, anybeyond(classes, 0, 255)); refuse(NEED, anybeyond(needs, 1, 3))
def ask_trees(w): y, classes, years, needs, *gaps = take_trees(w); world, = w.take(1); w.end(); refuse_trees(y, [*classes, world], years, needs); return trees(y, classes, years, needs, *gaps, world)

# {1 Images}
def between(l, zone, first, last): return [x for x in l if first.toordinal() <= EPOCH + (x[0] + zone * 60_000) // DAY <= last.toordinal()]
def year(y, last_day): return datetime.date(y, 7, 1), datetime.date(y + 1, 6, 30 if last_day else 29)
def month(y, i): y, m = y + (6 + i) // 12, (6 + i) % 12 + 1; end = datetime.date(y + m // 12, m % 12 + 1, 1); return datetime.date(y, m, 1), end - datetime.timedelta(2)
CLOUDS, CIRRUS = 1 << 10, 1 << 11
def bands(scenes, cloud): return [x[3:] for x in scenes if x[1] is not None and x[1] < cloud and x[2] is not None and not x[2] & (CLOUDS | CIRRUS)]
def usual(l):
    c = Counter(v for _, v in l if v is not None); return min(c, key=lambda k: (-c[k], k)) if c else None
def largest(l, plus, minus):
    found = [math.floor(F(10 ** 6 * (x[plus] - x[minus]), x[plus] + x[minus]) + F(1, 2)) if x[plus] + x[minus] else 0 for x in l if x[plus] is not None and x[minus] is not None and x[plus] >= 0 and x[minus] >= 0]; return max(found, default=None)
def wet(l): c = usual(l); return 0 if not l else None if c is None else int(c == 0)
def take_images(w, r, s, i): radar, scenes, world = w.groups(r, 2), w.groups(s, 6), w.groups(i, 2); w.end(); numbers([x[0] for l in (radar, scenes, world) for x in l]); return radar, scenes, world
def refuse_images(y, zone, cloud, radar, scenes, world):
    refuse(YEAR, not 1970 <= y <= 2199); refuse(ZONE, not -720 <= zone <= 840); refuse(SIZE, len(radar) > 100_000 or len(scenes) > 10_000 or len(world) > 100_000); refuse(TIME, any(beyond(x[0], 0, 10 ** 13) for l in (radar, scenes, world) for x in l))
    refuse(VALUE, beyond(cloud, 0, 10 ** 8) or anybeyond([v for _, v in radar], -BIG, BIG) or anybeyond([x[1] for x in scenes], 0, 10 ** 8) or anybeyond([x[2] for x in scenes], 0, 65_535) or anybeyond([v for x in scenes for v in x[3:]], -10 ** 9, 10 ** 9)); refuse(CLASS, anybeyond([c for _, c in world], 0, 255))
def ask_label(w):
    y, zone, cloud, n, m, s, i = numbers(w.take(7)); start, = w.take(1); given = w.take(n); need(m >= 0); steps = take_steps(w, m); _, scenes, world = take_images(w, 0, s, i)
    refuse(SIZE, n > 97 or m > 100); refuse(LABEL, beyond(start, 0, 255)); refuse(FIGURE, anybeyond(given, -BIG, BIG)); refuse(STEP, any(bad_step(x, n + 3) for x in steps)); refuse_images(y, zone, cloud, [], scenes, world)
    seen = bands(between(scenes, zone, *year(y, False)), cloud); made = [usual(between(world, zone, *year(y, False))), largest(seen, 0, 2), largest(seen, 2, 1)]; return [*made, *run(start, made + given, steps)]
def ask_water_images(w):
    gap, dry, y, zone, cloud, r, s, i = numbers(w.take(8)); need(0 <= gap <= 3 and 0 <= dry <= 1); radar, scenes, world = take_images(w, r, s, i); refuse_images(y, zone, cloud, radar, scenes, world)
    votes = [usual([(t, vote(v, (-BIG, -16_000_001))) for t, v in between(radar, zone, *month(y, k))]) if k < 4 else wet(between(world, zone, *month(y, k))) for k in range(12)]
    index = largest(bands(between(scenes, zone, *year(y, False)), cloud), 0, 2); return [*votes, index, *water(gap, dry, index, votes)]
def ask_trees_images(w):
    y, classes, years, needs, *gaps = take_trees(w); zone, i = numbers(w.take(2)); _, _, world = take_images(w, 0, 0, i); refuse_trees(y, classes, years, needs); refuse_images(y, zone, 0, [], [], world)
    c = usual(between(world, zone, *year(y, True))); return [c, *trees(y, classes, years, needs, *gaps, c)]
ASK = {1: ask_vote, 2: ask_count, 3: ask_steps, 4: ask_nearest, 5: ask_water, 6: ask_trees, 7: ask_label, 8: ask_water_images, 9: ask_trees_images}
def values(l):
    try: need(bool(l) and l[0] in ASK); return [0, *ASK[l[0]](Words(l[1:]))]
    except Refused as r: return [r.args[0]]
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def answer(l): return text(values(l))
