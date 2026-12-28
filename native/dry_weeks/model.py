"""The rule once more in plain Python, on fractions, from a line of the input to the line of the output. For tests only: the author is the one of
the proof, so it finds slips and no wrong reading. It also makes up questions."""
import math, re
from collections import Counter
from fractions import Fraction as F

def nearest(v): return math.floor(v + F(1, 2))
def cut_class(v, limits, drier): return 1 + sum(v < c or (v == c and drier) for c in limits)
LIMITS = {(1, 0): ((6000, 4000), True), (1, 1): ((6000, 4000), False), (2, 0): ((5000, 2500), True), (2, 1): ((7500, 5000), True)}
SPI = ((2000, 1500, 1000, 0, -1000, -1500, -2000), True)
def vci_level(v): return 0 if v == -1 or v >= 6000 else 1 if v >= 4000 else 2
def mai_level(v): return 0 if v == -1 or v > 7500 else 1 if v > 5000 else 2
def area_level(sown, usual):
    if sown == -1 or usual in (-1, 0): return 0
    share = F(sown, usual); return 2 if share <= F(3, 4) else 1 if share < F(17, 20) else 0
ORDER = ['  p', 'd p', 'dsp', 'ds ', 'd  ', ' sp', ' s ']  # dry, scanty, SPI
LEVELS = ['moderate', 'normal', 'severe']; NAMES = ['normal', 'moderate', 'severe']; CLASSES = [None, 'mild', 'moderate', 'severe']
def letters(d, s, p): return ('d' if d else ' ') + ('s' if s else ' ') + ('p' if p else ' ')

def weeks(q):
    onset, crop, empty, n, *labels = q
    if n != 25 or any(v not in (0, 1, 2, 3) for v in labels): return [10]
    if onset != -1 and not 19 <= onset <= 43: return [11]
    if crop not in (0, 1): return [12]
    if onset == -1: return [0]
    if crop == 0: return [0, 44 - onset]
    l = labels[onset - 19:]; often = [[v for v in l if v >= k] for k in range(4)]
    return [0, len(l), *(l.count(k) for k in range(4)), *map(len, often), *(nearest(1000 * F(sum(o), len(o))) if o else (0 if empty else -1) for o in often)]

def index(q):
    kind, limits, empty, n, *values = q
    if not 1 <= n <= 60: return [20]
    high = 10_000 if kind == 1 or (kind == 2 and limits == 0) else 100_000; low = -100_000 if kind == 3 else 0
    votes = Counter(cut_class(v, *(SPI if kind == 3 else LIMITS[kind, limits])) for v in values if low <= v <= high)
    if not votes: return [0, (8 if kind == 3 else 3) if empty else 0, 0]
    best = max(votes, key=lambda c: (votes[c], c)); return [0, best, votes[best]]

def marks(q): return [30] if not 1 <= q[0] <= 60 else [31] if set(q[1:]) - {0, 1} else [0, q.count(1) - (q[0] == 1)]
def area(q):
    if q[0] == 0: return [0, 1]
    if q[2] < 1: return [40]
    p = F(q[1], q[2]); return [0, 3 if p <= F(333, 10) else 2 if p <= 50 else 1]

def season(q):
    onset, crop, sown, usual, least, top, n, *rest = q; w = [rest[i:i + 5] for i in range(0, 5 * n, 5)]
    if n != 22: return [50]
    if onset != -1 and not 19 <= onset <= 43: return [51]
    if {crop, *(v for x in w for v in x[:2])} - {0, 1}: return [52]
    if not all((-100_000 <= p <= 100_000 or p == -1_000_000) and -1 <= v <= 10_000 and -1 <= m <= 100_000 for _, _, p, v, m in w) or not all(-1 <= a <= 10 ** 17 for a in (sown, usual)): return [53]
    if not 0 <= least <= 25: return [54]
    if not 1 <= top <= 22: return [55]
    if onset == -1 or crop == 0: return [0]
    a = area_level(sown, usual); found = {}
    for week, (d, s, p, v, m) in enumerate(w, 19):
        low = p != -1_000_000 and F(p, 1000) < F(-3, 2)
        if week >= onset and (d or s or low):
            l = [vci_level(v), mai_level(m), a]; c = 3 if l.count(2) >= 2 and 0 not in l else 2 if 3 - l.count(0) >= 2 else 1
            found[week] = (c, d, s, int(low), *l)
    labels = [max([found[s][0] for s in range(week - 3, week + 1) if s in found], default=0) for week in range(19, 44)]
    n = sum(v >= 2 for v in labels[onset - 19:])
    if n < least: return [0, n, 0]
    out = [0, n, 1, *labels]
    for classes in ((2, 3), (1,)):
        c = Counter(x for x in found.values() if x[0] in classes)
        l = sorted(c.items(), key=lambda e: (-e[1], -e[0][0], ORDER.index(letters(*e[0][1:4])), *(LEVELS.index(NAMES[v]) for v in e[0][4:])))[:top]
        out += [sum(c.values()), len(c), len(l), *(v for x, k in l for v in (*x, k))]
    return out

def named(q):
    c, d, s, p, v, m, a = q
    if not 1 <= c <= 3: return [60]
    if {d, s, p} - {0, 1} or not d + s + p: return [61]
    if {v, m, a} - {0, 1, 2}: return [62]
    return '0 %s: %s; VCI %s, MAI %s, area sown %s' % (CLASSES[c], ' + '.join(t for t, on in (('dry spell', d), ('scanty rain', s), ('SPI', p)) if on), NAMES[v], NAMES[m], NAMES[a])

def is_question(q):
    n = len(q); k = q[0] if q else 0
    return (k == 1 and n >= 5 and q[3] in (0, 1) and q[4] == n - 5) or (k == 2 and n >= 5 and q[1] in (1, 2, 3) and q[2] in (0, 1) and q[3] in (0, 1) and q[4] == n - 5) \
        or (k == 3 and n >= 2 and q[1] == n - 2) or (k == 4 and (n, q[1:2]) in ((2, [0]), (4, [1]))) or (k == 5 and n >= 8 and 5 * q[7] == n - 8) or (k == 6 and n == 8)
def model(line):
    words = [w for w in re.split('[ \t\r]', line) if w]
    if not all(re.fullmatch('-?[0-9]+', w) for w in words): return '1'
    q = list(map(int, words))
    if not is_question(q): return '2'
    r = (weeks, index, marks, area, season, named)[q[0] - 1](q[1:]); return r if isinstance(r, str) else ' '.join(map(str, r))

# Made-up questions. Few different values, those on both sides of the limits, so that ties and limits are common.
V = [-1, 0, 3999, 4000, 5999, 6000, 10_000]; M = [-1, 0, 5000, 5001, 7500, 7501, 100_000]; P = [-1_000_000, -100_000, -1501, -1500, 0, 100_000]
VALUES = {1: [-1, 0, 3999, 4000, 4001, 5999, 6000, 6001, 10_000, 10_001], 2: [-1, 0, 2500, 2501, 5000, 5001, 7500, 7501, 10_000, 10_001, 100_000, 100_001],
  3: [s * v + d for v in (0, 1000, 1500, 2000, 100_000) for s in (1, -1) for d in (-1, 0, 1)] + [-1_000_000]}
def made(r):
    """One question, in most cases one that is accepted."""
    k = r.choice((1, 2, 3, 4, 5, 5, 5, 5, 6)); onset = lambda: r.choice((-1, 19, 19, 20, 43, r.randint(19, 43)))
    if k == 1: q = [1, onset(), int(r.random() < .9), r.randint(0, 1), 25, *r.choices((0, 1, 2, 3), [r.random() for _ in range(4)], k=25)]
    elif k == 2: i = r.randint(1, 3); n = r.choice((1, 2, 3, 5, 9, 60)); some = r.sample(VALUES[i], r.randint(1, 6)); q = [2, i, r.randint(0, 1), r.randint(0, 1), n, *r.choices(some, k=n)]
    elif k == 3: n = r.choice((1, 2, 22, 60)); q = [3, n, *r.choices((0, 1), k=n)]
    elif k == 4: q = r.choice(([4, 0], [4, 1, r.randint(-5, 700), r.randint(1, 20)], [4, 1, 333, 10], [4, 1, 334, 10]))
    elif k == 5:
        usual = r.choice((-1, 0, 100, 10 ** 17)); sown = r.choice((-1, 0, *(max(usual, 0) * s // 100 + d for s in (75, 85) for d in (-1, 0, 1)))); sown = max(-1, min(sown, 10 ** 17))
        few = [[r.randint(0, 1), r.randint(0, 1), r.choice(P), r.choice(V), r.choice(M)] for _ in range(r.randint(1, 9))]
        q = [5, onset() if r.random() < .5 else 19, int(r.random() < .95), sown, usual, r.choice((0, 1, 5, 6)), r.choice((1, 2, 3, 3, 22)), 22, *(v for _ in range(22) for v in r.choice(few))]
    else: q = [6, r.randint(1, 3), r.randint(0, 1), r.randint(0, 1), r.randint(0, 1), *(r.randint(0, 2) for _ in range(3))]
    if r.random() < .15:  # one or two numbers that are out of range, or one too many or too few
        for _ in range(r.randint(1, 2)):
            i = r.randrange(len(q)); how = r.random()
            if how < .8: q[i] = r.choice((q[i] + 1, q[i] - 1, -2, 4, 18, 44, 26, 10 ** 17 + 1, -10 ** 6 - 1, 2 ** 62, -2 ** 63, 10 ** 30))
            elif how < .9: q.append(0)
            elif len(q) > 1: q.pop()
    return q
