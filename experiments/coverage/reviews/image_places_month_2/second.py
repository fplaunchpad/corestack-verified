"""A month of evapotranspiration, from the words of rule_11.md (sections 2, 3, 4, 6), rule_10.md (section 2), rule_8.md (section 3) and rule_1.md (section 2).
Written before the proofs, the models and the two other second programs were read. answer(question) takes the words of a line for image_places_month_et.
ORDER 'images last' is the rule. 'cells last' is the other order of the two means, to see which questions tell them apart. PARTS 'alike' is the rule, 'code' the weights of Earth Engine."""
from fractions import Fraction as F
import math
G = 10 ** 9; DAY = 86_400_000; HALF = DAY // 2; T13 = 10 ** 13; E18 = 10 ** 18; LAST = 84_005
NAMES = 'Window . Size Scene Time Position Block Weather Cells Tree Scale'.split()
class Refused(Exception): pass

def civil(y, m):
    """The day number of the first of a month, m from 0 on counted through the years."""
    y += m // 12; m %= 12; n = 0
    n = 365 * (y - 1970) + (y - 1969) // 4 - (y - 1901) // 100 + (y - 1601) // 400
    leap = y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)
    return n + sum((31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[:m])
def windows(way, a, b, c, d, e):
    """The windows, and whether their number is one of the range. [None] for a window that is refused."""
    if way == 0: ws = [(a, b)]; size = True; bad = a > b or min(a, b) < DAYS[0]
    elif way == 1:
        if not (1970 <= a <= 2199 and 1 <= b <= 12): return None, True
        size = 1 <= c <= 1000; k = min(max(c, 0), 5000); ws = [(civil(a, b - 1 + i), civil(a, b + i)) for i in range(k)]; bad = False
        if c > 5000: return None, False
    elif way == 2:
        if not 1970 <= a <= 2199: return None, True
        ws = [(civil(a, 6), civil(a + 1, 6))]; size = True; bad = False
    else: raise NotImplementedError
    return (None if bad or any(t > LAST for _, t in ws) else ws), size
DAYS = (0, LAST)

def feature(f, s, w):
    """Whether the feature is at most a limit is asked with exact numbers. This gives a fraction, or a test for the feature with the root."""
    b = [None, *map(F, s[:7])]; T = s[7]
    ratio = lambda u, v: F(0) if u + v == 0 else (u - v) / (u + v)
    if f == 0: return None
    if f == 1: return ratio(b[5], b[6])
    if f == 2: return ratio(b[5], b[4])
    if f == 3: return ratio(b[3], b[5])
    if f == 4: return F(3, 2) * (b[5] - b[4]) / (b[5] + b[4] + F(1, 2))
    if f == 5: return ratio(b[6], b[5])
    if f == 6: return ratio(b[5], b[7])
    if f == 7: return (F(356, 1000) * b[1] + F(130, 1000) * b[2] + F(373, 1000) * b[3] + F(85, 1000) * b[4] + F(72, 1000) * b[5] - F(18, 1000)) / F(1016, 1000)
    if f == 8: return F(341802, 10 ** 8) * T + 149
    return w[f - 9] / G
def at_most(f, limit, s, w):
    limit = F(limit, G)
    if f: return feature(f, s, w) <= limit
    x = 2 * s[4] + 1; under = x * x - 8 * (s[4] - s[3]); left = x - 2 * limit      # (x - root) / 2 <= limit when left <= root
    return left <= 0 or left * left <= under
def walk(tree, s, w):
    n = tree[0]
    while len(n) > 1: n = tree[n[2] if at_most(n[0], n[1], s, w) else n[3]]
    return n[0]
def good_tree(t):
    if not 1 <= len(t) <= 100_000: return False
    named = []
    for i, n in enumerate(t):
        if len(n) == 1:
            if abs(n[0]) > 10 ** 9: return False
        else:
            f, l, y, z = n
            if not (0 <= f <= 25 and abs(l) <= E18 and i < y < len(t) and i < z < len(t)): return False
            named += [y, z]
    return sorted(named) == list(range(1, len(t)))

def cell(q, k, corner, weather, order, parts):
    """The number of a cell of the grid for one day: weather is the images of the day."""
    x0, y0, width, height = q['block']; n = 4 if q['degree'] else 1; i, j = corner
    def num(im, di, dj): return im[1][k][(n * j + dj - y0) * width + n * i + di - x0]
    def together(vals):
        """The 16, or the one, by their places."""
        if n == 1: return vals[0][0]
        if parts == 'alike':
            here = [v for r in vals for v in r if v is not None]; return F(sum(here)) / len(here) if here else None
        top = low = F(0)
        for gj in (0, 2):
            for gi in (0, 2):
                here = [vals[gj + d][gi + e] for d in (0, 1) for e in (0, 1) if vals[gj + d][gi + e] is not None]
                if here: g = (64, 128, 191, 255)[len(here) - 1]; top += g * F(sum(here)) / len(here); low += g
        return top / low if low else None
    def mean(l):
        l = [v for v in l if v is not None]; return F(sum(l)) / len(l) if l else None
    if order == 'images last': return mean([together([[num(im, d, e) for d in range(n)] for e in range(n)]) for im in weather])
    return together([[mean([num(im, d, e) for im in weather]) for d in range(n)] for e in range(n)])

def place(q):
    per = 1 if q['degree'] else 4
    C, L = per * (F(q['x'], G) + 180) - F(1, 2), per * (90 - F(q['y'], G)) - F(1, 2); k, r = math.floor(C), math.floor(L); right, down = C - k, L - r
    return [((k, r + 1), (1 - right) * down), ((k + 1, r + 1), right * down), ((k, r), (1 - right) * (1 - down)), ((k + 1, r), right * (1 - down))]
def quantities(q, t, order='images last', parts='alike'):
    """The 17 numbers at the pixel on the day of the time t in billionths, None for one that is missing, or None without an image."""
    day = [im for im in q['weather'] if t - HALF <= im[0] < t + HALF]
    if not day: return None
    out = []
    for k in range(17):
        there = [(w, cell(q, k, c, day, order, parts)) for c, w in place(q) if w]
        if any(v is None for _, v in there) and not q['leave']: out.append(None); continue
        there = [(w, v) for w, v in there if v is not None]; out.append(sum(w * v for w, v in there) / sum(w for w, _ in there) if there else None)
    return out
def value(q, scene, order='images last', parts='alike'):
    t, s = scene
    if None in s: return None
    w = quantities(q, t, order, parts)
    if w is None or None in w: return None
    return F(sum(walk(tr, s, w) for tr in q['trees']), len(q['trees']))
def nearest(v): return math.floor(v + F(1, 2))

def refused(q):
    ws, size = windows(*q['windows']); names = []
    if ws is None: return 'Window'
    if not size or len(q['scenes']) > 400 or len(q['weather']) > 5000: return 'Size'
    if any(v is not None and not 0 <= v <= 65535 for _, s in q['scenes'] for v in s): return 'Scene'
    ts = [w[0] for w in q['weather']]
    if any(not 0 <= t <= T13 for t in [s[0] for s in q['scenes']] + ts) or any(a >= b for a, b in zip(ts, ts[1:])): return 'Time'
    if abs(q['x']) > 180 * G or abs(q['y']) > 60 * G: return 'Position'
    x0, y0, w, h = q['block']
    if not (1 <= w <= 400 and 1 <= h <= 400 and 0 <= x0 and 0 <= y0 and x0 + w <= 1440 and y0 + h <= 600): return 'Block'
    if any(v is not None and abs(v) > E18 for im in q['weather'] for l in im[1] for v in l): return 'Weather'
    n = 4 if q['degree'] else 1
    if any(w_ and not (x0 <= n * i and n * i + n <= x0 + w and y0 <= n * j and n * j + n <= y0 + h) for (i, j), w_ in place(q)): return 'Cells'
    if not 1 <= len(q['trees']) <= 1000 or not all(map(good_tree, q['trees'])): return 'Tree'
    if not (1 <= q['a'] <= G and 1 <= q['b'] <= G): return 'Scale'
def answer(q, order='images last', parts='alike'):
    name = refused(q)
    if name: return [11 + NAMES.index(name)]
    ws, _ = windows(*q['windows']); values = [(s[0], value(q, s, order, parts)) for s in q['scenes']]; out = [0]
    for f, t in ws:
        here = [v for z, v in values if f * DAY <= z < t * DAY]; there = [v for v in here if v is not None]
        out += [nearest(sum(there) / len(there) * q['a'] / q['b']), 0, len(here), len(there)] if there else [None, 2 if here else 1, len(here), 0]
    return out

def line(q):
    l = [*q['windows'], q['x'], q['y'], *q['block'], int(q['degree']), int(q['leave']), q['a'], q['b'], len(q['scenes'])]
    for t, s in q['scenes']: l += [t, *s]
    l.append(len(q['weather']))
    for t, lists in q['weather']:
        l.append(t)
        for c in lists: l += c
    l.append(len(q['trees']))
    for t in q['trees']:
        l.append(len(t))
        for n in t: l += [0, *n] if len(n) == 1 else [1, *n]
    return ' '.join('M' if v is None else str(v) for v in l)
def show(a): return ' '.join('M' if v is None else str(v) for v in a)
