"""The rule of ../rule_2.md in exact numbers. The author of the second program should not open it."""
from collections import Counter
from fractions import Fraction as F
from rule_1 import Refused, in_outline, near, need

SIDE = 463_312_716_527_777_750            # of a pixel, in 10^-15 m
WEST, NORTH = -20_015_109_354 * 10 ** 12, 10_007_554_677 * 10 ** 12


# ---- section 2: pixels

def middle(g, r, c): return F(2 * g['x0'] + (2 * c + 1) * g['side'], 2), F(2 * g['y0'] - (2 * r + 1) * g['side'], 2)


def edges(parts): return [e for p in parts for r in p for e in zip(r, r[1:] + r[:1])]


def box(g, r, c): return g['x0'] + c * g['side'], g['y0'] - (r + 1) * g['side'], g['x0'] + (c + 1) * g['side'], g['y0'] - r * g['side']


def span(a, b, q):
    """The stretch of the edge in the closed square q, as shares of its length; None without one."""
    lo, hi = F(0), F(1)
    for i in (0, 1):
        d = b[i] - a[i]
        if d == 0:
            if not q[i] <= a[i] <= q[i + 2]: return None
            continue
        s, t = F(q[i] - a[i]) / d, F(q[i + 2] - a[i]) / d
        lo, hi = max(lo, min(s, t)), min(hi, max(s, t))
    return (lo, hi) if lo <= hi else None


def enters(a, b, q):
    s = span(a, b, q)
    if s is None: return False
    m = (s[0] + s[1]) / 2
    return all(q[i] < a[i] + m * (b[i] - a[i]) < q[i + 2] for i in (0, 1))


def members(outlines, g, claim='each'):
    """For each outline its pixels, as row * across + column, and whether they are only touched."""
    out = []
    window = []
    for o in outlines:
        pts = [p for part in o for r in part for p in r]
        if not pts: window.append(None); continue
        c0 = max((min(p[0] for p in pts) - g['x0']) // g['side'] - 1, 0); c1 = min((max(p[0] for p in pts) - g['x0']) // g['side'] + 1, g['across'] - 1)
        r0 = max((g['y0'] - max(p[1] for p in pts)) // g['side'] - 1, 0); r1 = min((g['y0'] - min(p[1] for p in pts)) // g['side'] + 1, g['down'] - 1)
        window.append([(r, c) for r in range(r0, r1 + 1) for c in range(c0, c1 + 1)])
    inside = [[] if w is None else [q for q in w if in_outline(o, *middle(g, *q))] for o, w in zip(outlines, window)]
    whole = inside
    if claim == 'last':
        owner = {q: i for i, l in enumerate(inside) for q in l}
        inside = [[q for q in l if owner[q] == i] for i, l in enumerate(inside)]
    for o, w, l, all_ in zip(outlines, window, inside, whole):
        touched = not l and w is not None
        if touched: l = [q for q in w if q in all_ or any(enters(a, b, box(g, *q)) for a, b in edges(o))]
        out.append(([r * g['across'] + c for r, c in l], bool(touched and l)))
    return out


def plane_area(parts):
    """Hundredths of a square metre. For rings that do not cross, holes inside, parts apart."""
    s = F(0)
    for p in parts:
        for i, r in enumerate(p):
            a = abs(sum(x[0] * y[1] - y[0] * x[1] for x, y in zip(r, r[1:] + r[:1])))
            s += F(a, 2) if i == 0 else -F(a, 2)
    return near(100 * s / 10 ** 30)


# ---- section 3: groups

def mean(groups, values, weights, n):
    out = []
    for g in range(n):
        v = [(w, x) for k, x, w in zip(groups, values, weights) if k == g and x is not None]
        out.append(F(sum(w * x for w, x in v), sum(w for w, _ in v)) if v else None)
    return out


def ratio(groups, top, bottom, n):
    out = []
    for g in range(n):
        v = [(a, b) for k, a, b in zip(groups, top, bottom) if k == g and a is not None and b is not None]
        b = sum(b for _, b in v)
        out.append(F(sum(a for a, _ in v), b) if b > 0 else None)
    return out


def median(groups, values, weights, n):
    out = []
    for g in range(n):
        v = [(x, w) for k, x, w in zip(groups, values, weights) if k == g and x is not None]
        total = sum(w for _, w in v)
        out.append(min((x for x, _ in v if 2 * sum(w for z, w in v if z <= x) >= total), default=None))
    return out


# ---- section 4: storage

def rounded(v, half):
    if half == 'even':
        f = v.__floor__(); d = v - f
        return f if d < F(1, 2) or d == F(1, 2) and f % 2 == 0 else f + 1
    return near(v)


def store(v, scale, kind, half='even'):
    low, high, gap = {'int16': (-32767, 32767, -32768), 'uint16': (0, 65534, 65535)}[kind]
    if v is None: return gap, 'missing'
    k = rounded(F(v) * scale, half)
    return (low, 'low') if k < low else (high, 'high') if k > high else (k, 'kept')


def moved(v, scale, kind, limit, side, half='even'):
    """Whether the stored number is on another side of a limit than the value."""
    k, state = store(v, scale, kind, half)
    if state == 'missing': return False
    test = (lambda x: x < limit) if side == 'below' else (lambda x: x <= limit)
    return test(F(v)) != test(F(k, scale))


# ---- section 5: the mask

def mask(parts, reach, x0=WEST, y0=NORTH, side=SIDE):
    pts = [p for part in parts for r in part for p in r]
    need(pts, 'No outline')
    c0 = (min(p[0] for p in pts) - reach - x0) // side; c1 = -((x0 - max(p[0] for p in pts) - reach) // side)
    r0 = (y0 - max(p[1] for p in pts) - reach) // side; r1 = -((min(p[1] for p in pts) - reach - y0) // side)
    g = dict(x0=x0 + c0 * side, y0=y0 - r0 * side, side=side, down=r1 - r0, across=c1 - c0)
    E = edges(parts)
    return g, r0, c0, [[int(in_outline(parts, *middle(g, r, c)) or any(close(a, b, box(g, r, c), reach) for a, b in E))
                        for c in range(c1 - c0)] for r in range(r1 - r0)]


def close(a, b, q, reach):
    if max(a[0], b[0]) < q[0] - reach or min(a[0], b[0]) > q[2] + reach or max(a[1], b[1]) < q[1] - reach or min(a[1], b[1]) > q[3] + reach: return False
    if span(a, b, q) is not None: return True
    for p in (a, b):
        d = [max(q[i] - p[i], 0, p[i] - q[i + 2]) for i in (0, 1)]
        if d[0] ** 2 + d[1] ** 2 <= reach ** 2: return True
    dx, dy = b[0] - a[0], b[1] - a[1]; n = dx * dx + dy * dy
    for x in (q[0], q[2]):
        for y in (q[1], q[3]):
            t = (x - a[0]) * dx + (y - a[1]) * dy
            if 0 < t < n and ((x - a[0]) * dy - (y - a[1]) * dx) ** 2 <= reach ** 2 * n: return True
    return False


# ---- section 6: tiles

def mosaic(tiles, size, row0, col0, down, across, inside, gap):
    """tiles: (h, v, made, rows). Returns the map and the tiles that are asked for and not there."""
    best = {}
    for h, v, made, a in tiles:
        need(len(a) == size and all(len(r) == size for r in a), 'Tile')
        if (h, v) not in best or made > best[h, v][0]: best[h, v] = (made, a)
    out, lacks = [], set()
    for r in range(down):
        row = []
        for c in range(across):
            (v, i), (h, j) = divmod(row0 + r, size), divmod(col0 + c, size)
            if inside[r][c] and (h, v) not in best: lacks.add((h, v))
            row.append(best[h, v][1][i][j] if inside[r][c] and (h, v) in best else gap)
        out.append(row)
    return out, sorted(lacks)


# ---- section 7: counts

def counts(labels, onset, crop=1, empty='missing'):
    """labels of weeks 19 to 43. None: no figures."""
    need(len(labels) == 25 and all(0 <= v <= 3 for v in labels), 'Labels')
    need(onset == -1 or 19 <= onset <= 43, 'Onset')
    if onset == -1: return None
    l = labels[onset - 19:]
    if not crop: return dict(weeks=len(l))
    often = [sum(v >= k for v in l) for k in range(4)]
    return dict(weeks=len(l), in_class=[l.count(k) for k in range(4)], often=often,
                strong=[near(F(1000 * sum(v for v in l if v >= k), n)) if n else 0 if empty == 'zero' else -1 for k, n in enumerate(often)])


# ---- section 8: the most frequent class

SPI_CUTS = [(-2_000, 1), (-1_500, 1), (-1_000, 1), (0, 1), (1_000, 1), (1_500, 1), (2_000, 1)]
CUTS = {'script': dict(vci=[(4_000, 1), (6_000, 1)], mai=[(2_500, 1), (5_000, 1)], spi=SPI_CUTS),
        'manual': dict(vci=[(4_000, 0), (6_000, 0)], mai=[(5_000, 1), (7_500, 1)], spi=SPI_CUTS)}


def step(v, cuts):
    """1 for the wettest class, one more for each limit that the value does not pass."""
    return 1 + sum(v < k or v == k and low for k, low in cuts)


def usual_class(values, cuts, low, high, empty='missing'):
    n = Counter(step(v, cuts) for v in values if low <= v <= high)
    if not n: return (0 if empty == 'missing' else len(cuts) + 1), 0
    k = max(n, key=lambda k: (n[k], k))
    return k, n[k]


# ---- section 9: causes

WORDS = 'normal', 'moderate', 'severe'
CLASS = {1: 'mild', 2: 'moderate', 3: 'severe'}


def levels(vci, mai, sown, usual):
    a = 0 if vci < 0 else 2 if vci < 4_000 else 1 if vci < 6_000 else 0
    b = 0 if mai < 0 else 2 if mai <= 5_000 else 1 if mai <= 7_500 else 0
    c = 0 if sown < 0 or usual <= 0 else 2 if 4 * sown <= 3 * usual else 1 if 20 * sown < 17 * usual else 0
    return a, b, c


def drought(l):
    two, one = sum(v == 2 for v in l), sum(v >= 1 for v in l)
    return 3 if two >= 2 and one == 3 else 2 if one >= 2 else 1


def text(k):
    c, (dry, scanty, spi), l = k
    names = [n for n, on in (('dry spell', dry), ('scanty rain', scanty), ('SPI', spi)) if on]
    return f"{CLASS[c]}: {' + '.join(names)}; VCI {WORDS[l[0]]}, MAI {WORDS[l[1]]}, area sown {WORDS[l[2]]}"


def causes(onset, windows, sown, usual, crop=1, least=6, top=3):
    """windows: for weeks 19 to 40 (dry spell, scanty, spi, vci, mai). None: not a drought year or not known."""
    need(len(windows) == 22, 'Windows'); need(onset == -1 or 19 <= onset <= 43, 'Onset'); need(0 <= least <= 25, 'Least'); need(1 <= top <= 22, 'Top')
    if onset == -1 or not crop: return None
    found = []
    for i, (dry, scanty, spi, vci, mai) in enumerate(windows):
        t = (int(dry), int(scanty), int(spi != -1_000_000 and spi < -1_500))
        l = levels(vci, mai, sown, usual)
        found.append((drought(l), t, l) if 19 + i >= onset and any(t) else None)
    week = [max((found[i][0] for i in range(max(0, w - 3), min(21, w) + 1) if found[i]), default=0) for w in range(25)]
    bad = sum(week[w] >= 2 for w in range(onset - 19, 25))
    if bad < least: return dict(bad=bad, year=0)
    out = dict(bad=bad, year=1)
    for name, of in (('worse', (2, 3)), ('mild', (1,))):
        n = Counter(k for k in found if k and k[0] in of)
        order = sorted(n, key=lambda k: (-n[k], -k[0], text(k)))
        out[name] = [(k, n[k]) for k in order[:top]]; out[name + '_windows'] = sum(n.values()); out[name + '_kinds'] = len(n)
    return out
