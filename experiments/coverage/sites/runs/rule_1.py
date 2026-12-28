"""Sections 2 to 7 of rule_1.md in exact numbers. Slow and close to the words."""
from fractions import Fraction as F
from math import isqrt
M = None                      # missing
DEG = 10 ** 15                # units in a degree


def near(v):
    v = F(v) + F(1, 2)
    return v.numerator // v.denominator


def root(q):
    """nearest whole number to the root of q >= 0"""
    q = F(q); d = isqrt(q.numerator // q.denominator)
    while (2 * d + 1) ** 2 <= 4 * q: d += 1
    return d


def edges(ring):
    return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]


def in_ring(p, ring):
    n = 0
    for (ax, ay), (bx, by) in edges(ring):
        if (ay > p[1]) != (by > p[1]) and ax + F(p[1] - ay) * (bx - ax) / (by - ay) > p[0]: n += 1
    return n % 2 == 1


def inside(p, outline):
    return any(sum(in_ring(p, r) for r in part) % 2 for part in outline)


def share(P, Q, outline):
    d = (Q[0] - P[0], Q[1] - P[1]); cut = {F(0), F(1)}
    for part in outline:
        for ring in part:
            for a, b in edges(ring):
                e = (b[0] - a[0], b[1] - a[1]); w = (a[0] - P[0], a[1] - P[1])
                c = d[0] * e[1] - d[1] * e[0]
                if c:
                    s = F(w[0] * e[1] - w[1] * e[0], c)
                    if 0 < s < 1: cut.add(s)
                elif d != (0, 0) and w[0] * d[1] == w[1] * d[0]:
                    for z in (a, b):
                        s = F((z[0] - P[0]) * d[0] + (z[1] - P[1]) * d[1], d[0] ** 2 + d[1] ** 2)
                        if 0 < s < 1: cut.add(s)
    c = sorted(cut)
    return sum(((t - s) for s, t in zip(c, c[1:])
                if inside((P[0] + (s + t) / 2 * d[0], P[1] + (s + t) / 2 * d[1]), outline)), F(0))


def size(outlines, more=0):
    """outlines, parts, rings and corners"""
    return more + sum(1 + sum(1 + len(r) for r in part) for o in outlines for part in o)


def density(outline, lines, kx, ky, area, times):
    if size([outline]) + sum(1 + sum(1 + len(p) for p in l) for _, l in lines) > 10 ** 8: return "Long"
    if not (1 <= kx <= 120_000_000 and 1 <= ky <= 120_000_000): return "Scale"
    if not 0 <= area <= 10 ** 17: return "Area"
    for x, y in [p for part in outline for r in part for p in r] + [p for _, l in lines for s in l for p in s]:
        if abs(x) > 180 * DEG or abs(y) > 60 * DEG: return "Corner"
    if times not in (1, 100): return "Times"
    if any(abs(o) > 10 ** 6 for o, _ in lines): return "Order"
    L = [F(0)] * 12
    for order, line in lines:
        for part in line:
            for P, Q in zip(part, part[1:]):
                q = F(((Q[0] - P[0]) * kx) ** 2 + ((Q[1] - P[1]) * ky) ** 2, DEG ** 2)
                L[order if 1 <= order <= 11 else 0] += share(P, Q, outline) * root(q * 10 ** 6)
    per = [M if area == 0 else near(F(10 ** 7 * times) * L[k] * (65 - 5 * k) / (385 * area)) for k in range(1, 12)]
    return {"length": [near(l / 1000) for l in L[1:]], "other": near(L[0] / 1000),
            "plain": M if area == 0 else near(10 ** 7 * sum(L[1:]) / area),
            "weighted": M if area == 0 else near(F(10 ** 7 * times) * sum(L[k] * (65 - 5 * k) for k in range(1, 12)) / (385 * area)),
            "orders": per}


def enters(P, Q, x0, x1, y0, y1):
    """the edge has a point strictly in the square"""
    lo, hi = F(0), F(1); lo_open = hi_open = False
    for p, d, a, b in ((P[0], Q[0] - P[0], x0, x1), (P[1], Q[1] - P[1], y0, y1)):
        if d == 0:
            if not a < p < b: return False
            continue
        s, t = sorted((F(a - p) / d, F(b - p) / d))
        if s >= lo: lo, lo_open = s, True
        if t <= hi: hi, hi_open = t, True
    return lo < hi or (lo == hi and not lo_open and not hi_open)


def paint(items, side, edge, take):
    if size([o for o, _ in items], len(items)) > 10 ** 8: return "Long"
    if not 1 <= side <= DEG: return "Side"
    pts = [p for o, _ in items for part in o for r in part for p in r]
    if any(abs(x) > 180 * DEG or abs(y) > 60 * DEG for x, y in pts): return "Corner"
    if any(v is not M and abs(v) > 10 ** 15 for _, v in items): return "Value"
    if not pts: return "Empty"
    w, e = min(p[0] for p in pts), max(p[0] for p in pts); s, n = min(p[1] for p in pts), max(p[1] for p in pts)
    f = (lambda v: v // side) if edge == "cut" else (lambda v: -(-v // side))
    cols, rows = f(e - w), f(n - s)
    if cols == 0 or rows == 0: return "Small"
    if cols * rows > 10 ** 9: return "Large"
    out = []
    for r in range(rows):
        line = []
        for c in range(cols):
            v = M; x0, y1 = w + c * side, n - r * side
            for o, val in items:
                hit = inside((x0 + F(side, 2), y1 - F(side, 2)), o) or take == "touched" and any(
                    enters(a, b, x0, x0 + side, y1 - side, y1) for part in o for ring in part for a, b in edges(ring))
                if hit: v = val
            line.append(v)
        out.append(line)
    return out


CUTS, SKIP = " ,/\\()&*-", {"and", "in", "of", "or", "to", "with"}


def low(t):
    return "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in t)


def words(t, skip, once):
    if t is M: return []
    for c in CUTS: t = t.replace(c, " ")
    w = [x for x in low(t).split(" ") if x and not (skip and x in SKIP)]
    return list(dict.fromkeys(w)) if once else w


def found(rock, aq, how, skip, once):
    if aq is M: return 0
    if how == "word": s = set(words(aq, 0, 0)); return sum(x in s for x in words(rock, skip, once))
    return sum(x in low(aq) for x in words(rock, skip, once))


def rock_class(rock, aquifers, may=None, how="word", skip=1, once=1):
    """rock: (group, name, age). aquifers: (principal, major, age, factor). Answer: number, score, class, open"""
    texts = [*rock] + [t for a in aquifers for t in a[:3]]
    if len(aquifers) > 10 ** 6 or len(may or ()) > 10 ** 6 or any(t is not M and len(t) > 10_000 for t in texts): return "Long"
    if any(abs(k) > 10 ** 6 for k in may or ()): return "May"
    if any(f is not M and not 0 <= f <= 10_000 for *_, f in aquifers): return "Factor"
    g, n, a = rock; best = (0, 0); every = []
    for j, (pr, ma, ag, fac) in enumerate(aquifers, 1):
        if may is not None and j not in may: continue
        z = lambda r, q: found(r, q, how, skip, once)
        fit = z(g, pr) + z(n, ma) + z(n, pr) + z(g, ma)
        if fit == 0: continue
        t = fit + z(a, ag); every.append((t, by_factor(fac)))
        if t > best[1]: best = (j, t)
    if best[0] == 0: return (0, 0, M, False)
    c = by_factor(aquifers[best[0] - 1][3])
    return (*best, c, any(t == best[1] and k != c for t, k in every))


def by_factor(f):
    return M if f is M else 3 if f < 1000 else 2 if f <= 1500 else 1


def recharge(pixels, limits="own"):
    """pixels: (region, density, lineament, rock)"""
    if len(pixels) > 10 ** 9: return "Long"
    if limits != "own" and max(map(abs, limits)) > 10 ** 15: return "Bounds"
    if limits != "own" and limits[0] > limits[1]: return "Limits"
    if any(d is not M and abs(d) > 10 ** 15 for _, d, _, _ in pixels): return "Density"
    known = [d for g, d, _, _ in pixels if g and d is not M]
    lo, hi = (min(known, default=0), max(known, default=0)) if limits == "own" else limits
    out = []
    for g, d, l, k in pixels:
        if not g or M in (d, l, k): out.append(M); continue
        s = 1 if 1000 * (d - lo) <= 334 * (hi - lo) else 2 if 1000 * (d - lo) <= 667 * (hi - lo) else 3
        out.append(1 if l == 1 or s * k <= 2 else 2 if s * k <= 4 else 3)
    return out


def heights(H, W, h, east, south):
    """the reason to refuse a map of heights, or nothing"""
    if not (1 <= H <= 40_000 and 1 <= W <= 40_000): return "Size"
    if len(east) != H or len(south) != H: return "Lists"
    if any(not 1000 <= v <= 10 ** 6 for v in [*east, *south]): return "Ground"
    if len(h) != H or any(len(r) != W for r in h): return "Map"
    if any(v is not M and not -100_000 <= v <= 10 ** 6 for r in h for v in r): return "Height"


def steep(h, east, south):
    """square of the tangent for each pixel; h in cm, sizes in mm"""
    H, W = len(h), len(h[0]); g = lambda r, c: h[r][c] if 0 <= r < H and 0 <= c < W else M
    def one(a, own, b, size):
        if a is not M and b is not M: return F(10 * (b - a), 2 * size)
        if b is not M: return F(10 * (b - own), size)
        if a is not M: return F(10 * (own - a), size)
        return M
    out = []
    for r in range(H):
        for c in range(W):
            if h[r][c] is M: out.append((M, M)); continue
            out.append((one(g(r, c - 1), h[r][c], g(r, c + 1), east[r]), one(g(r - 1, c), h[r][c], g(r + 1, c), south[r])))
    return out


def clart(pixels, gap="leave", top="own"):
    """pixels: (region, recharge, T)"""
    if len(pixels) > 10 ** 9: return "Long"
    if top != "own" and not 0 <= top <= 10 ** 6: return "Top"
    if any(t is not M and not (0 <= t <= 242_000_000 and F(t).denominator <= 16 * 10 ** 24) for _, _, t in pixels): return "Slope"
    ts = [t for g, _, t in pixels if g and t is not M]
    T = max(ts, default=F(0)) if top == "own" else F(top, 10_000) ** 2
    out = []
    for g, k, t in pixels:
        if not g or k is M or t is M: out.append(M)
        elif 100 * t > 9 * T: out.append(5)
        elif T > 0 and 16 * t >= T: out.append(4)
        elif 25 * t <= T or k == 2 or gap == "fill": out.append(k)
        else: out.append(0)
    return out


RANGES = {"1-2%": (100, 200), "6 - 8%": (600, 800), "1-1.5%": (100, 150), "2-3%": (200, 300), "1-2.5": (100, 250),
          "8 - 16%": (800, 1600), "8 - 15%": (800, 1500), "6 - 10%": (600, 1000), "6 - 15%": (600, 1500), "8 - 20%": (800, 2000),
          "8 - 10%": (800, 1000), "6 - 12%": (600, 1200), "6 - 16%": (600, 1600), "8 - 12%": (800, 1200), "8 - 18%": (800, 1800), "1.5-2%": (150, 200)}
SINGLE = {"Upto 1%": 100, "Upto 1.2%": 120, "Upto 1.5%": 150, "Up to 1.5%": 150, "Upto 2%": 200, "Upto 2.5%": 250, "Upto 3%": 300,
          "Upto 3 %": 300, "Upto 3.5%": 350, "Upto -3.5%": 350, "Upto 4%": 400, "Upto 5%": 500, "Upto 5-2%": 500, "Upto 6%": 600,
          "Upto 8%": 800, "0.08": 800, "Upto 9%": 900, "Upto 15%": 1500}
NONE = {"", "-", "Not Explored"}


def yields(texts, take="top"):
    if len(texts) > 10 ** 6 or any(t is not M and len(t) > 10_000 for t in texts): return "Long"
    out = []
    for i, t in enumerate(texts, 1):
        t = "" if t is M else t.strip(" ")
        if t in NONE: out.append(M)
        elif t in SINGLE: out.append(SINGLE[t])
        elif t in RANGES: a, b = RANGES[t]; out.append(b if take == "top" else (a + b) // 2)
        else: return ("Text", i)
    return out
