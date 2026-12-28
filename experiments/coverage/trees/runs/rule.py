"""The rule of rule.md in Python, twice: `plain_*` pixel by pixel as in the words, the others fast on numpy arrays.
The author of the second program should not open this file."""
import math
from fractions import Fraction
import numpy as np

M, NONE = -1_000_000, -9_999                     # missing; no forest
HA, FRINGE, CIRCLE = 100_000_000, 50_000, 100_000   # cm2, mm, mm
GLC = [10, 11, 12, 20, 51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 120, 121, 122, 130, 140, 150, 152, 153, 181, 182, 183, 184, 185, 186, 187, 190, 200, 201, 202, 210, 220]
FOREST = [51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185]


# ---- the ground -------------------------------------------------------------------------------------------------------
def scales(lat):
    """mm per degree to the east and to the north at a latitude, as in zones/rule_1.md"""
    f = 1 / 298.257223563; e2 = f * (2 - f); p = math.radians(lat); w = 1 - e2 * math.sin(p) ** 2; a = 6378137000
    return math.floor(math.pi / 180 * a * math.cos(p) / math.sqrt(w) + .5), math.floor(math.pi / 180 * a * (1 - e2) / (w * math.sqrt(w)) + .5)


def ground(north, dx, dy, rows):
    """width and height in mm and area in cm2 of a pixel of each row"""
    out = []
    for r in range(rows):
        kx, ky = scales(north - (r + .5) * dy)
        out.append((math.floor(kx * dx + .5), math.floor(ky * dy + .5), math.floor(kx * dx * ky * dy / 100 + .5)))
    return np.array(out, np.int64).T


# ---- trees ------------------------------------------------------------------------------------------------------------
def tree(c): return M if c in (0, M) else int(c in (6, 13))


def usual(a, b, c, vote):
    if vote == 'class':
        v = a if a == b or a == c else b
        return tree(v)
    v = [tree(x) for x in (a, b, c)]
    return 1 if v.count(1) >= 2 else 0 if v.count(0) >= 2 else M


def glc(c, blank=M): return blank if c in (0, M) or c not in GLC else int(c in FOREST)


def usual_map(a, b, c, vote):
    a, b, c = (np.where(np.asarray(x) == M, 0, x) for x in (a, b, c))
    t = lambda x: (x == 6) | (x == 13)
    if vote == 'class':
        v = usual_class(a, b, c); return np.where(v == 0, M, t(v).astype(int))
    yes = sum(t(x).astype(int) for x in (a, b, c)); no = sum(((x != 0) & ~t(x)).astype(int) for x in (a, b, c))
    return np.where(yes >= 2, 1, np.where(no >= 2, 0, M))


def usual_class(a, b, c): return np.where((a == b) | (a == c), a, b)     # 0 for M


def both_steps(a, b, c, vote):
    """three years, then 25 m; also the pixels with a tie"""
    if vote == 'class': return coarser(usual_class(*(np.where(np.asarray(x) == M, 0, x) for x in (a, b, c))), 'class')
    t = usual_map(a, b, c, 'tree'); return coarser(np.where(t == 1, 6, np.where(t == 0, 8, 0)), 'tree')


def quarters(j):
    """source columns under target column j when a target pixel is 2.5 source pixels wide, with twice their part"""
    s = 5 * (j // 2)
    return [(s, 2), (s + 1, 2), (s + 2, 1)] if j % 2 == 0 else [(s + 2, 1), (s + 3, 2), (s + 4, 2)]


def coarser(classes, vote, tie=None):
    """trees on pixels of 25 m from classes on 10 m whose first corner is the same; also the pixels with a tie"""
    c = np.where(np.asarray(classes) == M, 0, classes); H, D = c.shape; h, d = math.ceil(H / 2.5), math.ceil(D / 2.5)
    p = np.zeros((h // 2 * 5 + 5, d // 2 * 5 + 5), c.dtype); p[:H, :D] = c
    W = np.zeros((14, h, d), int)
    for r2 in (0, 1):
        for c2 in (0, 1):
            for a, x in quarters(r2):
                for b, y in quarters(c2):
                    s = p[a::5, b::5][:(h - r2 + 1) // 2, :(d - c2 + 1) // 2]
                    for k in range(1, 14): W[k, r2::2, c2::2] += x * y * (s == k)
    known = W.sum(0)
    if vote == 'tree':
        t = W[6] + W[13]; return np.where(known == 0, M, (2 * t > known).astype(int)), (2 * t == known) & (known > 0)
    best = W.max(0); k = W.argmax(0)                                 # a tie to the smallest class
    return np.where(known == 0, M, np.isin(k, (6, 13)).astype(int)), ((W == best).sum(0) > 1) & (known > 0)


# ---- patches ----------------------------------------------------------------------------------------------------------
def near(join): return [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1) if (i, j) != (0, 0) and (join == 8 or i == 0 or j == 0)]


def plain_label(t, join):
    H, D = t.shape; lab = np.zeros((H, D), int); n = 0
    for r in range(H):
        for c in range(D):
            if t[r, c] == 1 and not lab[r, c]:
                n += 1; lab[r, c] = n; todo = [(r, c)]
                while todo:
                    y, x = todo.pop()
                    for i, j in near(join):
                        a, b = y + i, x + j
                        if 0 <= a < H and 0 <= b < D and t[a, b] == 1 and not lab[a, b]: lab[a, b] = n; todo.append((a, b))
    return lab, n


def label(t, join):
    try: from scipy import ndimage
    except ImportError: return plain_label(t, join)
    return ndimage.label(t == 1, np.ones((3, 3)) if join == 8 else None)


def plain_patches(t, w, h, a, outside=0, join=8, least=HA, width=FRINGE):
    """size: 1 large, 0 small, 2 no tree, M not known. fringe: 1, 0, M"""
    H, D = t.shape; at = lambda r, c: int(t[r, c]) if 0 <= r < H and 0 <= c < D else outside
    lab, n = plain_label(t, join); size = np.where(t == 0, 2, M); ring = np.where(t == 0, 0, M)
    for k in range(1, n + 1):
        cells = np.argwhere(lab == k); area = sum(int(a[r]) for r, _ in cells)
        doubt = any(at(r + i, c + j) == M for r, c in cells for i, j in near(join))
        size[lab == k] = 1 if area >= least else M if doubt else 0
        if size[tuple(cells[0])] == 0: ring[lab == k] = 0
        if size[tuple(cells[0])] == 1:
            for r, c in cells:
                x, y, seen = int(w[r]), int(h[r]), set()
                for i in range(-(width // y) - 1, width // y + 2):
                    for j in range(-(width // x) - 1, width // x + 2):
                        gx, gy = max(2 * abs(j) - 1, 0) * x, max(2 * abs(i) - 1, 0) * y
                        if gx * gx + gy * gy < 4 * width * width: seen.add(at(r + i, c + j))
                ring[r, c] = 1 if 0 in seen else M if M in seen else 0
    return size, ring


def reach(w, h, far, square):
    """for each line distance i: how many columns to each side are near enough, -1 for none"""
    out = []; i = 0
    while True:
        gy = max(2 * i - 1, 0) * h if square else 2 * i * h
        if not (gy < 2 * far if square else gy <= 2 * far): break
        j = 0
        while True:
            gx = max(2 * j + 1, 0) * w if square else 2 * (j + 1) * w
            ok = gx * gx + gy * gy < 4 * far * far if square else gx * gx + gy * gy <= 4 * far * far
            if not ok: break
            j += 1
        out.append(j); i += 1
    return tuple(out)


def counts(flags, w, h, far, square, beyond):
    """number of flagged pixels near each pixel; `beyond` tells whether pixels outside the grid are flagged"""
    H, D = flags.shape; shapes = [reach(int(x), int(y), far, square) for x, y in zip(w, h)]
    p = max(max(len(s), max(s) + 1) for s in shapes)
    f = np.full((H + 2 * p, D + 2 * p), bool(beyond)); f[p:p + H, p:p + D] = flags
    s = np.concatenate([np.zeros((H + 2 * p, 1), np.int32), np.cumsum(f, 1, dtype=np.int32)], 1); out = np.zeros((H, D), np.int32)
    r = 0
    while r < H:
        e = r
        while e < H and shapes[e] == shapes[r]: e += 1
        for i, j in enumerate(shapes[r]):
            for k in {i, -i}:
                rows = s[p + r + k:p + e + k]; out[r:e] += rows[:, p + j + 1:p + j + 1 + D] - rows[:, p - j:p - j + D]
        r = e
    return out


def patches(t, w, h, a, outside=0, join=8, least=HA, width=FRINGE):
    lab, n = label(t, join); H, D = t.shape
    area = np.bincount(lab.ravel(), np.broadcast_to(np.asarray(a)[:, None], (H, D)).ravel().astype(float), n + 1)
    q = np.full((H + 2, D + 2), outside == M); q[1:-1, 1:-1] = t == M; d = np.zeros((H, D), bool)
    for i, j in near(join): d |= q[1 + i:H + 1 + i, 1 + j:D + 1 + j]
    doubt = np.bincount(lab.ravel(), d.ravel(), n + 1) > 0
    code = np.where(area >= least, 1, np.where(doubt, M, 0)); size = np.where(t == 1, code[lab], np.where(t == 0, 2, M))
    no, un = counts(t == 0, w, h, width, True, outside == 0) > 0, counts(t == M, w, h, width, True, outside == M) > 0
    ring = np.where(size == 1, np.where(no, 1, np.where(un, M, 0)), np.where((size == 0) | (size == 2), 0, M))
    return size, ring


CHANGE = {(0, 0): 0, (1, 1): 1, (0, 1): 2, (1, 0): 3, (2, 0): 4, (2, 1): 5, (0, 2): 6, (1, 2): 7, (2, 2): 8}
def change(a, b):
    out = np.full(np.shape(a), M)
    for (x, y), k in CHANGE.items(): out[(a == x) & (b == y)] = k
    return out


# ---- trees among shrubs -----------------------------------------------------------------------------------------------
def plain_context(c, w, h, outside=M, far=CIRCLE):
    """c: classes, 0 or M missing. 1 tree among shrubs, 2 shrub near one, 0, M"""
    H, D = c.shape
    def kind(r, k):
        if not (0 <= r < H and 0 <= k < D): return outside
        v = c[r, k]; return M if v in (0, M) else 6 if v in (6, 13) else 12 if v == 12 else 0
    def circle(r, k):
        x, y = int(w[r]), int(h[r])
        return [(r + i, k + j) for i in range(-(far // y), far // y + 1) for j in range(-(far // x), far // x + 1) if (i * y) ** 2 + (j * x) ** 2 <= far * far]
    among = {}
    for r in range(H):
        for k in range(D):
            if kind(r, k) != 6: among[r, k] = M if kind(r, k) == M else 0; continue
            v = [kind(*p) for p in circle(r, k)]; s, u = v.count(12), v.count(M)
            among[r, k] = 1 if 2 * s > len(v) else 0 if 2 * (s + u) <= len(v) else M
    out = np.zeros((H, D), int)
    for r in range(H):
        for k in range(D):
            if kind(r, k) == 12:
                v = [among.get(p, M if outside == M else 0) for p in circle(r, k)]; out[r, k] = 2 if 1 in v else M if M in v else 0
            else: out[r, k] = among[r, k]
    return out


def context(c, w, h, outside=M, far=CIRCLE):
    gone = (c == 0) | (c == M); t, s = (c == 6) | (c == 13), c == 12; un = outside == M
    N = counts(np.ones(c.shape, bool), w, h, far, False, True); S = counts(s, w, h, far, False, False); U = counts(gone, w, h, far, False, un)
    among = np.where(gone, M, np.where(~t, 0, np.where(2 * S > N, 1, np.where(2 * (S + U) <= N, 0, M))))
    one, may = counts(among == 1, w, h, far, False, False) > 0, counts(among == M, w, h, far, False, un) > 0
    return np.where(s, np.where(one, 2, np.where(may, M, 0)), among)


def usual_context(a, b, c, tie='smallest'):
    two = np.where((a == b) | (a == c), a, np.where(b == c, b, M)); found = (a == b) | (a == c) | (b == c); gap = (a == M) | (b == M) | (c == M)
    return np.where(found, two, np.where(gap, M, np.minimum(np.minimum(a, b), c) if tie == 'smallest' else b))


# ---- canopy and overall change ----------------------------------------------------------------------------------------
def canopy(v, t, unknown, blank='drop'):
    return np.where(t == M, M, np.where(t == 0, NONE, np.where(v == M, NONE if blank == 'drop' else unknown, v)))


def overall(loss, gain, health, blank='drop', clash='order', gaps='open'):
    loss, gain, health = map(np.asarray, (loss, gain, health))
    if gaps == 'none': loss, gain = np.where(loss == M, 0, loss), np.where(gain == M, 0, gain)
    L, G, stays = (loss >= 2) & (loss <= 5), (gain >= 2) & (gain <= 5), gain == 1
    out = np.full(loss.shape, NONE); out[stays] = 0; out[L] = -2; out[G] = 2
    take = stays & np.isin(health, [-1, 1, 3, 4, 5]); out[take] = health[take]
    if blank == 'name': out[stays & (health == M) & (out == 0)] = 5
    if clash == 'open': out[((loss == 1) != (gain == 1)) | (L & G)] = M
    out[(loss == M) | (gain == M)] = M
    return out
