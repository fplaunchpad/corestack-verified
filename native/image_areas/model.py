"""Sections 2 and 3 of the rule in Python, written from its words and the format in README.md, for runner_test.py. A test and no proof.
`model(l)` is the text that OUT has to have for the row of numbers l, and `made(r)` a question by the random numbers r."""
import math
from fractions import Fraction as Q
M = -10 ** 18; T = 10 ** 13
def nearest(v): return math.floor(v + Q(1, 2))
def within(v, low, high, gaps=False): return low <= v <= high or gaps and v == M
def groups(l):
    n, G, I, lo, hi, least, a, b = l[1:9]
    if not (within(n, 0, 10 ** 7) and within(G, 1, 300) and within(I, 0, 1000) and n * I <= 10 ** 9): return 11
    long_ = l[9:9 + G]
    if len(long_) < G: return 2
    if any(k != -1 and not within(k, 1, 256) for k in long_): return 11
    rest = l[9 + G:]; lists = []
    for k in long_: lists.append(None if k == -1 else rest[:k]); rest = rest[max(k, 0):]
    if len(rest) != (2 + I) * n or len(l) != 9 + G + sum(max(k, 0) for k in long_) + (2 + I) * n: return 2
    weight, class_, values = rest[:n], rest[n:2 * n], rest[2 * n:]
    if not all(within(w, 1, 10 ** 12) for w in weight): return 12
    if not all(within(c, 0, 255, True) for c in class_) or not all(within(c, 0, 255) for g in lists if g is not None for c in g): return 13
    if not (within(lo, -T, T) and within(hi, -T, T) and lo <= hi): return 14
    if not all(within(v, -T, T, True) for v in values): return 15
    if not within(least, 0, 10 ** 6): return 16
    if not (within(a, 1, 10 ** 9) and within(b, 1, 10 ** 12)): return 17
    W = sum(weight); out = [n, W, sum(w for w, c in zip(weight, class_) if c == M)]; behind = []
    for g in lists:
        inside = [i for i in range(n) if g is None or class_[i] != M and class_[i] in set(g)]; S = sum(weight[i] for i in inside); out += [len(inside), S, nearest(Q(10 ** 6 * S, W)) if n else None]
        for t in range(I):
            known = [i for i in inside if values[t * n + i] != M and lo <= values[t * n + i] <= hi]; K = sum(weight[i] for i in known)
            why = 1 if not n else 2 if not inside else 3 if not known else 4 if K * 10 ** 6 < least * S else 0
            behind += [nearest(Q(a * sum(weight[i] * values[t * n + i] for i in known), K * b)) if not why else None, why, len(known), K, nearest(Q(10 ** 6 * K, S)) if inside else None]
    return out + behind
def rings(l):
    n, R, m, px, py, h, kx, ky, inner, step = l[1:11]
    if not (within(n, 0, 10 ** 7) and within(R, 1, 255) and within(m, 1, 256)): return 21
    if len(l) != 11 + m + 4 * n: return 2
    if not (within(px, -180 * 10 ** 9, 180 * 10 ** 9) and within(py, -60 * 10 ** 9, 60 * 10 ** 9)): return 22
    if not (within(kx, 1, 112 * 10 ** 6) and within(ky, 1, 112 * 10 ** 6)): return 23
    if not (within(inner, 0, 10 ** 7) and within(step, 1, 10 ** 7)): return 24
    wanted = l[11:11 + m]; x, y, class_, height = (l[11 + m + k * n:11 + m + (k + 1) * n] for k in range(4))
    if not (all(within(v, -180 * 10 ** 9, 180 * 10 ** 9) for v in x) and all(within(v, -60 * 10 ** 9, 60 * 10 ** 9) for v in y)): return 25
    if not (all(within(c, 0, 255, True) for c in class_) and all(within(c, 0, 255) for c in wanted)): return 26
    if not (within(h, -100_000, 10 ** 6, True) and all(within(v, -100_000, 10 ** 6, True) for v in height)): return 27
    out = []; wanted = set(wanted)
    for a, b, c, v in zip(x, y, class_, height):
        D = ((a - px) * kx) ** 2 + ((b - py) * ky) ** 2
        # The least k with D <= ((inner + k step) 10^9)^2 comes from a root, rounded up.
        root = math.isqrt(D); root += root * root < D; k = max(0, -((inner * 10 ** 9 - root) // (step * 10 ** 9)))
        if k == 0 and inner == 0: k = 1
        if not 1 <= k <= R or c != M and c not in wanted or v != M and h != M and v >= h: out.append(0)
        else: out.append(None if M in (c, v, h) else k)
    return out
def model(l):
    got = groups(l) if l[:1] == [1] and len(l) >= 9 else rings(l) if l[:1] == [2] and len(l) >= 11 else 1
    return f'{got}\n' if isinstance(got, int) else '0\n' + ''.join('-\n' if v is None else f'{v}\n' for v in got)

def made(r):
    """Often a small question that is right, and sometimes one with a number that is not."""
    pick = lambda *l: r.choice(l)
    if r.random() < .5:
        n, G, I = pick(0, 1, 2, 3, 8, 20), r.randrange(1, 5), pick(0, 1, 2, 3); top = pick(3, 1000, T); classes = pick([0, 1, 2], [0, 5, 254, 255], [*range(256)])
        lists = [None if r.random() < .3 else [r.choice(classes) for _ in range(pick(1, 1, 2, 3, 40))] for _ in range(G)]; value = lambda: M if r.random() < .3 else r.randrange(-top, top + 1); lo, hi = sorted(r.randrange(-top, top + 1) for _ in range(2))
        if r.random() < .5: lo, hi = -T, T
        l = [1, n, G, I, lo, hi, pick(0, 0, 500_000, 10 ** 6, r.randrange(10 ** 6)), pick(1, 1, 864, 10 ** 9), pick(1, 2, 10 ** 7, 10 ** 12), *(-1 if g is None else len(g) for g in lists), *(c for g in lists for c in g or []),
             *(pick(1, 2, r.randrange(1, 10 ** 12 + 1)) for _ in range(n)), *(M if r.random() < .2 else r.choice(classes) for _ in range(n)), *(value() for _ in range(n * I))]
    else:
        n, R = pick(0, 1, 2, 5, 12), pick(1, 2, 3, 29, 255); kx, ky = r.randrange(1, 112_000_001), r.randrange(1, 112_000_001); inner, step = pick(0, 1, 50_000, 10 ** 7), pick(1, 2, 50_000, 10 ** 7); px, py = r.randrange(-10 ** 11, 10 ** 11), r.randrange(-5 * 10 ** 10, 5 * 10 ** 10)
        wanted = [r.randrange(4) for _ in range(pick(1, 2, 3))]; far = min(10 ** 10, max(2, (inner + R * step) * 10 ** 9 * 6 // (5 * min(kx, ky)))); near = [r.randrange(-far, far + 1) for _ in range(2 * n)]
        if n and r.random() < .5: near[0] = near[n] = 0
        if n and r.random() < .5: near[n - 1], near[2 * n - 1] = (inner + r.randrange(R + 1) * step) * 10 ** 9 // kx + r.randrange(2), 0
        clip = lambda v, e: max(-e, min(e, v)); mark = lambda v: M if r.random() < .15 else v
        l = [2, n, R, len(wanted), px, py, mark(pick(0, 1000, -7)), kx, ky, inner, step, *wanted, *(clip(px + v, 18 * 10 ** 10) for v in near[:n]), *(clip(py + v, 6 * 10 ** 10) for v in near[n:]), *(mark(r.randrange(4)) for _ in range(n)), *(mark(pick(-8, -7, -6, 0, 999, 1000)) for _ in range(n))]
    while r.random() < .25: l[r.randrange(len(l)) if r.random() < .5 else r.randrange(min(11, len(l)))] = pick(-1, 0, 1, 256, 257, 301, M, 10 ** 13 + 1, 10 ** 12 + 1, 10 ** 6 + 1, 2 ** 62, -2 ** 63, 2 ** 63 - 1)
    if r.random() < .03: l = l[:-1]
    return l
