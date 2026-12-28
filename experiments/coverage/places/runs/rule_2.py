"""rule_2.md in Python, by the author of the rule. M is missing. A figure is (value, reason)."""
from rule_1 import clean
M = -10**12


class Refused(Exception):
    pass


def R(a, b):
    return (2 * a + b) // (2 * b)


def cell(layer, key, field):
    if layer is None:
        return M, 1
    if key == M or key < 1:
        return M, 7
    v = [line[1][field] for line in layer if line[0] == key]
    if not v:
        return M, 2
    if any(x != v[0] for x in v):
        return M, 3
    return (M, 4) if v[0] == M else (v[0], 0)


def first_missing(cells):
    return next((r for _, r in cells if r), 0)


def gaps_of(cells, gaps):
    """known values, reason, k, n"""
    known = [v for v, r in cells if r == 0]
    k, n = len(known), len(cells)
    if n == 0:
        return known, 5, k, n
    if k == 0 or gaps == "strict" and k < n:
        return known, first_missing(cells), k, n
    return known, 0, k, n


def join(rows, layer, fields):
    num = [v if v >= 1 else M for v in rows]
    keys = set() if layer is None else {k for k, _ in layer}
    state = [1 if layer is None else 7 if v == M else 0 if v in keys else 2 for v in num]
    cells = [[cell(layer, v, f) for f in range(fields)] for v in num]
    vill = {v for v in num if v != M}
    a, b = state.count(0), len(vill & keys)
    def cover(x, n):
        return (M, 1) if layer is None else (M, 5) if n == 0 else (R(10**6 * x, n), 0)
    return state, cells, (len(num), num.count(M), a, cover(a, len(num))), (len(vill), b, cover(b, len(vill))), len(keys - vill)


def livestock(layer, v, quiet):
    c = [cell(layer, v, f) for f in range(10)]
    k = sum(r == 0 for _, r in c)
    if quiet:
        c = [(0, 0) if r == 4 else (x, r) for x, r in c]
    def add(i, j):
        r = first_missing(c[i:j])
        return (M, r) if r else (sum(x for x, _ in c[i:j]), 0)
    return [add(2 * i, 2 * i + 2) for i in range(5)] + [add(0, 4), add(4, 10), add(0, 10)], k


def check_numbers(col, lo, hi):
    if lo is not None and hi is not None and lo > hi:
        raise Refused("Argument")
    if col is None:
        return (M, 1)
    kind = ["m" if e == M_ENTRY else "n" if e == N else "b" if lo is not None and e < lo else "a" if hi is not None and e > hi else "k" for e in col]
    bad = [i for i, k in enumerate(kind, 1) if k in "nba"]
    return (int(not bad), 0), kind.count("m"), kind.count("n"), kind.count("b"), kind.count("a"), bad[0] if bad else 0


M_ENTRY, N = "M", "N"


def check_names(col, names):
    names = [clean(n) for n in names]
    if any(n in ("", "no data") for n in names) or len(set(names)) < len(names):
        raise Refused("Argument")
    if col is None:
        return (M, 1)
    t = [clean(e) for e in col]
    miss = [x in ("", "no data") for x in t]
    bad = [i for i, x in enumerate(t, 1) if not miss[i - 1] and x not in names]
    return (int(not bad), 0), [t.count(n) for n in names], sum(miss), len(bad), bad[0] if bad else 0


def summary(rows, layer, repeat, gaps, weigh):
    """rows: (village, group); fields a x p c"""
    keys = set() if layer is None else {k for k, _ in layer}
    out = []
    for g in sorted({g for _, g in rows}, key=lambda g: (g == M, g)):
        mine = [v if v >= 1 else M for v, h in rows if h == g]
        seen, places = set(), []
        for v in mine:
            if repeat == "once" and v != M and v in seen:
                continue
            seen.add(v)
            places.append(v)
        c = [[cell(layer, v, f) for v in places] for f in range(4)]
        known, r, k, n = gaps_of(c[0], gaps)
        total = (M, r) if r else (sum(known), 0)
        if weigh == "equal":
            known, r, kx, n = gaps_of(c[1], gaps)
            mean = (M, r) if r else (R(sum(known), kx), 0)
        else:
            pair = [((x, p), rx or rp) for (x, rx), (p, rp) in zip(c[1], c[2])]
            known, r, kx, n = gaps_of(pair, gaps)
            d = sum(p for _, p in known)
            mean = (M, r) if r else (M, 5) if d == 0 else (R(sum(x * p for x, p in known), d), 0)
        cl = [v if r == 0 else M for v, r in c[3]]
        out.append((g, len(mine), n, sum(v in keys for v in places), total, k, mean, kx, tuple(cl.count(i) for i in (1, 2, 3, M))))
    return out


def eligible(W, areas, terrain, source, least):
    own = [cell(areas, w, 0) for w in range(1, W + 1)]
    shape = [cell(areas, w, 1) for w in range(1, W + 1)]
    some = any(r == 0 for _, r in own)
    out = []
    for w in range(1, W + 1):
        o, s = own[w - 1], shape[w - 1]
        a = {"own": o, "shape": s, "each": o if o[1] == 0 else s, "column": o if some else s}[source]
        if a[1]:
            out.append((a, (M, a[1]), (M, a[1])))
        elif a[0] <= least:
            out.append((a, (0, 0), (0, 0)))
        else:
            t = cell(terrain, w, 0)
            out.append((a, (M, t[1]) if t[1] else (int(t[0] != 2), 0), (M, t[1]) if t[1] else (int(t[0] in (0, 3)), 0)))
    return out


def heights(pixels, gaps):
    if pixels is None:
        return (M, 1), (M, 1), (M, 1), 0, 0
    known, r, k, n = gaps_of([(h, 4 if h == M else 0) for h in pixels], gaps)
    if r:
        return (M, r), (M, r), (M, r), k, n
    return (10 * min(known), 0), (10 * max(known), 0), (R(10 * sum(known), k), 0), k, n
