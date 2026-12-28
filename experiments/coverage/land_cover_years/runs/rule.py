"""The rule of rule.md for one pixel, written from the words. Plain integers, one history at a time."""
WATER, CROP = (2, 3, 4), (8, 9, 10, 11)
CLASSES = (0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13)
KINDS = (0, 1, 2, 6, 7, 8, 12, 13)
# For each kind A: the kinds B that may become A.
MAY = {1: (7, 8, 12, 13), 2: (6,), 6: (1, 2, 7, 8, 12, 13), 7: (1, 6, 8, 12, 13),
       8: (1, 6, 7, 12, 13), 12: (6, 7, 8, 13), 13: (1, 6, 7, 8, 12)}


def kind(c): return 2 if c in WATER else 8 if c in CROP else c
def may(a, b, table=MAY): return b in table.get(a, ())


# ---- Part C: v4 -------------------------------------------------------------
def singles(k, table=MAY):
    """Places (from 0) of the single years."""
    return [t for t in range(1, len(k) - 1)
            if k[t - 1] == k[t + 1] != k[t] and may(k[t - 1], k[t], table)]


def runs_of(s):
    out = []
    for t in s:
        if out and out[-1][-1] == t - 1: out[-1].append(t)
        else: out.append([t])
    return out


def two_way(k, t, later=0):
    """The years t-1 to t+2 are A B A B. The rarer of A and B becomes the other, in all years."""
    a, b = k[t - 1], k[t]
    na, nb = k.count(a), k.count(b)
    win = a if na > nb or (na == nb and not later) else b
    return [win if x in (a, b) else x for x in k]


def pair(k, same=0, table=MAY):
    """First place of the pair of odd years, or None."""
    n = len(k)
    for t in range(1, n - 2):
        a, x, y = k[t - 1], k[t], k[t + 1]
        if (k[t + 2] == a and x != a and y != a and (same or x != y) and may(a, x, table) and may(a, y, table)
                and (t >= 2 and k[t - 2] == a or t + 3 < n and k[t + 3] == a)):
            return t


def six_kinds(k, later=0, same=0, table=MAY):
    k = list(k); s = singles(k, table); r = runs_of(s)
    if not s:
        t = pair(k, same, table)
        if t is not None: k[t] = k[t + 1] = k[t - 1]
        return k
    size = max(map(len, r))
    if size >= 3:
        t = r[0][0]
        for u in range(t - 1, r[0][-1] + 2): k[u] = k[t - 1] if u == t - 1 else k[u - 1]
        return k
    if size == 1 or len(r) == 2:
        for q in r:
            if len(q) == 1: k[q[0]] = k[q[0] - 1]
        r = runs_of(singles(k, table)) if size == 2 else []
    if len(r) == 1 and len(r[0]) == 2: k = two_way(k, r[0][0], later)
    return k


def restore(own, crop, new, before):
    """Class of a year from its raw class, its crop class, its new kind and the class of the year before."""
    if new == 8: return own if own in CROP else crop if crop in CROP else 8
    if new == 2: return own if own in WATER else before if before in WATER else 2
    return new


def six(y, crop, later=0, same=0, again=0, table=MAY):
    k = [kind(c) for c in y]; new = six_kinds(k, later, same, table)
    if again:
        while (m := six_kinds(new, later, same, table)) != new: new = m
    return [restore(y[t], crop[t], new[t], y[t - 1] if t else 0) for t in range(6)]


def finish(before, own, crop, after, table=MAY):
    """One year from the finished year before it and the raw year after it."""
    a, b = kind(before), kind(own)
    return restore(own, crop, a if a == kind(after) != b and may(a, b, table) else b, before)


def history(y, crop, **opt):
    """Classes and status: 1 final, 0 provisional."""
    n = len(y); out = six(y[:6], crop[:6], **opt)
    for t in range(5, n - 1):
        out[t:] = [finish(out[t - 1], y[t], crop[t], y[t + 1], opt.get('table', MAY)), y[t + 1]]
    return out, [1] * (n - 1) + [0]


# ---- Part A: merge ----------------------------------------------------------
M = -1  # no data in the image


def merge(built, water, bare, plant, crop, usual):
    if built == M: return 0
    c = next((x for x in (built, water, bare, plant) if x > 0), 0)
    if c == 5 and crop != M: c = crop
    if c == 8 and usual == 5: c = 12
    return c if c in CLASSES and c != 13 else 0


# ---- Part B: v3 -------------------------------------------------------------
def fill(y):
    y = list(y); n = len(y)
    for t in range(1, n - 1):
        if y[t] == 0 and y[t - 1] and y[t + 1]: y[t] = y[t + 1] if t == 1 else y[t - 1]
    if y[0] == 0: y[0] = y[1]
    if y[-1] == 0: y[-1] = y[-2]
    return y


RULES = {(12, 6): 12, (12, 8): 12, (2, 6): 7, (2, 8): 7, (6, 12): 6, (6, 8): 6, (6, 1): 6, (7, 6): 7, (7, 8): 7,
         (8, 6): 'crop', (8, 12): 'crop', (8, 7): 'crop', (1, 8): 'three', (1, 6): 'built'}


def odd(y, t, wet=0, town=0):
    """The rule for the window around place t, or None."""
    a = kind(y[t - 1]); r = RULES.get((a, kind(y[t]))) if a == kind(y[t + 1]) else None
    if a == 2 and r: r = (7, None, 'before')[wet]
    return 1 if r == 'three' and town else r


def window(y, crop, t, skip, wet=0, town=0):
    n = len(y); r = odd(y, t, wet, town)
    if r == 'built':
        if t not in (1, n - 2) and y[t - 2] == y[t + 2] == 1: y[t] = 1
    elif r is None or skip and t == 2: pass
    elif r in ('crop', 'three'):
        for u in (t,) if r == 'crop' else (t - 1, t, t + 1): y[u] = crop[u] or y[u]  # 0: no crop class
    else: y[t] = y[t - 1] if r == 'before' else r


def v3(y, crop, third=0, wet=0, town=0, passes=(1, 2, 3), back=False):
    y = fill(y); n = len(y); count = sum(odd(y, t, wet, town) is not None for t in range(1, n - 1))
    for p in passes:
        if not (count == 1 if p == 1 else 2 <= count <= n - 4): continue
        w = list(range(1, n - 2 if p == 2 else n - 1))
        for t in (w[::-1] if back else w): window(y, crop, t, p == 2 or not third, wet, town)
    if y[0] == 1:
        if y[1] == y[2] == 6: y[0] = 6
        elif kind(y[1]) == kind(y[2]) == 8: y[0] = crop[0] or y[0]
    return y


def early(three, crop):
    """A year before 2017 in the old v3: the most frequent of three finished classes, the smallest at a tie."""
    c = min(three, key=lambda x: (-three.count(x), x))
    return crop if c == 5 else c
