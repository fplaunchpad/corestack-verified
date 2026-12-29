"""The rule of rule_1.md and rule_2.md, step by step, in exact arithmetic. A test of the words, no proof."""
from math import isqrt
M = None                              # missing
DAY = 86_400_000


def nearest(p, q): return (2 * p + q) // (2 * q)          # a half goes up


# 2. days and windows
def leap(y): return y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)
def first_of(y, m):
    """days from 1 January 1970 to the first day of month m, which counts on beyond 12 and below 1"""
    y, m = y + (m - 1) // 12, (m - 1) % 12 + 1
    d = sum(366 if leap(k) else 365 for k in range(1970, y)) if y >= 1970 else -sum(366 if leap(k) else 365 for k in range(y, 1970))
    return d + sum((31, 29 if leap(y) else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[:m - 1])
def steps(a, b, step, length, end):
    """windows [from, to) in days"""
    w = []; k = a
    while k <= b:
        if end == 'cut': w.append((k, min(k + length, b)))
        elif end == 'whole' or k + length <= b: w.append((k, k + length))
        k += step
    return w
def months(y, m, n): return [(first_of(y, m + k), first_of(y, m + k + 1)) for k in range(n)]
def year(y): return first_of(y, 7), first_of(y + 1, 7)
def inside(images, window, zone=0):
    a, b = (d * DAY - zone * 60_000 for d in window)
    return [v for t, v in images if a <= t < b]


# 3. figures of a window
def figure(values, what, limit2=M, p=50, a=1, b=1, no_image='none', no_value='none', none_kept='none'):
    """(answer or missing, reason, images, known, kept)"""
    known = [v for v in values if v is not M]; kept = sorted(v for v in known if limit2 is M or 2 * v > limit2); k = len(kept)
    reason = 1 if not values else 2 if not known else 3 if not kept else 0
    counts = len(values), len(known), k
    if reason: zero = (no_image, no_value, none_kept)[reason - 1] == 'zero'; return (0 if zero else M, reason) + counts
    if what == 'count': x, y = k, 1
    elif what == 'sum': x, y = sum(kept), 1
    elif what == 'mean': x, y = sum(kept), k
    elif what == 'largest': x, y = kept[-1], 1
    else:                                                  # percentile p
        q, r = divmod(k * p, 100)
        if r: x, y = kept[q], 1                            # place q + 1, counted from 1
        elif q == 0: x, y = kept[0], 1
        elif q == k: x, y = kept[-1], 1
        else: x, y = kept[q - 1] + kept[q], 2
    return (nearest(x * a, y * b), 0) + counts


# 4. most frequent class
def frequent(images, window, tie='low', zone=0):
    """(class or missing, reason, votes, known, leaders)"""
    a, b = (d * DAY - zone * 60_000 for d in window); here = [(t, v) for t, v in images if a <= t < b]; known = [(t, v) for t, v in here if v is not M]
    if not known: return M, 1 if not here else 2, 0, 0, 0
    votes = {}
    for _, v in known: votes[v] = votes.get(v, 0) + 1
    most = max(votes.values()); lead = [c for c in votes if votes[c] == most]
    if len(lead) == 1 or tie == 'low': c = min(lead)
    elif tie == 'none': return M, 3, most, len(known), len(lead)
    else: last = max(t for t, v in known if v in lead); c = min(v for t, v in known if t == last and v in lead)
    return c, 0, most, len(known), len(lead)


# 5. a month from images of several days
def spans(images, window, by, what, least=1, a=1, b=1):
    """images: (first day, value, span). (answer or missing, reason, images with a value, their days that count)"""
    seen = [i for i in images if (window[0] <= i[0] < window[1] if by == 'start' else min(i[0] + i[2], window[1]) > max(i[0], window[0]))]
    days = lambda i: i[2] if by == 'start' else min(i[0] + i[2], window[1]) - max(i[0], window[0])
    here = [(v, s, days((d, v, s))) for d, v, s in seen if v is not M]; covered = sum(d for _, _, d in here); n = len(here)
    if not here or by == 'days' and covered < least: return M, 1 if not seen else 2 if not here else 3, n, covered
    if what == 'total': x, y = sum(v * d * (840 // s) for v, s, d in here), 840
    elif by == 'start': x, y = sum(v for v, _, _ in here), 8 * n
    else: x, y = sum(v * d * (840 // s) for v, s, d in here), 840 * covered
    return nearest(x * a, y * b), 0, n, covered


# rule_2.md, 2. gaps of a series
def quality(series, marks, least): return [v if v is not M and q >= least else M for v, q in zip(series, marks)]
def by_mean(days, values, before, after, a=1, b=1):
    """(answer or missing, how, used)"""
    out = []
    for i, t in enumerate(days):
        if values[i] is not M: out.append((nearest(values[i] * a, b), 0, 0)); continue
        near = [v for u, v in zip(days, values) if v is not M and t - before <= u < t + after]
        out.append((nearest(sum(near) * a, len(near) * b), 1, len(near)) if near else (M, 4, 0))
    return out
def by_line(days, values, reach, single='copy', a=1, b=1):
    """(answer or missing, how, days)"""
    out = []
    for i, t in enumerate(days):
        if values[i] is not M: out.append((nearest(values[i] * a, b), 0, 0)); continue
        early = [(u, v) for u, v in zip(days, values) if v is not M and t - reach <= u < t]; late = [(u, v) for u, v in zip(days, values) if v is not M and t < u <= t + reach]
        if early and late: (t1, v1), (t2, v2) = early[-1], late[0]; out.append((nearest((v1 * (t2 - t) + v2 * (t - t1)) * a, (t2 - t1) * b), 1, t2 - t1))
        elif (early or late) and single == 'copy': u, v = early[-1] if early else late[0]; out.append((nearest(v * a, b), 2 if early else 3, abs(t - u)))
        else: out.append((M, 5 if early or late else 4, 0))
    return out


# rule_1.md, 6. the value of one image
def difference(p, q, both='none'):
    if p is M or q is M or p < 0 or q < 0: return M
    return (0 if both == 'zero' else M) if p + q == 0 else nearest((p - q) * 1_000_000, p + q)
def speed(u, v):
    if u is M or v is M: return M
    s = u * u + v * v; r = isqrt(s); return r if r * r == s else r + 1
def valid(v, lo, hi): return v if v is not M and lo <= v <= hi else M
