"""Both rules a third time, in Python and from the words, to compare the program with: it is no part of the proof. Fractions are exact.
A line is a list of numbers and None for M. [answer] gives the values of the line that is given out for it."""
from fractions import Fraction as F
from calendar import isleap
import datetime, math
DAY = 86_400_000; LAST = 84_005; EPOCH = datetime.date(1970, 1, 1).toordinal()
class Refused(Exception): pass
def refuse(code, wrong):
    if wrong: raise Refused(code)
def nearest(v): return math.floor(v + F(1, 2))
def first(y, m): y, m = y + (m - 1) // 12, (m - 1) % 12 + 1; return datetime.date(y, m, 1).toordinal() - EPOCH
def is_day(d): return 0 <= d <= LAST
def in_window(w, zone, t): return w[0] * DAY - zone * 60_000 <= t < w[1] * DAY - zone * 60_000
def bad_window(p, q): return not (is_day(p) and is_day(q) and p <= q)
def scale(a, b): refuse(17, not (1 <= a <= 100_000 and 1 <= b <= 100_000))
def need(ok):
    if not ok: raise Refused(2)
def numbers(*l): need(all(v is not None for v in l))
def groups(l, n, k):
    need(n >= 0 and len(l) == n * k); return [l[i:i + k] for i in range(0, len(l), k)]

def windows(way, p, q, r, s, how, zone):
    numbers(way, p, q, r, s, how, zone); need(way in (0, 1, 2, 3) and how in (0, 1, 2)); unused = {0: (r, s, how), 1: (s, how), 2: (q, r, s, how), 3: ()}[way]; need(not any(unused))
    if way == 0: refuse(11, bad_window(p, q)); refuse(12, not -720 <= zone <= 840); return [(p, q)]
    if way == 1:
        refuse(11, not (1970 <= p <= 2199 and 1 <= q <= 12)); refuse(11, r > 0 and (p * 12 + q + r > 2200 * 12)); refuse(12, not -720 <= zone <= 840); refuse(13, not 1 <= r <= 1000)
        return [(first(p, q + k), first(p, q + k + 1)) for k in range(r)]
    if way == 2: refuse(11, not 1970 <= p <= 2198); refuse(12, not -720 <= zone <= 840); return [(first(p, 7), first(p + 1, 7))]
    refuse(11, bad_window(p, q) or not (1 <= r <= 366 and 1 <= s <= 366)); every = [(x, x + s) for x in range(p, q + 1, r)]; made = [(x, min(y, q)) for x, y in every] if how == 0 else every if how == 1 else [(x, y) for x, y in every if y <= q]
    refuse(11, any(y > LAST for _, y in made)); refuse(12, not -720 <= zone <= 840); refuse(13, not 1 <= len(every) <= 1000); return made
def ask_windows(*l): need(len(l) == 7); w = windows(*l); return [len(w), *(v for x in w for v in x)]
def ask_images(p, q, zone, n, *l):
    numbers(p, q, zone, n); im = groups(l, n, 2); numbers(*(t for t, _ in im)); refuse(11, bad_window(p, q)); refuse(12, not -720 <= zone <= 840); refuse(13, n > 100_000); refuse(14, any(not 0 <= t <= 10 ** 13 for t, _ in im))
    got = [x for x in im if in_window((p, q), zone, x[0])]; return [len(got), *(v for x in got for v in x)]

def percentile(s, p):
    k = len(s); q = k * p // 100
    if k * p % 100: return F(s[q])
    return F(s[0]) if p == 0 else F(s[-1]) if p == 100 else F(s[q - 1] + s[q], 2)
def ask_figure(what, p, how, limit, why, no_image, no_value, none_kept, a, b, n, *v):
    numbers(what, p, how, why, no_image, no_value, none_kept, a, b, n); need(0 <= what <= 4 and 0 <= how <= 2 and {no_image, no_value, none_kept} <= {0, 1} and n == len(v))
    need((limit == 0 and why == 0) if how == 0 else (limit is not None and why == 0) if how == 1 else (0 <= why <= 3 if limit is not None else 1 <= why <= 3))
    known = [x for x in v if x is not None]
    refuse(13, n > 10_000); refuse(15, any(abs(x) > 10 ** 9 for x in known) or (limit is not None and abs(limit) > 2 * 10 ** 9)); refuse(16, what == 4 and not 0 <= p <= 100); scale(a, b)
    if limit is None: return [None, why, None, None, None]
    kept = known if how == 0 else [x for x in known if 2 * x > limit]; r = 1 if not v else 2 if not known else 3 if not kept else 0; tail = [n, len(known), len(kept)]
    if r: return [0 if (no_image, no_value, none_kept)[r - 1] else None, r, *tail]
    f = [lambda: F(sum(kept)), lambda: F(len(kept)), lambda: F(sum(kept), len(kept)), lambda: F(max(kept)), lambda: percentile(sorted(kept), p)][what](); return [nearest(f * a / b), 0, *tail]

def ask_class(p, q, zone, tie, n, *l):
    numbers(p, q, zone, tie, n); need(tie in (0, 1, 2)); im = groups(l, n, 2); numbers(*(t for t, _ in im)); refuse(11, bad_window(p, q)); refuse(12, not -720 <= zone <= 840); refuse(13, n > 100_000); refuse(14, any(not 0 <= t <= 10 ** 13 for t, _ in im))
    refuse(18, any(c is not None and not 0 <= c <= 255 for _, c in im)); got = [x for x in im if in_window((p, q), zone, x[0])]; votes = {}
    for _, c in got:
        if c is not None: votes[c] = votes.get(c, 0) + 1
    if not votes: return [None, 2 if got else 1, 0, 0, 0]
    top = max(votes.values()); lead = [c for c in votes if votes[c] == top]; c = lead[0] if len(lead) == 1 else min(lead) if tie == 0 else None if tie == 2 else min((-t, c) for t, c in got if c in lead)[1]
    return [c, 0 if c is not None else 3, top, sum(votes.values()), len(lead)]

def ask_month(way, p, q, by, what, least, a, b, n, *l):
    numbers(way, p, q, by, what, least, a, b, n); need({way, by, what} <= {0, 1}); im = groups(l, n, 3); numbers(*(x for d, _, s in im for x in (d, s)))
    w = windows(way, p, q, 1 if way else 0, 0, 0, 0)[0]; refuse(13, n > 1000); refuse(19, any(not (is_day(d) and 1 <= s <= 8) for d, _, s in im) or any(x[0] + x[2] > y[0] for x, y in zip(im, im[1:])))
    refuse(15, any(v is not None and abs(v) > 10 ** 6 for _, v, _ in im)); refuse(20, not 1 <= least <= 366); scale(a, b)
    days = lambda d, s: len([x for x in range(d, d + s) if w[0] <= x < w[1]]) if by else s if w[0] <= d < w[1] else 0
    got = [(v, days(d, s), s) for d, v, s in im if days(d, s)]; there = [x for x in got if x[0] is not None]; N, C = len(there), sum(c for _, c, _ in there)
    r = 1 if not got else 2 if not there else 3 if by and C < least else 0
    if r: return [None, r, N, C]
    f = sum(F(v * c, s) for v, c, s in there) if by else F(sum(v for v, _, _ in there)); return [nearest((f / (1 if what == 0 else C if by else 8 * N)) * a / b), 0, N, C]

def far(v, most): return v is not None and abs(v) > most
def ask_difference(*l):
    need(len(l) == 3 and l[0] in (0, 1)); both, p, q = l; refuse(15, far(p, 10 ** 9) or far(q, 10 ** 9))
    return [None if p is None or q is None or p < 0 or q < 0 else nearest(F(10 ** 6 * (p - q), p + q)) if p + q else 0 if both else None]
def ask_speed(*l):
    need(len(l) == 2); u, v = l; refuse(15, far(u, 5 * 10 ** 8) or far(v, 5 * 10 ** 8))
    if u is None or v is None: return [None]
    s = u * u + v * v; r = math.isqrt(s); return [r if r * r == s else r + 1]
def ask_valid(*l): need(len(l) == 3); lo, hi, v = l; numbers(lo, hi); refuse(15, any(far(x, 10 ** 9) for x in l) or lo > hi); return [v if v is not None and lo <= v <= hi else None]

def ask_gaps(method, x, y, marked, least, a, b, n, *l):
    numbers(method, x, y, marked, least, a, b, n); need(method in (0, 1) and marked in (0, 1) and (method == 0 or y in (0, 1))); im = groups(l, n, 3); numbers(*(z for d, _, m in im for z in (d, m))); need(marked or not (least or any(m for _, _, m in im)))
    refuse(13, not 1 <= n <= 1000); refuse(21, any(not is_day(d) for d, _, _ in im) or any(s[0] >= t[0] for s, t in zip(im, im[1:]))); refuse(15, any(far(v, 10 ** 9) for _, v, _ in im))
    refuse(22, not all(0 <= m <= 10 for m in (least, *(m for _, _, m in im)))); refuse(23, not 0 <= x <= 400 or (method == 0 and not 0 <= y <= 400)); scale(a, b); out = []
    known = {d: v for d, v, m in im if v is not None and not (marked and m < least)}
    for t, _, _ in im:
        if t in known: r = F(known[t]), 0, 0
        elif method == 0: used = [v for u, v in known.items() if t - x <= u < t + y]; r = (F(sum(used), len(used)), 1, len(used)) if used else (None, 4, 0)
        else:
            one = max((u for u in known if t - x <= u < t), default=None); two = min((u for u in known if t < u <= t + x), default=None)
            if one is None and two is None: r = None, 4, 0
            elif one is not None and two is not None: r = known[one] + F((known[two] - known[one]) * (t - one), two - one), 1, two - one
            elif y: r = None, 5, 0
            else: r = (F(known[one]), 2, t - one) if two is None else (F(known[two]), 3, two - t)
        out += [None if r[0] is None else nearest(r[0] * a / b), r[1], r[2]]
    return out
# Section 6b: from the stored numbers of the images to a figure for each window. The answers of the questions above are used, so a mistake there is here too.
def one_value(step, c, d, x, y):
    if step in (0, 3): need(y is None)
    if step == 0: return x
    return ask_difference(c, x, y)[0] if step == 1 else ask_speed(x, y)[0] if step == 2 else ask_valid(c, d, x)[0]
def ask_figures(way, p, q, r, s, end, zone, step, c, d, what, pc, how, limit, from2, to2, what2, pc2, how2, limit2, no_image, no_value, none_kept, a, b, n, *l):
    numbers(way, p, q, r, s, end, zone, step, c, d, what, pc, how, limit, from2, to2, what2, pc2, how2, limit2, no_image, no_value, none_kept, a, b, n)
    need(0 <= step <= 3 and 0 <= what <= 4 and 0 <= how <= 2 and {no_image, no_value, none_kept} <= {0, 1}); need(step == 3 or d == 0); need(step in (1, 3) or c == 0); need(step != 1 or c in (0, 1))
    need(how == 1 or limit == 0); need(2 <= what2 <= 4 and how2 in (0, 1) and (how2 == 1 or limit2 == 0) if how == 2 else not any((from2, to2, what2, pc2, how2, limit2))); im = groups(l, n, 3); numbers(*(t for t, _, _ in im))
    if step in (0, 3): need(all(y is None for _, _, y in im))
    try: w = windows(way, p, q, r, s, end, zone)
    except Refused as x: refuse(11, x.args[0] in (12, 13) and how == 2 and bad_window(from2, to2)); raise
    refuse(11, how == 2 and bad_window(from2, to2))
    refuse(13, n > 100_000); other = [(from2, to2)] if how == 2 else []; inside = lambda x: [i for i in im if in_window(x, zone, i[0])]; refuse(13, any(len(inside(x)) > 10_000 for x in [*w, *other])); refuse(14, any(not 0 <= t <= 10 ** 13 for t, _, _ in im))
    most = 5 * 10 ** 8 if step == 2 else 10 ** 9; refuse(15, any(far(v, most) for _, x, y in im for v in (x, y)) or (step == 3 and (far(c, 10 ** 9) or far(d, 10 ** 9) or c > d)) or far(limit, 2 * 10 ** 9) or far(limit2, 2 * 10 ** 9))
    refuse(16, (what == 4 and not 0 <= pc <= 100) or (what2 == 4 and not 0 <= pc2 <= 100)); scale(a, b); lim = how, limit, 0; out = [len(w), *(v for x in w for v in x)]
    def figure(x, what, pc, *rest): v = [one_value(step, c, d, u, z) for _, u, z in inside(x)]; return ask_figure(what, pc, *rest, len(v), *v)
    if how == 2: up = figure(other[0], what2, pc2, how2, limit2, 0, 0, 0, 0, 2, 1); lim = 2, *up[:2]; out += up
    for x in w: out += figure(x, what, pc, *lim, no_image, no_value, none_kept, a, b)
    return out
def true_month(w, by, what, l):
    """The exact figure of a pixel, which section 5 gives rounded."""
    got = [(v, len([x for x in range(d, d + s) if w[0] <= x < w[1]]) if by else s if w[0] <= d < w[1] else 0, s) for d, v, s in groups(l, len(l) // 3, 3) if v is not None]; f = sum(F(v * c, s) for v, c, s in got)
    return f if what == 0 else f / sum(c for _, c, _ in got) if by else f / (8 * len([1 for _, c, _ in got if c]))
def ask_months(way, p, q, r, s, end, step, lo, hi, by, what, least, a, b, a2, b2, m, n, *l):
    numbers(way, p, q, r, s, end, step, lo, hi, by, what, least, a, b, a2, b2, m, n); need({step, by, what} <= {0, 1} and (step or not (lo or hi)) and m >= 0 and n >= 0 and len(l) == 2 * n + m * (n + 1)); when, blocks = groups(l[:2 * n], n, 2), groups(l[2 * n:], m, n + 1); weights = [x[0] for x in blocks]; numbers(*l[:2 * n], *weights); im = [(*d, *(x[1 + i] for x in blocks)) for i, d in enumerate(when)]
    w = windows(way, p, q, r, s, end, 0); refuse(13, n > 1000 or not 1 <= m <= 1000); refuse(19, any(not (is_day(x[0]) and 1 <= x[1] <= 8) for x in im) or any(x[0] + x[1] > y[0] for x, y in zip(im, im[1:])))
    refuse(15, any(far(v, 10 ** 6) for x in im for v in x[2:]) or far(lo, 10 ** 9) or far(hi, 10 ** 9) or lo > hi); refuse(20, not 1 <= least <= 366); scale(a, b); scale(a2, b2); refuse(31, any(not 1 <= g <= 10 ** 12 for g in weights)); out = [len(w), *(v for x in w for v in x)]
    for x in w:
        pixels = [[v for i in im for v in (i[0], ask_valid(lo, hi, i[2 + j])[0] if step else i[2 + j], i[1])] for j in range(m)]; each = [ask_month(0, *x, by, what, least, a, b, n, *l) for l in pixels]
        there = [(g, true_month(x, by, what, l)) for g, e, l in zip(weights, each, pixels) if e[1] == 0]; K = sum(g for g, _ in there)
        out += [nearest(sum(g * v for g, v in there) * a2 / (K * b2)) if there else None, 0 if there else 1, len(there), K, *(v for e in each for v in e)]
    return out
ASK = {1: ask_windows, 2: ask_images, 3: ask_figure, 4: ask_class, 5: ask_month, 6: ask_difference, 7: ask_speed, 8: ask_valid, 9: ask_gaps, 10: ask_figures, 11: ask_months}
def values(l):
    try:
        need(l and l[0] in ASK)
        try: return [0, *ASK[l[0]](*l[1:])]
        except TypeError: raise Refused(2)
    except Refused as r: return [r.args[0]]
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def answer(l): return text(values(l))
