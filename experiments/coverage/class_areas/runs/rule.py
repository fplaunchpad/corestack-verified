"""The rule of ../rule.md in Python: areas of selected pixels in each watershed, and their shares.

`figures` follows the words pixel by pixel, in whole numbers. `fast` gives the same with numpy.
The author of the second program should not open this file.
"""
import numpy as np

M = -1_000_000            # missing, in maps and in results
FULL = 10**6              # a share of 1


class Refused(Exception): pass


def r(a, b): return (2 * a + b) // (2 * b)


def need(ok, why):
    if not ok: raise Refused(why)


def check(w, width, rows, ids, maps, table):
    need(1 <= w <= 10**6, 'w'); need(1 <= width <= 10**6 and 1 <= len(rows) <= 10**6, 'size')
    n = width * len(rows)
    need(n <= 10**9 and len(ids) == n, 'ids'); need(1 <= len(maps) <= 20 and all(len(m) == n for m in maps), 'maps')
    need(all(1 <= a <= 10**11 for a in rows), 'area'); need(width * sum(rows) <= 10**16, 'whole')
    need(all(0 <= i <= w for i in ids), 'id')
    need(all(v == M or -32768 <= v <= 32767 for m in maps for v in m), 'class')
    fill, figs = table
    need(len(fill) == len(maps) and all(f == M or -32768 <= f <= 32767 for f in fill), 'fill')
    need(1 <= len(figs) <= 200, 'figures')
    for terms, below in figs:
        need(1 <= len(terms) <= 20, 'terms')
        need(all(1 <= k <= 10 for k, _ in terms), 'weight')
        for how, tests in [s for _, s in terms] + ([below] if below else []):
            need(how in ('all', 'any') and len(tests) <= 20, 'selection')
            for j, ranges in tests:
                need(0 <= j < len(maps) and 1 <= len(ranges) <= 64, 'test')
                need(all(-32768 <= a <= b <= 32767 for a, b in ranges), 'range')


def test(v, ranges):                      # 1 yes, 0 no, M open
    if v == M: return M
    return int(any(a <= v <= b for a, b in ranges))


def holds(sel, at):
    how, tests = sel
    t = [test(at[j], s) for j, s in tests]
    decides = 0 if how == 'all' else 1
    if decides in t: return decides
    return M if M in t else 1 - decides


def both(x, y): return 0 if 0 in (x, y) else M if M in (x, y) else 1


def figures(w, rows, width, ids, maps, table):
    """For each watershed: area, and for each figure (area, open, below, share)."""
    check(w, width, rows, ids, maps, table)
    fill, figs = table
    whole, seen = [0] * (w + 1), [0] * (w + 1)
    got = [[[0, 0, 0, 0] for _ in figs] for _ in range(w + 1)]
    for p, i in enumerate(ids):
        if i == 0: continue
        a = rows[p // width]; whole[i] += a; seen[i] += 1
        at = [f if m[p] == M else m[p] for m, f in zip(maps, fill)]
        for g, (terms, below) in zip(got[i], figs):
            hs = [holds(s, at) for _, s in terms]
            g[0] += a * sum(k for (k, _), h in zip(terms, hs) if h == 1)
            b = holds(below, at) if below else 0
            if M in hs or b == M: g[1] += a
            if below and b == 1:
                g[2] += a; g[3] += a * sum(k for (k, _), h in zip(terms, hs) if h == 1)
    out = []
    for i in range(1, w + 1):
        if not seen[i]: out.append((M, [(M, M, M, M)] * len(figs))); continue
        out.append((whole[i], [(g[0], g[1], g[2] if b else M, r(FULL * g[3], g[2]) if b and g[2] else M)
                               for g, (_, b) in zip(got[i], figs)]))
    return out


def fast(w, area, ids, maps, table):
    """The same for numpy arrays of any one shape; `area` has whole cm2 for each pixel."""
    fill, figs = table
    maps = [np.where(m == M, f, m) for m, f in zip(np.asarray(maps, np.int64), fill)]
    total = lambda x: exact(ids, area * x, w)
    def hold(sel):
        how, tests = sel
        yes, no = np.full(ids.shape, how == 'all'), np.full(ids.shape, how != 'all')
        for j, s in tests:
            known = maps[j] != M
            y = np.zeros(ids.shape, bool)
            for a, b in s: y |= (maps[j] >= a) & (maps[j] <= b)
            y &= known; n = known & ~y
            if how == 'all': yes &= y; no |= n
            else: yes |= y; no &= n
        return yes, ~yes & ~no
    whole, seen = total(1), np.bincount(ids.ravel(), minlength=w + 1)
    out = []
    for terms, below in figs:
        num, opened = 0, np.zeros(ids.shape, bool)
        for k, s in terms:
            y, o = hold(s); num = num + k * y.astype(np.int64); opened |= o
        if below:
            by, bo = hold(below); opened |= bo
            d, q = total(by.astype(np.int64)), total(num * by)
        col = []
        n, o = total(num), total(opened.astype(np.int64))
        for i in range(1, w + 1):
            if not seen[i]: col.append((M,) * 4)
            elif below: col.append((n[i], o[i], d[i], r(FULL * q[i], d[i]) if d[i] else M))
            else: col.append((n[i], o[i], M, M))
        out.append(col)
    return [(whole[i] if seen[i] else M, [c[i - 1] for c in out]) for i in range(1, w + 1)]


def exact(ids, x, w):
    """Whole-number sums by id: np.bincount adds floats, exact below 2^53, so the halves are added apart."""
    x = np.broadcast_to(x, ids.shape).ravel(); f = ids.ravel()
    lo = np.bincount(f, x & 0xFFFFF, minlength=w + 1); hi = np.bincount(f, x >> 20, minlength=w + 1)
    return [int(h) * 2**20 + int(l) for h, l in zip(hi, lo)]
