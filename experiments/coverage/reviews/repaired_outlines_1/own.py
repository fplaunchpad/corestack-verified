"""The edges of a repaired outline, from the words of the rule: every side is cut at every point it shares with another one; a piece is a part of the border when the points just
beside it differ; pieces are joined where one ends and one begins in one line. Then check(...) holds the four conditions against any answer at sample points."""
import math, random, subprocess, sys
from fractions import Fraction as F
def sides(ring): return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]
def turns(ring, p):
    n = 0
    for a, b in sides(ring):
        if (a[1] > p[1]) != (b[1] > p[1]):
            x = a[0] + F(b[0] - a[0]) * (p[1] - a[1]) / (b[1] - a[1])
            if x > p[0]: n += 1 if b[1] > a[1] else -1
    return n
def direction(ring): return 1 if sum(a[0] * b[1] - b[0] * a[1] for a, b in sides(ring)) > 0 else -1
def inside(outline, fill, p):
    if fill == 0: return any(sum(turns(r, p) % 2 for r in part) % 2 for part in outline)   # crossings and turns have the same parity
    if fill == 1: return any(part and turns(part[0], p) != 0 and all(turns(r, p) == 0 for r in part[1:]) for part in outline)
    return sum((1 if k == 0 else -1) * direction(r) * turns(r, p) for part in outline for k, r in enumerate(part)) >= 1
def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
def shared(s, t):
    (a, b), (c, d) = s, t; r = (b[0] - a[0], b[1] - a[1]); q = (d[0] - c[0], d[1] - c[1]); den = r[0] * q[1] - r[1] * q[0]
    if den:
        u = F((c[0] - a[0]) * q[1] - (c[1] - a[1]) * q[0], den); v = F((c[0] - a[0]) * r[1] - (c[1] - a[1]) * r[0], den)
        return [(a[0] + u * r[0], a[1] + u * r[1])] if 0 <= u <= 1 and 0 <= v <= 1 else []
    if cross(a, b, c): return []
    return [p for p in (c, d) if min(a, b) <= p <= max(a, b)] + [p for p in (a, b) if min(c, d) <= p <= max(c, d)]
def beside(m, n, segs):
    """a point from m in the direction n, before any side"""
    best = F(1)
    for a, b in segs:
        d = (b[0] - a[0], b[1] - a[1]); den = n[0] * d[1] - n[1] * d[0]
        if den:
            t = F((a[0] - m[0]) * d[1] - (a[1] - m[1]) * d[0], den); u = F((a[0] - m[0]) * n[1] - (a[1] - m[1]) * n[0], den)
            if t > 0 and 0 <= u <= 1: best = min(best, t)
        elif cross(m, (m[0] + n[0], m[1] + n[1]), a) == 0:
            for p in (a, b):
                t = F(p[0] - m[0], n[0]) if n[0] else F(p[1] - m[1], n[1])
                if t > 0: best = min(best, t)
    t = best / 2; return (m[0] + t * n[0], m[1] + t * n[1])
def edges(outline, fill):
    segs = [s for part in outline for r in part for s in sides(r) if s[0] != s[1]]
    segs = sorted({(min(s), max(s)) for s in segs}); pieces = set()
    for s in segs:
        at = sorted({s[0], s[1], *(p for t in segs if t != s for p in shared(s, t))})
        pieces.update(zip(at, at[1:]))
    out = []; samples = []
    for a, b in pieces:
        m = (F(a[0] + b[0]) / 2, F(a[1] + b[1]) / 2); d = (b[0] - a[0], b[1] - a[1]); n = (-d[1], d[0])
        l = beside(m, n, segs); r = beside(m, (d[1], -d[0]), segs); il, ir = inside(outline, fill, l), inside(outline, fill, r); samples += [(l, il), (r, ir)]
        if il != ir: out.append((a, b) if il else (b, a))
    begins, ends = {}, {}
    for e in out: begins.setdefault(e[0], []).append(e); ends.setdefault(e[1], []).append(e)
    live = set(out)
    for p in list(begins):
        if len(begins[p]) == 1 and len(ends.get(p, ())) == 1:
            e, f = ends[p][0], begins[p][0]
            if e != f and cross(e[0], p, f[1]) == 0 and (p[0] - e[0][0]) * (f[1][0] - p[0]) + (p[1] - e[0][1]) * (f[1][1] - p[1]) > 0:
                g = (e[0], f[1]); live -= {e, f}; live.add(g); begins[e[0]] = [g if x == e else x for x in begins[e[0]]]; ends[f[1]] = [g if x == f else x for x in ends[f[1]]]
                del begins[p], ends[p]
    return sorted(live, key=lambda e: (e[0][1], e[0][0], e[1][1], e[1][0])), samples
def check(outline, fill, ans, samples):
    """the four conditions, the order, and more: every corner is a corner of the outline or shared by two sides"""
    cnt = {}
    for a, b in ans:
        assert a != b; cnt.setdefault(a, [0, 0])[0] += 1; cnt.setdefault(b, [0, 0])[1] += 1
    assert all(x == y for x, y in cnt.values()), 'balance'
    for i, s in enumerate(ans):
        for t in ans[:i]:
            for p in shared(s, t): assert p in s and p in t, 'meet'
        for t in ans:
            if s[1] == t[0] and cnt[s[1]] == [1, 1]: assert cross(s[0], s[1], t[1]) != 0, 'straight'
    for p, i in samples:
        n = sum((1 if b[1] > a[1] else -1) for a, b in ans if (a[1] > p[1]) != (b[1] > p[1]) and a[0] + F(b[0] - a[0]) * (p[1] - a[1]) / (b[1] - a[1]) > p[0])
        assert n == i, 'inside'
def words(fill, lands):
    w = [6, fill, len(lands)]
    for o in lands:
        if o is None: w.append('M'); continue
        w.append(len(o))
        for part in o:
            w.append(len(part))
            for r in part:
                w.append(len(r)); w += [c for p in r for c in p]
    return ' '.join(map(str, w))
def answer_of(lands, all_edges):
    w = [0]
    for o, e in zip(lands, all_edges):
        w += [1 if o is None else 0 if e else 2, len(e)]
        for s in e:
            for p in s:
                for c in p: c = F(c); w += [c.numerator, c.denominator]
    return ' '.join(map(str, w))
