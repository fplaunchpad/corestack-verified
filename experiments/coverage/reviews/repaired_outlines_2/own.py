#!/usr/bin/env python3
"""own.py IN OUT   the repaired outlines, by cutting all sides at all common points, looking at the two sides of the middle of each piece, and joining straight pieces.
Written from the words of the rule alone. One question in a line."""
import sys
from collections import defaultdict
from fractions import Fraction as F
LX, LY = 180 * 10**15, 60 * 10**15

def cross(ax, ay, bx, by): return ax * by - ay * bx

def cuts(sides):
    """for each side the points at which it is cut"""
    at = [{p, q} for p, q in sides]
    for i, (p, q) in enumerate(sides):
        for j in range(i):
            r, s = sides[j]
            if max(p[0], q[0]) < min(r[0], s[0]) or max(r[0], s[0]) < min(p[0], q[0]) or max(p[1], q[1]) < min(r[1], s[1]) or max(r[1], s[1]) < min(p[1], q[1]): continue
            dx, dy, ex, ey = q[0] - p[0], q[1] - p[1], s[0] - r[0], s[1] - r[1]
            d = cross(dx, dy, ex, ey); wx, wy = r[0] - p[0], r[1] - p[1]
            if d:
                t = F(cross(wx, wy, ex, ey), d); u = F(cross(wx, wy, dx, dy), d)
                if 0 <= t <= 1 and 0 <= u <= 1:
                    z = (p[0] + t * dx, p[1] + t * dy); at[i].add(z); at[j].add(z)
            elif cross(dx, dy, wx, wy) == 0:
                for k, (a, b), new in ((i, (p, q), (r, s)), (j, (r, s), (p, q))):
                    for z in new:
                        if min(a[0], b[0]) <= z[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= z[1] <= max(a[1], b[1]): at[k].add(z)
    return at

def turns(ring, x, y, south, closed):
    """turns just north (or, with south, just south) of the latitude y; closed: a side through x counts, so the point is a little west of x"""
    n = 0
    for p, q in zip(ring, ring[1:] + ring[:1]):
        a, b = (p[1] < y, q[1] < y) if south else (p[1] > y, q[1] > y)
        if a == b: continue
        c = p[0] + F((y - p[1]) * (q[0] - p[0])) / (q[1] - p[1])
        if c > x or closed and c == x: n += 1 if q[1] > p[1] else -1
    return n

def direction(r): return 1 if sum(p[0] * q[1] - q[0] * p[1] for p, q in zip(r, r[1:] + r[:1])) > 0 else -1

def inside(o, dirs, fill, *at):
    if fill == 0: return any(sum(turns(r, *at) for r in part) % 2 for part in o)
    if fill == 1: return any(part and turns(part[0], *at) != 0 and all(turns(h, *at) == 0 for h in part[1:]) for part in o)
    return sum((1 if k == 0 else -1) * d * turns(r, *at) for part, ds in zip(o, dirs) for k, (r, d) in enumerate(zip(part, ds))) >= 1

def edges(o, fill):
    sides = list({(p, q) for part in o for r in part for p, q in zip(r, r[1:] + r[:1]) if p != q})
    dirs = [[direction(r) for r in part] for part in o]
    small = set()
    for s, at in zip(sides, cuts(sides)):
        z = sorted(at); small |= set(zip(z, z[1:]))
    out = set()
    for p, q in small:                      # p before q: to the east, or straight north
        x, y = F(p[0] + q[0]) / 2, F(p[1] + q[1]) / 2
        if p[1] == q[1]:
            left, right = inside(o, dirs, fill, x, y, False, False), inside(o, dirs, fill, x, y, True, False)
        else:
            west, east = inside(o, dirs, fill, x, y, False, True), inside(o, dirs, fill, x, y, False, False)
            left, right = (west, east) if q[1] > p[1] else (east, west)
        if left != right: out.add((p, q) if left else (q, p))
    begin, end = defaultdict(list), defaultdict(list)
    for e in out: begin[e[0]].append(e); end[e[1]].append(e)
    for z in list(begin):
        if len(begin[z]) == 1 and len(end[z]) == 1:
            a, b = end[z][0], begin[z][0]
            if cross(z[0] - a[0][0], z[1] - a[0][1], b[1][0] - z[0], b[1][1] - z[1]) == 0:
                e = (a[0], b[1]); out -= {a, b}; out.add(e)
                begin[e[0]].remove(a); begin[e[0]].append(e); end[e[1]].remove(b); end[e[1]].append(e); begin[z] = []; end[z] = []
    return sorted(out, key=lambda e: (e[0][1], e[0][0], e[1][1], e[1][0]))

def read(line):
    w = line.split(); i = 1
    def num():
        nonlocal i
        t = w[i]; i += 1
        if not t.removeprefix('-').isdigit() or not t.isascii(): raise ValueError
        return int(t)
    def many(f):
        n = num()
        if n < 0: raise ValueError
        return [f() for _ in range(n)]
    def outline():
        nonlocal i
        if w[i] == 'M': i += 1; return None
        return many(lambda: many(lambda: many(lambda: (num(), num()))))
    if w[0] != '6': raise ValueError
    fill = num(); os = many(outline)
    if i != len(w): raise ValueError
    return fill, os

def answer(line):
    try: fill, os = read(line)
    except (ValueError, IndexError): return '2'
    if not 0 <= fill <= 2: return '11'
    known = [o for o in os if o is not None]
    if len(os) > 10**6 or sum(1 + sum(1 + len(r) for r in p) for o in known for p in o) > 10**8: return '12'
    if any(not (-LX <= x <= LX and -LY <= y <= LY) for o in known for p in o for r in p for x, y in r): return '13'
    out = [0]
    for o in os:
        es = [] if o is None else edges(o, fill)
        out += [1 if o is None else 0 if es else 2, len(es)]
        for e in es:
            for p in e:
                for v in p: v = F(v); out += [v.numerator, v.denominator]
    return ' '.join(map(str, out))

if __name__ == '__main__':
    with open(sys.argv[1]) as f, open(sys.argv[2], 'w') as g:
        for l in f: g.write(answer(l) + '\n')
