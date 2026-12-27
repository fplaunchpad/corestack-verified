"""The rule of rule.md in plain Python with exact fractions. Written from rule.md, not from the Vox code.

A direction of a grid is (edge, step, size), with the latitude's sign changed. It lists all edges and looks up
where a centre goes, so it is slow for long grids and shares no formula with the proved program."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction

def lines(a): return [Fraction(a[0]) + j * Fraction(a[1]) for j in range(a[2] + 1)]
def middles(a): return [Fraction(a[0]) + (2 * i + 1) * Fraction(a[1]) / 2 for i in range(a[2])]

def holder(edge, line, p):
    """The pixel between these lines that holds p, or -1."""
    j = (bisect_right if edge == 'first' else bisect_left)(line, p) - 1
    return j if 0 <= j < len(line) - 1 else -1

def sources(edge, s, t):
    """The source pixel of each target pixel."""
    line = lines(s); return [holder(edge, line, p) for p in middles(t)]

def members(edge, s, t):
    """For each target pixel the source pixels whose centres it holds."""
    line = lines(t); out = [[] for _ in range(t[2])]
    for k, p in enumerate(middles(s)):
        j = holder(edge, line, p)
        if j >= 0: out[j].append(k)
    return out

def fits(z, g): return g[0][1] > 0 and g[1][1] > 0 and len(z) == g[0][2] and all(len(r) == g[1][2] for r in z)
def shown(out, v): return 254 if out == 254 else v if 1 <= v <= 13 else 255

def move(edge, z, s, outline, t):
    """z is a list of rows. A grid is a pair of directions, rows and columns. None when it is refused."""
    if not (fits(z, s) and fits(outline, t)): return None
    row, col = (sources(edge, a, b) for a, b in zip(s, t))
    return [[shown(outline[r][i], z[y][x] if y >= 0 and x >= 0 else 255) for i, x in enumerate(col)] for r, y in enumerate(row)]

def most(edge, order, z, s, outline, t):
    if not (fits(z, s) and fits(outline, t)): return None
    row, col = (members(edge, a, b) for a, b in zip(s, t)); out = []
    for r, ys in enumerate(row):
        out.append([])
        for i, xs in enumerate(col):
            seen = Counter({255: 14}.get(z[y][x], z[y][x]) for y in ys for x in xs)
            top = max((seen[g] for g in order), default=0)
            out[-1].append(shown(outline[r][i], next(g for g in order if seen[g] == top) if top else 255))
    return out
