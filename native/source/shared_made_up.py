"""Made-up outlines, grids and rasters for the joined programs, and a second way to find the pixels of an outline. With fractions, so
that nothing is rounded. Written from the words of the README and of native/outline/outline_spec.ml; no part of the programs is used."""
import random
from fractions import Fraction as F
import math

def word(v):
    """A number as the case format has it: m/e for m * 2^e, or as a float."""
    if isinstance(v, str): return v
    v = F(v); assert F(float(v)) == v, v
    return float(v).hex()

def inside(region, x, y):
    """Even-odd in each part, and any part will do. A ray to the east; a corner on its line counts as south of it."""
    def odd(part):
        n = 0
        for ring in part:
            for (ax, ay), (bx, by) in zip(ring, ring[1:] + ring[:1]):
                if (ay > y) != (by > y) and ax + (y - ay) * (bx - ax) / (by - ay) > x: n += 1
        return n % 2 == 1
    return any(odd(p) for p in region)

class Grid:
    def __init__(s, x, y, dx, dy, across, down): s.x, s.y, s.dx, s.dy, s.across, s.down = x, y, dx, dy, across, down
    def centre(s, r, c): return s.x + (F(2 * c + 1, 2)) * s.dx, s.y - F(2 * r + 1, 2) * s.dy
    def holder(s, x, y): return math.floor((s.y - y) / s.dy), math.floor((x - s.x) / s.dx)      # the northern and western edge are its own
    def rows(s, region):
        """The rows whose centre is from the lowest corner on to below the highest one: those need an area."""
        ys = [p[1] for part in region for ring in part for p in ring]
        if not ys: return range(0)
        first = math.floor((s.y - max(ys)) / s.dy - F(1, 2)) + 1; last = math.floor((s.y - min(ys)) / s.dy - F(1, 2))
        return range(first, last + 1)
    def pixels(s, region):
        ps = [p for part in region for ring in part for p in ring]
        if not ps: return []
        lo = min(p[0] for p in ps), max(p[1] for p in ps); hi = max(p[0] for p in ps), min(p[1] for p in ps)
        (r0, c0), (r1, c1) = s.holder(*lo), s.holder(*hi)
        return [(r, c) for r in range(r0 - 1, r1 + 2) for c in range(c0 - 1, c1 + 2) if inside(region, *s.centre(r, c))]
    def words(s, twice=False):
        """With `twice`, each number m * 2^e is written as 2m * 2^(e - 1), which is the same number."""
        def even(v): n, d = F(v).numerator, F(v).denominator; return f'{2 * n}/{-d.bit_length()}'
        return ' '.join(map(even if twice else word, (s.x, s.y, s.dx, s.dy)))

def outline(rng, g):
    """One to three parts with up to two holes each. Corners are on quarters of a pixel, so many are on lines of centres, and some
    outlines go beyond the raster or are wholly outside it."""
    def ring(r, c, size):
        n = rng.choice([3, 4, 5]); return [(g.x + (c + F(rng.randint(-4 * size, 4 * size), 4)) * g.dx, g.y - (r + F(rng.randint(-4 * size, 4 * size), 4)) * g.dy) for _ in range(n)]
    def box(r, c, h, w): return [(g.x + b * g.dx, g.y - a * g.dy) for a, b in ((r, c), (r, c + w), (r + h, c + w), (r + h, c))]
    parts = []
    for _ in range(rng.randint(1, 3)):
        r, c = (rng.randint(-3, n + 2) if n < 24 else rng.randint(9, 15) for n in (g.down, g.across))
        if rng.random() < .5: part = [ring(r, c, rng.randint(1, 5))] + [ring(r, c, 1) for _ in range(rng.randint(0, 2))]
        else:
            h, w = rng.randint(1, 7), rng.randint(1, 7); part = [box(r, c, h, w)] + ([box(r + F(1, 2), c + F(1, 4), F(h, 2), F(w, 2))] if rng.random() < .6 else [])
        parts.append(part)
    return parts

def grid(rng, across=None, down=None):
    dx, dy = rng.choice([F(1), F(3, 4), F(1, 1024)]), rng.choice([F(1), F(5, 8), F(3, 1024)])
    return Grid(F(rng.randint(-99, 99), 8), F(rng.randint(-99, 99), 8), dx, dy, across or rng.choice([rng.randint(1, 9), 24]), down or rng.choice([rng.randint(1, 9), 24]))

class File:
    def __init__(s, year, g, values): s.year, s.g, s.values, s.extra, s.twice = year, g, list(values), 0, False
    def at(s, r, c): return s.values[r * s.g.across + c] if 0 <= r < s.g.down and 0 <= c < s.g.across else 255
    def words(s, g=None):
        v = s.values + [1] * s.extra if s.extra >= 0 else s.values[:s.extra]
        return f'{s.year} {(g or s.g).words(s.twice)} {s.g.across} {s.g.down} {len(v)} ' + ' '.join(map(str, v))

def region_words(region):
    out = [len(region)]
    for part in region:
        out.append(len(part))
        for ring in part: out.append(len(ring)); out += [word(v) for p in ring for v in p]
    return ' '.join(map(str, out))

class Ground:
    """An area for each of the rows, and some more on each side."""
    def __init__(s, rng, rows):
        spare = rng.randint(0, 2); s.first = (rows[0] if len(rows) else 0) - spare
        s.cells = [rng.choice([1, 7, 10**6, 999_983, 2 * 10**9]) if rng.random() < .3 else rng.randint(1, 10**6) for _ in range(len(rows) + 2 * spare)]
    def __getitem__(s, r): return s.cells[r - s.first]
    def words(s): return ' '.join(map(str, (s.first, len(s.cells), *s.cells)))
