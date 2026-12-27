"""The cropland pixels once more, from rule.md, with exact fractions. Written apart from the Vox code. Used by test.py."""
from fractions import Fraction as F
from math import floor
# 10^-15 m in a degree; a degree in radians, and 1, times 10^24
GREAT, TURN, ONE = 111195051976652323058, 17453292519943295769236, 10**24
def cosine(lat):
    """The cosine of a latitude in degrees times 10^24: twelve terms of the series, from the last to the
    first, each step rounded down."""
    a = floor(lat * TURN); z = a * a // ONE; sum_ = ONE
    for k in range(11, 0, -1): sum_ = ONE - z * sum_ // (ONE * (2 * k - 1) * (2 * k))
    return sum_
def project(lon, lat): return floor(lon * GREAT * cosine(lat) / ONE), floor(lat * GREAT)
def number(v): return F(v[0]) * F(2)**v[1] if isinstance(v, tuple) else F(v)
def centre(frame, r, c):
    left, top, wide, high = map(number, frame); return left + wide * c + wide / 2, top - high * r - high / 2
def pixel(grid, x, y):
    """Row and column of the image pixel that holds a point: its west and its north side belong to it."""
    west, north, half_width, half_height = grid; return (north - y) // (2 * half_height), (x - west) // (2 * half_width)
def places(frame, shape, grid, images):
    """For each map pixel the row and column within the images, or None outside them."""
    row, col, down, across = images; out = {}
    for r in range(shape[0]):
        for c in range(shape[1]):
            p, q = pixel(grid, *project(*centre(frame, r, c))); inside = row <= p < row + down and col <= q < col + across
            out[r, c] = (p - row, q - col) if inside else None
    return out
NAMES = {8: 'rains', 10: 'rains', 11: 'rains', 13: 6}                        # plantation is with the trees
def usual(maps, held):
    """The mean share of each land over the years with data, the number of these years, and of the map pixels with data in them.
    `held`: the map pixels of one image pixel."""
    years = []; known = 0
    for m in maps:
        lands = [NAMES.get(v, v) for v in (int(m[p]) for p in held) if 1 <= v <= 13]
        known += len(lands)
        if lands: years.append({land: F(lands.count(land), len(lands)) for land in set(lands)})
    return {land: sum(y.get(land, F(0)) for y in years) / len(years) for y in years for land in y}, len(years), known
def cropland(maps, frame, grid, images):
    """1 or 0, the years with data, the map pixels with data, and whether another land is level, for each image pixel, row by row."""
    where = places(frame, maps[0].shape, grid, images); held = {}
    for p, k in where.items(): held.setdefault(k, []).append(p)
    out = []
    for a in range(images[2]):
        for b in range(images[3]):
            u, n, known = usual(maps, held.get((a, b), [])); rains = u.pop('rains', F(0)); most = max(u.values(), default=F(0))
            out.append((int(rains > 0 and rains >= most), n, known, rains > 0 and rains == most))
    return out, where
def refused(years, maps, frames, images):
    """The conditions that are not met."""
    out = set(); shape = lambda m: (m[0], m[1], len(m[2])) if isinstance(m, tuple) else (*m.shape, m.size)
    if list(years) != list(range(2017, 2025)): out.add('years')
    if not maps: return out | ({'place'} if not placed(images) else set())
    pair = lambda v: v if isinstance(v, tuple) else __import__('data').binary(v)
    f = [pair(v) for v in frames[0]]; h, w, _ = shape(maps[0])
    if not all(-99 <= e <= 100 for _, e in f) or f[2][0] <= 0 or f[3][0] <= 0: out.add('numbers')
    if any([pair(v) for v in g] != f or shape(m)[:2] != (h, w) for m, g in zip(maps, frames)): out.add('frames')
    if any(a * b != n or not 1 <= a <= 10**6 or not 1 <= b <= 10**6 for a, b, n in map(shape, maps)): out.add('bytes')
    left, top, wide, high = map(number, f)
    if top > 90 or top - h * high < -90 or any(cosine(centre(f, r, 0)[1]) <= 0 for r in range(h)): out.add('poles')
    if left < -180 or left + w * wide > 180: out.add('longitudes')
    if not placed(images): out.add('place')
    return out
def placed(images):
    row, col, down, across = images; return max(abs(row), abs(col)) <= 10**6 and 1 <= down <= 10**4 and 1 <= across <= 10**4
