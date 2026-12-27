"""The pixels of 500 m and the rain cells of an outline once more, in whole numbers without a bound, as
README.md states them. Written apart from the Vox code. Used by test.py and prepare.py."""
from fractions import Fraction as F
from math import floor
RADIUS_DEGREE = 111195051976652323058    # metres of a degree of a great circle on the sphere of MODIS, times 10^15
TURN, S = 17453292519943295769236, 10**24  # a degree in radians, times 10^24
def cosine(turn):
    """The cosine of turn / 10^24, by the first twelve terms of its series, each step rounded down."""
    z = turn * turn // S; t = S
    for k in range(11, 0, -1): t = S - z * t // (S * (2 * k - 1) * (2 * k))
    return t
def flat(lon, lat):
    """A corner in degrees, projected, in 10^-15 m."""
    return floor(F(lon) * RADIUS_DEGREE * cosine(floor(F(lat) * TURN)) / S), floor(F(lat) * RADIUS_DEGREE)
def cell(x, y):
    """Row and column of the rain cell of 0.05 degrees that holds a point, from 180 west and 50 north."""
    c = cosine(y * TURN // RADIUS_DEGREE) * RADIUS_DEGREE
    return (None, None) if c <= 0 else (20 * (50 * RADIUS_DEGREE - y) // RADIUS_DEGREE, 20 * (x * S + 180 * c) // c)
def inside(parts, x, y):
    """Even-odd within a part, any of the parts. A point level with an end counts as south of it only when the end
    is strictly north, and an edge counts only when it passes strictly east of the point."""
    def crossed(ring):
        odd = False
        for (ax, ay), (bx, by) in zip(ring, ring[1:] + ring[:1]):
            if (ay > y) != (by > y): odd ^= F((y - ay) * (bx - ax), by - ay) + ax > x
        return odd
    return any(sum(map(crossed, p)) % 2 for p in parts)
class Grid:
    """West and north side, half the pixel width and half its height (`tall`, or the width) of the image grid in 10^-15 m, and the part of it that the images have:
    first row and column, and the number of rows and columns."""
    def __init__(g, west, north, half, row, col, down, across, tall=None): g.__dict__.update({k: v for k, v in locals().items() if k != 'g'}, tall=tall or half)
    def centre(g, p):
        return g.west + (2 * (g.col + p % g.across) + 1) * g.half, g.north - (2 * (g.row + p // g.across) + 1) * g.tall
def pixels(g, outline):
    """The places in the image, row by row, whose centre is in the outline, given in degrees."""
    parts = [[[flat(*q) for q in r] for r in p] for p in outline]; out = []
    ys = [q[1] for p in parts for r in p for q in r]; xs = [q[0] for p in parts for r in p for q in r]
    for p in range(g.down * g.across):
        x, y = g.centre(p)
        if ys and min(ys) <= y <= max(ys) and min(xs) <= x <= max(xs) and inside(parts, x, y): out.append(p)
    return out
