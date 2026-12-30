"""Outlines made to break the walk that finds the parts: the program is asked, and every reason 3 is printed.

walk_attack.py FOLDER KIND SEED COUNT     COUNT outlines of one kind, each with one of the three `fill`
walk_attack.py FOLDER mesh NAME WHICH OF  each OF-th set of cells of a small mesh, from WHICH on
walk_attack.py FOLDER large SEED 1        a few outlines with thousands of rings

FOLDER has the program repaired_outlines. What is counted: the reasons, corners at which rings meet, holes, islands.
"""
import collections
import math
import os
import random
import subprocess
import sys
import tempfile
import time

FAR_X, FAR_Y = 180 * 10**15, 60 * 10**15
seen = collections.Counter()


def rect(w, s, e, n):
    return [(w, s), (e, s), (e, n), (w, n)]


def words(outline):
    out = [len(outline)]
    for part in outline:
        out.append(len(part))
        for ring in part:
            out.append(len(ring))
            for x, y in ring:
                out += [x, y]
    return out


# ================================================ kinds: each gives an outline. With one part and `odd` a point is in when an odd number of rings go round it

def fan(r):
    """Many triangles with one corner in common, some within others, on one another's sides, and a ring around them or not."""
    k = r.choice([3, 5, 9, 14])
    rim = [(x, y) for x in range(-k, k + 1) for y in range(-k, k + 1) if max(abs(x), abs(y)) == k]
    rim.sort(key=lambda p: math.atan2(p[1], p[0]))
    rings, i = [], r.randrange(3)
    while i + 1 < len(rim):
        j = min(len(rim) - 1, i + r.choice([1, 1, 1, 2, 3]))
        a, b = rim[i], rim[j]
        if r.random() < .8:
            m = r.choice([1, 1, 2, 3])
            rings.append([(0, 0), (a[0] * m, a[1] * m), (b[0] * m, b[1] * m)])
            if m > 1 and r.random() < .6:
                rings.append([(0, 0), a, b])
        i = j + r.choice([0, 1, 1, 1, 2])
    if r.random() < .6:
        w = r.choice([3 * k, 3 * k + 1])
        rings.append(rect(-w, -w, w, w))
    return [rings]


def tree(r):
    """Squares that touch corner to corner and grow like a tree, with squares within squares that touch them too."""
    n = r.choice([6, 9, 14])
    cells, todo = set(), [(r.randrange(n), r.randrange(n))]
    keep = r.choice([.35, .5, .65, .9])
    while todo and len(cells) < 60:
        x, y = todo.pop(r.randrange(len(todo)))
        if (x, y) in cells or not (0 <= x < n and 0 <= y < n):
            continue
        cells.add((x, y))
        todo += [(x + a, y + b) for a in (-1, 1) for b in (-1, 1) if r.random() < keep]
    rings = [rect(4 * x, 4 * y, 4 * x + 4, 4 * y + 4) for x, y in cells]
    for x, y in cells:
        if r.random() < .4:
            rings.append(r.choice([
                [(4 * x + 2, 4 * y), (4 * x + 4, 4 * y + 2), (4 * x + 2, 4 * y + 4), (4 * x, 4 * y + 2)],
                [(4 * x, 4 * y), (4 * x + 3, 4 * y + 1), (4 * x + 4, 4 * y + 4), (4 * x + 1, 4 * y + 3)],
                rect(4 * x, 4 * y, 4 * x + 2, 4 * y + 2), rect(4 * x + 1, 4 * y + 1, 4 * x + 3, 4 * y + 3)]))
    if r.random() < .75:
        m = r.choice([0, 0, 1])
        rings.append(rect(-m, -m, 4 * n + m, 4 * n + m))
    return [rings]


def nested(r):
    """Islands within islands: each ring lies in the one before and has some of its corners on the corners or the sides of that one."""
    size = 2 ** r.choice([4, 6, 8])
    rings = [rect(0, 0, size, size)]
    for _ in range(r.randint(2, 12)):
        last, new = rings[-1], []
        for a, b in zip(last, last[1:] + last[:1]):
            if r.random() < .3:
                new.append(a)
            if r.random() < .8:
                t = r.randint(1, 3)
                q = ((a[0] * t + b[0] * (4 - t)) / 4, (a[1] * t + b[1] * (4 - t)) / 4)
                q = (round(q[0]), round(q[1]))
                new.append(q)
        if len(new) < 3:
            break
        rings.append(new)
        if r.random() < .15:
            rings.append(new[:])
    return [rings]


def heap(r):
    """Boxes and triangles by chance on a small grid, taken away from one another: equal heights, level sides, places that touch."""
    n = r.choice([3, 4, 6, 8, 12])
    rings = []
    for _ in range(r.randint(3, r.choice([8, 20, 35]))):
        if r.random() < .6:
            x, y = r.randrange(n), r.randrange(n)
            rings.append(rect(x, y, r.randint(x + 1, n), r.randint(y + 1, n)))
        else:
            rings.append([(r.randint(0, n), r.randint(0, n)) for _ in range(r.randint(3, 5))])
    if r.random() < .3:
        cut = r.randint(1, len(rings))
        return [rings[:cut], rings[cut:]] if rings[cut:] else [rings]
    return [rings] if r.random() < .7 else [[ring] for ring in rings]


def slanted(r):
    """Rings by chance over the whole range: crossings with fractions of many digits."""
    def p():
        return (r.randint(-FAR_X, FAR_X), r.randint(-FAR_Y, FAR_Y)) if r.random() < .8 else (r.choice([-FAR_X, FAR_X, 0]), r.choice([-FAR_Y, FAR_Y, 0]))
    return [[[p() for _ in range(r.randint(3, 9))] for _ in range(r.randint(1, 3))] for _ in range(r.randint(1, 2))]


def thin(r):
    """Corners one unit from one another at the ends of the range, so slivers and lines that all but go through one point."""
    x, y = r.choice([-FAR_X, FAR_X - 9, 77 * 10**15 + 3]), r.choice([-FAR_Y, FAR_Y - 9, 13 * 10**15 + 1])
    rings = []
    for _ in range(r.randint(1, 5)):
        rings.append([(x + r.randint(0, 9), y + r.randint(0, 9)) if r.random() < .6 else (r.choice([-FAR_X, FAR_X]), r.choice([-FAR_Y, FAR_Y])) if r.random() < .5
                      else (r.randint(-FAR_X, FAR_X), y + r.randint(0, 3)) for _ in range(r.randint(3, 6))])
    return [rings] if r.random() < .6 else [[ring] for ring in rings]


def lines(r):
    """Long thin triangles through one point or all but through it, so that many edges come to one corner that is a crossing."""
    n = r.randint(2, 7)
    k = r.choice([6, 60, 60060])
    rings = []
    for _ in range(n):
        a, b = r.randint(-k, k), r.randint(-k, k)
        if a == b == 0:
            continue
        off = r.choice([0, 0, 0, 1])
        m = r.choice([1, 2])
        rings.append([(-a + off, -b), (a * m, b * m), (a * m + r.randint(-2, 2), b * m + r.randint(-2, 2)), (-a + r.randint(-2, 2), -b + r.randint(-2, 2))])
    return [rings] if r.random() < .6 else [[ring] for ring in rings]


def rows(r):
    """All corners on two to four heights: level edges next to each other, many corners on each height."""
    hs = sorted(r.sample(range(8), r.randint(2, 4)))
    n = r.choice([5, 9, 15])
    rings = []
    for _ in range(r.randint(2, 14)):
        a, b = r.sample(hs, 2)
        x, y = r.randint(0, n), r.randint(0, n)
        rings.append(r.choice([[(x, a), (x + r.randint(1, 3), a), (y + r.randint(1, 2), b), (y, b)], [(x, a), (x + r.randint(1, 4), a), (y, b)]]))
    return [rings]


def ring_of_holes(r):
    """Holes that close a circle by their corners, in circles within circles, each with an opening or not."""
    k = r.randint(1, 5)
    rings, c = [], 2 * k + 1
    for d in range(1, k + 1):
        if r.random() < .8:
            cells = [(x, y) for x in range(-d, d + 1) for y in range(-d, d + 1) if abs(x) + abs(y) == d]
            for _ in range(r.choice([0, 0, 1, 2])):
                cells.remove(r.choice(cells))
            rings += [rect(3 * (x + c), 3 * (y + c), 3 * (x + c) + 3, 3 * (y + c) + 3) for x, y in cells]
    r.random() < .5 and rings.append(rect(3 * c, 3 * c, 3 * c + 3, 3 * c + 3))
    lo, hi = r.choice([(3 * (c - k), 3 * (c + k + 1)), (0, 3 * (2 * c + 1))])
    rings.append(rect(lo, lo, hi, hi))
    return [rings]


KINDS = {f.__name__: f for f in (fan, tree, nested, heap, slanted, thin, lines, rows, ring_of_holes)}


def moved(r, outline):
    """Turned, turned over, made slanted and larger, the rings begun elsewhere and run the other way."""
    most = max((abs(v) for part in outline for ring in part for p in ring for v in p), default=1)
    if most > 10**9:
        return outline
    a, b, c, d = r.choice([(1, 0, 0, 1), (0, 1, 1, 0), (-1, 0, 0, 1), (0, -1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (2, 1, 1, 2), (3, 7, -2, 5), (1, 1, 1, 1 + 1), (1, 1000, 0, 1), (1, 0, 1000, 1)])
    k = r.choice([1, 1, 3, 10**9 + 7])
    k = max(1, min(k, FAR_Y // (4 * most * (max(abs(a) + abs(b), abs(c) + abs(d))))))
    p, q = r.choice([(0, 0), (FAR_X // 2, -FAR_Y // 2), (12345678901234567, 3)])
    out = []
    for part in outline:
        its = []
        for ring in part:
            ring = [((a * x + b * y) * k + p, (c * x + d * y) * k + q) for x, y in ring]
            i = r.randrange(len(ring))
            its.append((ring[i:] + ring[:i])[::r.choice([1, -1])])
        out.append(its)
    return out


# ================================================ all sets of cells of small meshes

def split_quads(quads, how):
    out = []
    for i, (a, b, c, d) in enumerate(quads):
        out += {'one': [[a, b, c, d]], 'same': [[a, b, c], [a, c, d]], 'turn': [[a, b, c], [a, c, d]] if i % 2 else [[a, b, d], [b, c, d]]}[how]
    return out


def spokes(n):
    """Triangles around one corner, each cut across the middle, so 2 n edges can meet there."""
    rim = [(6, 0), (6, 6), (0, 6), (-6, 6), (-6, 0), (-6, -6), (0, -6), (6, -6)]
    if n == 12:
        rim = [(6, 0), (6, 3), (3, 6), (0, 6), (-3, 6), (-6, 3), (-6, 0), (-6, -3), (-3, -6), (0, -6), (3, -6), (6, -3)]
    half = [(x // 3, y // 3) for x, y in rim]
    out = []
    for i in range(len(rim)):
        j = (i + 1) % len(rim)
        out += [[(0, 0), half[i], half[j]], [half[i], rim[i], rim[j], half[j]]]
    return out


def quads(w, h, x0=0, y0=0):
    return [rect(x, y, x + 1, y + 1) for y in range(y0, y0 + h) for x in range(x0, x0 + w)]


def frame(w, h):
    return [cell for cell in quads(w, h) if any(p[0] in (0, w) or p[1] in (0, h) for p in cell)]


MESHES = {
    'squares4x4': ([], quads(4, 4)), 'squares5x3': ([], quads(5, 3)), 'framed4x4': (frame(6, 6), quads(4, 4, 1, 1)), 'framed5x3': (frame(7, 5), quads(5, 3, 1, 1)),
    'halves3x3': ([], split_quads(quads(3, 3), 'same')), 'turned3x3': ([], split_quads(quads(3, 3), 'turn')), 'framed_turned3x3': (frame(5, 5), split_quads(quads(3, 3, 1, 1), 'turn')),
    'spokes8': ([], spokes(8)), 'framed_squares5x4': (frame(7, 6), quads(5, 4, 1, 1)), 'spokes12_in_square': ([[(-9, -9), (9, -9), (9, 9), (-9, 9)]], spokes(12)[::2] + spokes(12)[1:12:2]),
}


def of_mesh(name, which, of):
    always, cells = MESHES[name]
    for n in range(which, 2**len(cells), of):
        # one part with `odd`: cells have no point in common, so the points of the chosen ones, or with a square around them those that are left
        its = always + [c for i, c in enumerate(cells) if n >> i & 1]
        if its:
            yield [its]


# ================================================ thousands of rings

def large(seed):
    r = random.Random(f'large {seed}')
    n = 70
    board = [rect(x, y, x + 1, y + 1) for x in range(n) for y in range(n) if (x + y) % 2 == 0]
    yield 'a board of 2,450 squares that touch', [board]
    yield 'the same as holes', [[rect(-1, -1, n + 1, n + 1), *board]]
    yield 'a board with a third of the squares left out', [[rect(-1, -1, n + 1, n + 1), *(c for c in board if r.random() < .66)]]
    chain = [rect(i, i, i + 1, i + 1) for i in range(3000)]
    yield 'a chain of 3,000 holes from corner to corner', [[rect(0, 0, 3000, 3000), *chain[1:-1]]]
    yield 'a chain of 3,000 holes that touches the outer ring twice', [[rect(0, 0, 3000, 3000), *chain]]
    yield '400 rings, each within the one before, that touch at corners', [[rect(0, 0, 4000, 4000)] + [[(0, 0), (4000 - i, i), (4000 - 2 * i, 4000 - 2 * i), (i, 4000 - i)] for i in range(1, 400)]]
    rim = [(2000, y) for y in range(-2000, 2001, 4)]
    yield '1,000 edges at one corner', [[[(0, 0), a, b] for a, b in zip(rim[::2], rim[1::2])]]
    yield '1,000 edges at one corner, as holes', [[rect(-1, -2001, 2001, 2001)] + [[(0, 0), a, b] for a, b in zip(rim[::2], rim[1::2])]]


# ================================================ asking

def look_at(line, asked):
    v = line.split()
    if v[0] != '0':
        raise SystemExit(f'refused: {line} for {asked[0]}')
    i = 1
    for fill, outline in asked:
        reason, parts = v[i], int(v[i + 1])
        i += 2
        seen['reason ' + reason] += 1
        if reason == '3':
            print('REASON 3', fill, outline, flush=True)
        corners, holes = collections.Counter(), 0
        for _ in range(parts):
            its = collections.Counter()
            rings = int(v[i])
            i += 1
            for ring in range(rings):
                n = int(v[i])
                i += 1
                for _ in range(n):
                    its[tuple(v[i:i + 4])] += 1
                    i += 4
                holes += ring > 0
            seen['a corner with two rings of a part or more'] += any(n > 1 for n in its.values())
            seen['a corner with four rings of a part or more'] += any(n > 3 for n in its.values())
            corners.update(its)
        seen['parts'] += parts
        seen['holes'] += holes
        most = max(corners.values(), default=0)
        seen['with an edge'] += most > 0
        for n in (2, 3, 5, 10):
            seen[f'{2 * n} edges or more at a corner'] += most >= n
        seen['a corner that is no whole number'] += any(c[1] != '1' or c[3] != '1' for c in corners)
    if i != len(v):
        raise SystemExit('the reply has another length')


def ask(folder, asked, group=25):
    """asked: pairs of fill and outline. Those with one fill stand in one question."""
    by_fill = [[(f, o) for f, o in asked if f == fill] for fill in range(3)]
    questions = [l[i:i + group] for l in by_fill for i in range(0, len(l), group)]
    with tempfile.TemporaryDirectory() as t:
        with open(f'{t}/in', 'w') as f:
            for q in questions:
                f.write(' '.join(map(str, [6, q[0][0], len(q), *(w for _, o in q for w in words(o))])) + '\n')
        subprocess.run([f'{folder}/repaired_outlines', f'{t}/in', f'{t}/out'], check=True, stdout=subprocess.DEVNULL)
        with open(f'{t}/out') as f:
            lines = f.read().splitlines()
    assert len(lines) == len(questions)
    for q, line in zip(questions, lines):
        look_at(line, q)


def size(ring):
    return abs(sum(a[0] * b[1] - b[0] * a[1] for a, b in zip(ring, ring[1:] + ring[:1])))


def asked(r, kind):
    """With `round` and `side` the largest ring comes first and the others are its holes, or each ring is a part."""
    outline, fill = moved(r, KINDS[kind](r)), r.choice([0, 0, 0, 1, 2])
    if fill and len(outline) == 1 and outline[0]:
        rings = sorted(outline[0], key=size, reverse=True)
        outline = [rings] if r.random() < .6 else [[ring] for ring in rings]
    return fill, outline


def main(folder, kind, *rest):
    began = time.time()
    if kind == 'mesh':
        name, which, of = rest[0], int(rest[1]), int(rest[2])
        batch = []
        for o in of_mesh(name, which, of):
            batch.append((0, o))
            if len(batch) == 2000:
                ask(folder, batch)
                batch = []
        batch and ask(folder, batch)
    elif kind == 'large':
        for name, o in large(rest[0]):
            start = time.time()
            before = seen['reason 3']
            ask(folder, [(0, o)])
            print(f'{name}: {time.time() - start:.1f} s, reason 3: {seen["reason 3"] - before}', flush=True)
    else:
        r = random.Random(f'{kind} {rest[0]}')
        left = int(rest[1])
        while left:
            n = min(left, 1000)
            ask(folder, [asked(r, kind) for _ in range(n)])
            left -= n
    print(f'{kind} {" ".join(rest)}: {time.time() - began:.0f} s; ' + '; '.join(f'{k} {v}' for k, v in sorted(seen.items())), flush=True)
    return seen['reason 3'] > 0


if __name__ == '__main__':
    sys.exit(main(*sys.argv[1:]))
