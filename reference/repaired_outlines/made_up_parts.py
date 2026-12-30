"""Made-up outlines whose parts are hard to find, on small grids, so that corners meet often.

made_up_parts.py [SEED [COUNT]] asks parts.py for the parts of COUNT outlines, and check_parts.py whether they meet conditions 5 to 9 and
the order, and whether their points are those of S. It prints how often each case comes, and ends with an error when an answer fails or a
case comes in fewer than one of 500 outlines.
outlines(seed, count) gives (kind, fill, outline), and cases(edges, parts) what is hard in an answer.
"""
import random
import sys
from collections import Counter
from fractions import Fraction
from math import gcd

FILLS = 'odd', 'round', 'side'


def rect(w, s, e, n):
    return [(w, s), (e, s), (e, n), (w, n)]


def tile(r, x, y):
    """A square of side 1 or one of the four triangles in it."""
    square = rect(x, y, x + 1, y + 1)
    if r.random() < .6:
        return square
    del square[r.randrange(4)]
    return square


def tiles(r):
    """Tiles by chance, each a part: many meet in corners."""
    n, much = r.randint(2, 5), r.choice([.3, .5, .7])
    return [[tile(r, x, y)] for x in range(n) for y in range(n) if r.random() < much]


def holes(r):
    """Tiles by chance as holes of a square. No two have a side in common, and corners meet."""
    n = r.randint(2, 6)
    much = r.choice([.3, .6, 1])
    places = [(x, y) for x in range(n) for y in range(n)]
    r.shuffle(places)
    taken, its = set(), []
    for x, y in places:
        shape = tile(r, x, y)
        sides = {frozenset(pair) for pair in zip(shape, shape[1:] + shape[:1])}
        border = {side for side in sides if any(all(p[i] == at for p in side) for i in (0, 1) for at in (0, n))}
        if r.random() < much and not sides & taken and not border:
            taken |= sides
            its.append(shape)
    return [[rect(0, 0, n, n), *its]]


def chain(r):
    """Holes from corner to corner in a line, in a bend or in a circle, with a hole left out at times, and a land in the middle."""
    n = r.randint(4, 7)
    way = r.random()
    if way < .5:
        k = r.randint(1, (n - 1) // 2)
        cx, cy = r.randint(k, n - 1 - k), r.randint(k, n - 1 - k)
        cells = [(x, y) for x in range(n) for y in range(n) if abs(x - cx) + abs(y - cy) == k]
    else:
        x, y = r.randint(0, n - 1), 0
        cells = []
        while 0 <= x < n and y < n:
            cells.append((x, y))
            x, y = x + r.choice([-1, 1]), y + 1
    if r.random() < .3:
        cells.remove(r.choice(cells))
    margin = r.choice([0, 0, 1])
    return [[rect(-margin, -margin, n + margin, n + margin)] + [rect(x, y, x + 1, y + 1) for x, y in cells]]


def on_sides(r, ring):
    """A shape with a corner on some sides of another."""
    corners = []
    for (ax, ay), (bx, by) in zip(ring, ring[1:] + ring[:1]):
        steps = gcd(bx - ax, by - ay)
        if steps and r.random() < .85:
            k = r.randint(0, steps - 1)
            corners.append((ax + (bx - ax) // steps * k, ay + (by - ay) // steps * k))
    return corners


def islands(r):
    """A hole that touches the ring around it, an island that touches the hole it lies in, and so on inwards."""
    n = r.choice([4, 6, 8])
    rings = [rect(0, 0, n, n)]
    while len(rings) < r.choice([2, 3, 4, 5, 6]) and len(rings[-1]) > 2:
        if r.random() < .25:
            xs, ys = zip(*rings[-1])
            if len(rings[-1]) == 4 and max(xs) - min(xs) > 2 and max(ys) - min(ys) > 2 and all(p[0] in (min(xs), max(xs)) and p[1] in (min(ys), max(ys)) for p in rings[-1]):
                rings.append(rect(min(xs) + 1, min(ys) + 1, max(xs) - 1, max(ys) - 1))
                continue
        rings.append(on_sides(r, rings[-1]))
    rings = [ring for ring in rings if len(ring) > 2]
    return [rings[i:i + 2] for i in range(0, len(rings), 2)]


def ray_order(p):
    x, y = p
    return (0 if (y, x) > (0, 0) else 1), Fraction(-x, y) if y else Fraction(-10**6)


def fan(r):
    """Triangles that all have one corner in common, as parts or as holes, which can touch the ring around them."""
    size = r.randint(1, 3)
    around = sorted({(x, y) for x in range(-size, size + 1) for y in range(-size, size + 1) if max(abs(x), abs(y)) == size}, key=ray_order)
    if r.random() < .5:
        around = [(x * k, y * k) for x, y in around if gcd(x, y) == 1 for k in [r.choice([1, 1, 2])]]
    if r.random() < .5:
        around = [p for p in around if r.random() < .8]
    start = r.randint(0, 1)
    its = []
    for (ax, ay), (bx, by) in list(zip(around, around[1:] + around[:1]))[start::2]:
        if ax * by - ay * bx > 0 and r.random() < .9:
            its.append([(0, 0), (ax, ay), (bx, by)])
    if r.random() < .5:
        return [[ring] for ring in its]
    wide = 2 * size + r.choice([0, 0, 1])
    # a side of a hole on the outer ring would open it, and a corner on it touches it
    return [[rect(-wide, -wide, wide, wide), *its]]


def star(r):
    """One ring that goes from side to side of a ring of places, or again and again through one corner."""
    if r.random() < .5:
        places = r.choice([[(2, 0), (4, 0), (6, 2), (6, 4), (4, 6), (2, 6), (0, 4), (0, 2)], [(3, 0), (6, 2), (5, 6), (1, 6), (0, 2)], [(2, 0), (5, 1), (6, 4), (4, 6), (1, 6), (0, 4), (0, 1)]])
        step = r.randint(2, len(places) - 2)
        i, ring = 0, []
        while not ring or i:
            ring.append(places[i])
            i = (i + step) % len(places)
        return [[ring]]
    ring = []
    for _ in range(r.randint(2, 5)):
        ring += [(2, 2), *[(r.randint(0, 4), r.randint(0, 4)) for _ in range(2)]]
    return [[ring]]


def comb(r):
    """Teeth from the top and from the bottom, some as long as the whole, so that they cut it."""
    teeth, high = r.randint(2, 5), r.randint(2, 4)
    its = []
    for i in range(teeth):
        tip = r.choice([0, 0, 0, 1])
        x = 2 * i + 1
        top = r.random() < .6
        low, up = (tip, high) if top else (high - tip, 0)
        base = high - 1 if top and tip < high - 1 and r.random() < .5 else up
        its.append([(x, low), (x + 1, base), (x - 1 + r.choice([0, 0, 1]), base)])
    outer = rect(0, 0, 2 * teeth, high)
    if r.random() < .4:
        return [[ring] for ring in its]
    return [[outer, *its]]


def by_chance(r):
    """Rings of corners by chance, which cross at fractions."""
    size = r.choice([2, 3, 4])

    def ring():
        return [(r.randint(0, size), r.randint(0, size)) for _ in range(r.randint(3, 7))]
    outer = [rect(0, 0, size, size)] if r.random() < .3 else []
    return [(outer if part == 0 else []) + [ring() for _ in range(r.randint(1, 2))] for part in range(r.randint(1, 2))]


def crossing(r):
    """Bars across each other: each cuts the others at fractions. The land between them is in many pieces."""
    size = r.randint(3, 5)
    its = []
    for _ in range(r.randint(2, 4)):
        a, b = r.randint(0, size - 1), r.randint(0, size - 1)
        bar = [(0, a), (size, b), (size, b + 1), (0, a + 1)]
        its.append(bar if r.random() < .5 else [(y, x) for x, y in bar])
    return [[rect(0, 0, size, size), *its]] if r.random() < .6 else [[bar] for bar in its]


KINDS = tiles, holes, chain, islands, fan, star, comb, by_chance, crossing


def moved(r, outline):
    """Turned, turned over, made slanted, made larger, and written from other corners and in other directions."""
    a, b, c, d = r.choice([(1, 0, 0, 1), (0, 1, 1, 0), (-1, 0, 0, 1), (0, -1, 1, 0), (1, 0, 0, -1), (1, 1, 0, 1), (1, 0, 1, 1), (2, 1, 1, 2), (1, 2, -1, 1)])
    k, p, q = r.choice([(1, 0, 0), (1, 0, 0), (1, 5, -3), (7 * 10**12 + 1, 78 * 10**15, 12 * 10**15 + 7)])
    result = []
    for part in outline:
        its = []
        for ring in part:
            ring = [[(a * x + b * y) * k + p, (c * x + d * y) * k + q] for x, y in ring]
            if ring:
                i = r.randrange(len(ring))
                ring = ring[i:] + ring[:i]
            its.append(ring[::r.choice([1, -1])])
        its[1:] = r.sample(its[1:], len(its) - 1)
        result.append(its)
    return r.sample(result, len(result))


def outlines(seed, count):
    r = random.Random(f'parts {seed}')
    for n in range(count):
        kind = KINDS[n % len(KINDS)]
        yield kind.__name__, r.choice(FILLS), moved(r, kind(r))


def cases(edges, parts):
    found = set()
    if not parts:
        return {'no edge'}
    degree = Counter(a for a, _ in edges)
    most = max(degree.values())
    found |= {f'{2 * n} edges or more at a corner' for n in (2, 3, 4, 6) if most >= n}
    if any(Fraction(v).denominator > 1 for corner in degree for v in corner):
        found.add('a corner at a fraction')
    rings = [set(ring) for part in parts for ring in part]
    outer = [set(part[0]) for part in parts]
    found.add('one part' if len(parts) == 1 else 'five parts or more' if len(parts) > 4 else 'two to four parts')
    if any(a & b for i, a in enumerate(outer) for b in outer[:i]):
        found.add('two parts meet at a corner')
    if any(len(a & b) > 1 for i, a in enumerate(outer) for b in outer[:i]):
        found.add('two parts meet at two corners or more')
    for i, part in enumerate(parts):
        its = [set(ring) for ring in part[1:]]
        if its:
            found.add('a hole')
        if len(its) > 2:
            found.add('three holes or more in a part')
        if any(a & outer[i] for a in its):
            found.add('a hole touches the outer ring')
        pairs = sum(1 for n, a in enumerate(its) for b in its[:n] if a & b)
        if pairs:
            found.add('two holes touch')
        if pairs > 1:
            found.add('three holes or more in a chain')
        if any(n > 2 for n in Counter(corner for ring in [outer[i], *its] for corner in ring).values()):
            found.add('three rings of a part at one corner')
        if any(len(ring) > 4 for ring in part[1:]):
            found.add('a hole of more than four corners')
        for j, land in enumerate(outer):
            for ring in part[1:]:
                if j != i and inside(parts[j][0], ring):
                    found.add('an island in a hole')
                    if land & set(ring):
                        found.add('an island touches the hole it lies in')
    if any(len(rings) > 1 for rings in parts) and len(parts) > 1 and any(set(part[0]) & set(ring) for part in parts for other in parts if other is not part for ring in other[1:]):
        found.add('a part touches a hole of another')
    return found


def inside(ring, around):
    """Whether a point just within the first corners of the ring is one that the other goes round. The two do not cross."""
    (ax, ay), (bx, by), (cx, cy) = min(zip(ring[-1:] + ring[:-1], ring, ring[1:] + ring[:1]), key=lambda three: (three[1][1], three[1][0]))
    tiny = Fraction(1, 10**40)
    x, y = bx + tiny * (ax - bx + cx - bx), by + tiny * (ay - by + cy - by)
    count = 0
    for (px, py), (qx, qy) in zip(around, around[1:] + around[:1]):
        if (py > y) != (qy > y) and px + (y - py) * (qx - px) / (qy - py) > x:
            count += 1
    return count % 2 == 1


def edges_and_parts(fill, outline):
    """The edges, from the program for conditions 1 to 4, and the parts."""
    from parts import edges_program, parts_of
    edges = [tuple(tuple(Fraction(v) for v in corner) for corner in edge) for edge in edges_program().repaired(outline, fill)]
    return edges, parts_of(edges)


def spoilt(r, parts):
    """Wrong answers made from a right one: a name, the parts, and a condition that has to fail."""
    def with_part(i, part, others=()):
        return [part if n == i else others[1] if others and n == others[0] else its for n, its in enumerate(parts)]
    i = r.randrange(len(parts))
    outer, *its = parts[i]
    yield 'an edge left out', with_part(i, [outer[1:], *its]), '5'
    yield 'a part twice', parts + [parts[i]], '8'
    yield 'a ring that begins elsewhere', with_part(i, [outer[1:] + outer[:1], *its]), 'order'
    yield 'the outer ring the other way round', with_part(i, [outer[:1] + outer[:0:-1], *its]), '7'
    if len(parts) > 1:
        yield 'the parts in another order', parts[1:] + parts[:1], 'order'
        j = r.choice([j for j in range(len(parts)) if j != i])
        if its:
            yield 'a hole in another part', with_part(i, [outer, *its[1:]], (j, sorted([*parts[j], its[0]], key=lambda ring: ring != parts[j][0]))), '8'
        if set(outer) & set(parts[j][0]):
            yield 'two outer rings joined at a corner', [part for n, part in enumerate(with_part(i, [joined(outer, parts[j][0]), *its, *parts[j][1:]])) if n != j], '6'
    if its:
        yield 'a hole the wrong way round', with_part(i, [outer, its[0][:1] + its[0][:0:-1], *its[1:]]), '7'
        yield 'a hole left out', with_part(i, [outer, *its[1:]]), '5'
        yield 'a hole as a part', with_part(i, [outer, *its[1:]]) + [[its[0]]], '7'
        for hole in its:
            if set(outer) & set(hole):
                yield 'a hole joined to the outer ring', with_part(i, [joined(outer, hole), *(ring for ring in its if ring is not hole)]), '6'
                break
    if len(its) > 1:
        yield 'the holes in another order', with_part(i, [outer, *its[1:], its[0]]), 'order'
        for hole in its[1:]:
            if set(its[0]) & set(hole):
                yield 'two holes joined at a corner', with_part(i, [outer, joined(its[0], hole), *(ring for ring in its[1:] if ring is not hole)]), '6'
                break


def joined(one, other):
    """One ring that goes along two from a corner that both have."""
    corner = next(p for p in one if p in other)
    i, j = one.index(corner), other.index(corner)
    return one[:i] + other[j:] + other[:j] + one[i:]


def main(seed, count):
    from check_parts import check_parts, check_points
    r = random.Random(f'spoilt {seed}')
    seen, bad, refused = Counter(), 0, Counter()
    for kind, fill, outline in outlines(seed, count):
        edges, parts = edges_and_parts(fill, outline)
        wrong = check_parts(edges, parts)
        if not check_points(outline, fill, parts):
            wrong['points'] = 'the points are not those of S'
        if wrong:
            bad += 1
            print('FAILS', fill, outline, wrong)
        seen.update({kind, fill} | cases(edges, parts))
        for name, its, condition in spoilt(r, parts) if parts else ():
            refused[name] += 1
            if condition not in check_parts(edges, its):
                bad += 1
                print('NOT REFUSED at', condition, name, fill, outline, check_parts(edges, its))
    print(f'seed {seed}: {count} outlines, {bad} faults')
    print('; '.join(f'{name} {n}' for name, n in sorted(seen.items(), key=lambda item: -item[1])))
    print('wrong answers, all refused at the condition they break: ' if not bad else 'wrong answers: ', '; '.join(f'{name} {n}' for name, n in refused.items()))
    seldom = [name for name, n in seen.items() if n < count / 500]
    if seldom:
        print('too seldom:', seldom)
    return bad or seldom


if __name__ == '__main__':
    sys.exit(bool(main(int(sys.argv[1]) if len(sys.argv) > 1 else 1, int(sys.argv[2]) if len(sys.argv) > 2 else 2000)))
