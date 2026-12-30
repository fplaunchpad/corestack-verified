"""A test of the count in one_answer.md: the inside of a part is in 1 + k pieces, where k is the number of independent circles in the drawing of rings and common corners.

Holes are single squares and pairs of a board, no two with a side in common and none on the outer ring, so holes that touch the outer ring are not asked here. The pieces are counted square by square."""
import collections
import random


def joined(nodes, links):
    chief = {v: v for v in nodes}

    def find(v):
        while chief[v] != v:
            v = chief[v]
        return v
    for a, b in links:
        chief[find(a)] = find(b)
    return len({find(v) for v in nodes})


def corners(cells):
    return {(x + a, y + b) for x, y in cells for a in (0, 1) for b in (0, 1)}


def ask(w, h, holes):
    """The pieces, and 1 + the circles."""
    gone = {c for hole in holes for c in hole}
    left = [(x, y) for x in range(w) for y in range(h) if (x, y) not in gone]
    pieces = joined(left, [((x, y), q) for x, y in left for q in ((x + 1, y), (x, y + 1)) if q[0] < w and q[1] < h and q not in gone])
    rings = [{(x, y) for x in range(w + 1) for y in range(h + 1) if x in (0, w) or y in (0, h)}] + [corners(hole) for hole in holes]
    common = [c for c, n in collections.Counter(c for r in rings for c in r).items() if n > 1]
    links = [(i, c) for i, r in enumerate(rings) for c in common if c in r]
    nodes = [*range(len(rings)), *common]
    return pieces, 1 + len(links) - len(nodes) + joined(nodes, links)


def main():
    r = random.Random(5)
    seen = collections.Counter()
    for _ in range(60000):
        w, h = r.randint(3, 8), r.randint(3, 8)
        holes, taken = [], set()
        for _ in range(r.randint(1, 40)):
            x, y = r.randrange(w), r.randrange(h)
            hole = [(x, y)] + ([r.choice([(x + 1, y), (x, y + 1)])] if r.random() < .3 else [])
            beside = {(a + dx, b + dy) for a, b in hole for dx, dy in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))}
            # a square on the border has a side on the outer ring
            if all(0 < a < w - 1 and 0 < b < h - 1 for a, b in hole) and not beside & taken:
                holes.append(hole)
                taken |= set(hole)
        pieces, circles = ask(w, h, holes)
        if pieces != circles:
            print('DIFFER', w, h, holes, pieces, circles)
            seen['differ'] += 1
        seen['asked'] += 1
        seen['in more than one piece'] += pieces > 1
        seen['most pieces'] = max(seen['most pieces'], pieces)
    print(dict(seen))


main()
