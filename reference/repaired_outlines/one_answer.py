"""Is there one answer only? All ways to join the edges to rings and the rings to parts, for small shapes.

one_answer.py mesh NAME [WHICH OF]  every set of cells of a small mesh as S, or each OF-th from WHICH on. The names are below.
one_answer.py made SEED COUNT       the outlines of made_up_parts.py
one_answer.py text                  the shapes of the examples 6.10 to 6.13

At each corner every edge that ends is joined to every edge that begins, in all orders. A way whose rings pass a corner twice is dropped
by condition 6. Each ring is taken as outer ring and as hole, as far as condition 7 lets it, and each hole is given to each outer ring that
goes round all it goes round, as 8 asks. What is left is asked for 8 and 9 as a whole. Nothing is dropped for another reason. A shape with
more than MOST ways to join or to share out is not searched, and it is counted. The answer that is found has to be the one of parts.py.
"""
import sys
from collections import Counter
from itertools import permutations, product
from math import factorial, prod

from check_parts import can_be_ordered, check_parts, turns_in_faces

MOST = 50_000


def low(corner):
    return corner[1], corner[0]


def in_order(parts):
    """The one writing of a set of parts that has the order of the rule."""
    def begun(ring):
        i = min(range(len(ring)), key=lambda i: low(ring[i]))
        return ring[i:] + ring[:i]

    def first(ring):
        return low(ring[0]), low(ring[1])
    return sorted(([begun(outer), *sorted(map(begun, holes), key=first)] for outer, holes in parts), key=lambda part: first(part[0]))


def search(edges, seen):
    """All answers that meet 5 to 9, or None when there is too much to search."""
    ends, begins = {}, {}
    for i, (a, b) in enumerate(edges):
        begins.setdefault(a, []).append(i)
        ends.setdefault(b, []).append(i)
    if prod(factorial(len(its)) for its in begins.values()) > MOST:
        return None
    faces = {tuple(turns) for _, turns in turns_in_faces([[edge] for edge in edges])}
    corners = list(begins)
    answers, without_9 = [], 0
    for way in product(*(permutations(begins[p]) for p in corners)):
        seen['ways to join'] += 1
        after = {i: j for p, order in zip(corners, way) for i, j in zip(ends[p], order)}
        rings, todo = [], set(after)
        while todo:
            ring = [min(todo)]
            while after[ring[-1]] != ring[0]:
                ring.append(after[ring[-1]])
            todo -= set(ring)
            rings.append(ring)
        if any(len({edges[i][0] for i in ring}) < len(ring) for ring in rings):
            continue
        seen['ways that meet 5 and 6'] += 1
        turns = [[sum(face[i] for i in ring) for face in faces] for ring in rings]
        round_it = [frozenset(n for n, turn in enumerate(its) if turn) for its in turns]
        roles = [[role for role, right in (('outer', (0, 1)), ('hole', (0, -1))) if all(turn in right for turn in its)] for its in turns]
        for role in product(*roles):
            outer = [i for i, name in enumerate(role) if name == 'outer']
            holes = [i for i, name in enumerate(role) if name == 'hole']
            choices = [[o for o in outer if round_it[h] <= round_it[o]] for h in holes]
            if prod(map(len, choices)) > MOST:
                return None
            for choice in product(*choices):
                seen['ways to share out the holes'] += 1
                its = {o: [h for h, at in zip(holes, choice) if at == o] for o in outer}
                if any(round_it[h] & round_it[k] for hs in its.values() for n, h in enumerate(hs) for k in hs[:n]):
                    continue
                within = [round_it[o].difference(*(round_it[h] for h in hs)) for o, hs in its.items()]
                if sum(map(len, within)) != len(frozenset().union(*within)):
                    continue
                without_9 += 1
                as_corners = [[edges[i][0] for i in ring] for ring in rings]
                if all(can_be_ordered([as_corners[i] for i in (o, *hs)]) for o, hs in its.items()):
                    answers.append(in_order([(as_corners[o], [as_corners[h] for h in hs]) for o, hs in its.items()]))
    if without_9 > 1:
        seen['shapes with more than one answer to 5 to 8'] += 1
    seen['answers to 5 to 8'] += without_9
    return answers


# ================================================ shapes from a mesh

def squares(n, start=0):
    return [[(x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)] for y in range(start, start + n) for x in range(start, start + n)]


def halves(n, start=0):
    return [half for a, b, c, d in squares(n, start) for half in ([a, b, c], [a, c, d])]


def quarters(n, start=0):
    """Each square of side 2 in four triangles around its middle."""
    result = []
    for ring in squares(n):
        ring = [(2 * x + start, 2 * y + start) for x, y in ring]
        middle = ring[0][0] + 1, ring[0][1] + 1
        result += [[p, q, middle] for p, q in zip(ring, ring[1:] + ring[:1])]
    return result


def frame(n):
    return [cell for cell in squares(n) if any(v in (0, n) for p in cell for v in p)]


# the cells that are always in S, and those of which every set is taken
MESHES = {
    'squares4': ([], squares(4)),
    'halves3': ([], halves(3)),
    'quarters2': ([], quarters(2)),
    'framed4': (frame(6), squares(4, 1)),
    'framed5': (frame(7), squares(5, 1)),
    'framed_halves3': (frame(5), halves(3, 1)),
    'framed_quarters2': (frame(6), quarters(2, 1)),
}


def border_of(cells):
    """The edges of conditions 1 to 4 for a set of cells whose corners run against the clock."""
    sides = set()
    for ring in cells:
        for a, b in zip(ring, ring[1:] + ring[:1]):
            # a long side of a triangle lies along two sides of squares
            if abs(a[0] - b[0]) == 2 and a[1] == b[1] or abs(a[1] - b[1]) == 2 and a[0] == b[0]:
                middle = (a[0] + b[0]) // 2, (a[1] + b[1]) // 2
                sides |= {(a, middle), (middle, b)}
            else:
                sides.add((a, b))
    sides = {(a, b) for a, b in sides if (b, a) not in sides}
    begins, ends = Counter(a for a, _ in sides), dict((b, a) for a, b in sides)
    after = {a: b for a, b in sides}

    def straight(p):
        a, b = ends[p], after[p]
        return begins[p] == 1 and (p[0] - a[0]) * (b[1] - p[1]) == (p[1] - a[1]) * (b[0] - p[0])
    result = []
    for a, b in sides:
        if not straight(a):
            while straight(b):
                b = after[b]
            result.append((a, b))
    return sorted(result, key=lambda edge: (low(edge[0]), low(edge[1])))


def shapes(words):
    if words[0] == 'mesh':
        always, cells = MESHES[words[1]]
        which, of = map(int, words[2:4]) if len(words) > 3 else (0, 1)
        for n in range(which, 2**len(cells), of):
            yield border_of(always + [cell for i, cell in enumerate(cells) if n >> i & 1])
    elif words[0] == 'made':
        from made_up_parts import edges_and_parts, outlines
        for _, fill, outline in outlines(int(words[1]), int(words[2])):
            yield edges_and_parts(fill, outline)[0]
    else:
        from made_up_parts import edges_and_parts, rect
        five, four = rect(0, 0, 5, 5), rect(0, 0, 4, 4)
        for part in ([four, [(0, 0), (2, 1), (1, 2)]], [five, *(rect(x, y, x + 1, y + 1) for x, y in ((2, 1), (1, 2), (3, 2), (2, 3)))], [four, [(0, 0), (3, 1), (4, 4), (1, 3)]], [five, rect(1, 1, 2, 2), rect(2, 2, 3, 3)]):
            yield edges_and_parts('odd', [part])[0]


def main(words):
    from parts import parts_of
    seen, bad = Counter(), 0
    for edges in shapes(words):
        seen['shapes'] += 1
        answers = search(edges, seen)
        if answers is None:
            seen['not searched'] += 1
            continue
        seen['searched in full'] += 1
        seen['with a corner where four edges or more meet'] += len({a for a, _ in edges}) < len(edges)
        if len(answers) != 1 or answers[0] != parts_of(edges) or check_parts(edges, answers[0]):
            bad += 1
            print('LOOK', len(answers), 'answers', edges, answers, flush=True)
    print(' '.join(words) + ': ' + '; '.join(f'{name} {n}' for name, n in seen.items()) + f'; without exactly one answer, or not that of parts.py: {bad}', flush=True)
    return bad


if __name__ == '__main__':
    sys.exit(bool(main(sys.argv[1:] or ['text'])))
