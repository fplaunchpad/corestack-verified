"""Conditions 5 to 9 and the order of the parts of a repaired outline, asked of any answer, each by its own words.

check_parts(edges, parts) gives a dict of what fails, from 'ring', '5', '6', '7', '8', '9' and 'order' to a few words. It is empty for an
answer that meets all. check_points(outline, fill, parts) looks at the points of S alone, from the outline that is given.
Nothing here is taken from parts.py.
"""
from collections import Counter
from fractions import Fraction


def ways(ring):
    """The edges of a ring that is given by its corners."""
    return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]


def crossing_latitudes(edges):
    """The latitudes of the points where two edges cross, also of those that only a wrong answer has."""
    found = set()
    for i, ((ax, ay), (bx, by)) in enumerate(edges):
        ux, uy = bx - ax, by - ay
        for (cx, cy), (dx, dy) in edges[:i]:
            if max(ax, bx) < min(cx, dx) or max(cx, dx) < min(ax, bx) or max(ay, by) < min(cy, dy) or max(cy, dy) < min(ay, by):
                continue
            s, t = ux * (cy - ay) - uy * (cx - ax), ux * (dy - ay) - uy * (dx - ax)
            vx, vy = dx - cx, dy - cy
            p, q = vx * (ay - cy) - vy * (ax - cx), vx * (by - cy) - vy * (bx - cx)
            if s * t < 0 and p * q < 0:
                found.add(cy + Fraction(s) / (s - t) * vy)
    return found


def turns_in_faces(rings, others=()):
    """For points in every face that all edges make together: the point and how often each ring goes round it.

    A face is open, so it reaches into a band between two latitudes at which edges begin, end or cross. In a band the edges do not cross,
    so a point between each two that are neighbours, half way up, meets every face."""
    owned = [(n, a, b) for n, ring in enumerate(rings) for a, b in ring if a != b] + [(None, a, b) for a, b in others if a != b]
    every = [*{(min(a, b), max(a, b)) for _, a, b in owned}]
    latitudes = sorted({p[1] for edge in every for p in edge} | crossing_latitudes(every))
    for south, north in zip(latitudes, latitudes[1:]):
        y = Fraction(south + north) / 2
        across = []
        for n, (ax, ay), (bx, by) in owned:
            if min(ay, by) < y < max(ay, by):
                across.append((ax + (y - ay) * (bx - ax) / (by - ay), n, 1 if by > ay else -1))
        places = sorted({x for x, _, _ in across})
        middles = [Fraction(w + e) / 2 for w, e in zip(places, places[1:])]
        for x in [places[0] - 1, *middles, places[-1] + 1] if places else [Fraction(0)]:
            turns = [0] * len(rings)
            for at, n, step in across:
                if at > x and n is not None:
                    turns[n] += step
            yield (x, y), turns


def can_be_ordered(rings):
    """Condition 9. The last ring of such an order has at most one corner in common with all others together. It can be taken away, and
    what is left has an order again, since each ring then has fewer before it. So any ring that can be last may be taken as the last."""
    left = [set(ring) for ring in rings]
    while len(left) > 1:
        for i, ring in enumerate(left):
            if len(ring & set().union(*left[:i], *left[i + 1:])) <= 1:
                del left[i]
                break
        else:
            return False
    return True


def by_latitude(corner):
    return corner[1], corner[0]


def first_edge(ring):
    return by_latitude(ring[0]), by_latitude(ring[1 % len(ring)])


def check_parts(edges, parts):
    wrong = {}
    if any(not part or any(not ring for ring in part) for part in parts):
        return {'ring': 'a part without a ring or a ring without an edge'}
    edges = [tuple(map(tuple, edge)) for edge in edges]
    parts = [[[tuple(corner) for corner in ring] for ring in part] for part in parts]

    given = Counter(edge for part in parts for ring in part for edge in ways(ring))
    asked = Counter(edges)
    if given != asked:
        wrong['5'] = f'{sum((asked - given).values())} edges are missing, {sum((given - asked).values())} are too many'

    if any(len(set(ring)) != len(ring) for part in parts for ring in part):
        wrong['6'] = 'a ring passes a corner twice'

    rings = [ways(ring) for part in parts for ring in part]
    for p, turns in turns_in_faces(rings, edges):
        turns = iter(turns)
        holding = 0
        for part in parts:
            outer, *holes = [next(turns) for _ in part]
            if outer not in (0, 1):
                wrong.setdefault('7', f'an outer ring goes round ({p[0]}, {p[1]}) {outer} times')
            if any(turn not in (0, -1) for turn in holes):
                wrong.setdefault('7', f'a hole goes round ({p[0]}, {p[1]}) {[turn for turn in holes if turn not in (0, -1)][0]} times')
            round_it = sum(turn != 0 for turn in holes)
            if round_it and not outer:
                wrong.setdefault('8', f'a hole goes round ({p[0]}, {p[1]}), and the outer ring of its part does not')
            if round_it > 1:
                wrong.setdefault('8', f'two holes of a part go round ({p[0]}, {p[1]})')
            holding += outer != 0 and not round_it
        if holding > 1:
            wrong.setdefault('8', f'({p[0]}, {p[1]}) is in two parts')

    if not all(can_be_ordered(part) for part in parts):
        wrong['9'] = 'the rings of a part touch in a circle'

    if any(ring[0] != min(ring, key=by_latitude) for part in parts for ring in part):
        wrong['order'] = 'a ring does not begin with its lowest corner'
    elif any(list(map(first_edge, part[1:])) != sorted(map(first_edge, part[1:])) for part in parts):
        wrong['order'] = 'the holes of a part are in another order'
    elif [first_edge(part[0]) for part in parts] != sorted(first_edge(part[0]) for part in parts):
        wrong['order'] = 'the parts are in another order'
    return wrong


# ================================================ the points of S, by shapes section 2

def in_s(outline, fill, turns):
    """turns holds the turns of each ring of each part, and outline the direction of each ring."""
    if fill == 'odd':
        return any(sum(turn % 2 for turn in part) % 2 for part in turns)
    if fill == 'round':
        return any(part and part[0] != 0 and all(turn == 0 for turn in part[1:]) for part in turns)
    total = 0
    for directions, part in zip(outline, turns):
        for place, (direction, turn) in enumerate(zip(directions, part)):
            total += direction * turn if place == 0 else -direction * turn
    return total >= 1


def check_points(outline, fill, parts):
    """Whether the points of the parts are those of S, in every face that the lines and the rings make together."""
    lines = [ways([tuple(corner) for corner in ring]) for part in outline for ring in part]
    directions = [[1 if sum(ax * by - bx * ay for (ax, ay), (bx, by) in ways(ring)) > 0 else -1 for ring in part] for part in outline]
    drawn = [ways(ring) for part in parts for ring in part]
    for _, turns in turns_in_faces(lines + drawn):
        turns = iter(turns)
        its = [[next(turns) for _ in part] for part in outline]
        holding = 0
        for part in parts:
            outer, *holes = [next(turns) for _ in part]
            holding += outer != 0 and not any(holes)
        if holding != in_s(directions, fill, its):
            return False
    return True
