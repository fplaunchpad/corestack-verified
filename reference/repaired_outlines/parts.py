"""The valid polygons of repaired outlines, from the words of section 6 of rule_3.md with its changes for conditions 5 to 9.

parts_of(edges) gives the parts for the edges of one outline. A part is a list of rings, the outer one first, and a ring is the list of
its corners in the direction of its edges. A corner is a pair of fractions, longitude first.

answer(question) takes a question of repaired_outlines and gives a list of (reason, parts), or the name of the reason it is refused for.
numbers(answers) and text(answers) write that down. The edges come from the program repaired_outlines.py. Its folder is the variable
REPAIRED_OUTLINES, or the folder repaired_outlines beside this one.

The way: the plane is cut into bands at the latitude of each corner, and each band into cells by the edges that cross it. Cells of S that
share a stretch of the line between two bands hang together. Each lot of cells that hang together is the inside of a part. The edges of
the part are those with one of its cells to their left. They are walked in any way, and each time the walk is back at a corner, the loop
since then is a ring.
"""
import os
import sys
from fractions import Fraction


def low(corner):
    """By the latitude, then the longitude."""
    return corner[1], corner[0]


def by_edge(edge):
    """The order of the edges: by the first corner, then the second."""
    return low(edge[0]), low(edge[1])


def x_at(edge, y):
    (ax, ay), (bx, by) = edge
    return ax + Fraction(y - ay) * (bx - ax) / (by - ay)


def cells_of(edges):
    """The cells of S, as (band, west edge, east edge), and the latitudes that part the bands.

    In a band no two edges cross, so they have one order from west to east."""
    lines = sorted({corner[1] for edge in edges for corner in edge})
    cells = []
    for band, (south, north) in enumerate(zip(lines, lines[1:])):
        across = [edge for edge in edges if min(edge[0][1], edge[1][1]) <= south and max(edge[0][1], edge[1][1]) >= north]
        across.sort(key=lambda edge: x_at(edge, Fraction(south + north) / 2))
        count = 0
        for i in range(len(across) - 1, 0, -1):
            count += 1 if across[i][1][1] > across[i][0][1] else -1
            if count not in (0, 1):
                raise ValueError('the edges are not the border of a set of points')
            if count == 1:
                cells.append((band, across[i - 1], across[i]))
    return cells, lines


def pieces_of(edges):
    """The edges of each piece of S that hangs together, as a list for each piece."""
    cells, lines = cells_of(edges)
    chief = list(range(len(cells)))

    def find(i):
        while chief[i] != i:
            i = chief[i]
        return i

    def stretch(i, y):
        _, west, east = cells[i]
        return x_at(west, y), x_at(east, y)

    in_band = {}
    for i, (band, _, _) in enumerate(cells):
        in_band.setdefault(band, []).append(i)
    for band, y in enumerate(lines[1:-1]):
        for i in in_band.get(band, []):
            w, e = stretch(i, y)
            for j in in_band.get(band + 1, []):
                west, east = stretch(j, y)
                if max(w, west) < min(e, east):
                    chief[find(i)] = find(j)

    left = {}
    for i, (_, west, east) in enumerate(cells):
        left.setdefault(west, set()).add(find(i))
        left.setdefault(east, set()).add(find(i))
    for edge in edges:
        (ax, y), (bx, by) = edge
        if y == by:
            # the cell to the left of a level edge is north of it when the edge goes east
            band = lines.index(y) - (0 if bx > ax else 1)
            for i in in_band.get(band, []):
                w, e = stretch(i, y)
                if max(w, min(ax, bx)) < min(e, max(ax, bx)):
                    left.setdefault(edge, set()).add(find(i))
    pieces = {}
    for edge in edges:
        if len(left.get(edge, ())) != 1:
            raise ValueError('an edge has not one piece of S to its left')
        pieces.setdefault(min(left[edge]), []).append(edge)
    return list(pieces.values())


def loops_of(edges):
    """The rings of the border of one piece, as lists of edges."""
    onward = {}
    for edge in edges:
        onward.setdefault(edge[0], []).append(edge)
    rings = []
    for first in list(onward):
        walk, at = [], first
        while True:
            if walk and at in [edge[0] for edge in walk]:
                start = [edge[0] for edge in walk].index(at)
                rings.append(walk[start:])
                walk = walk[:start]
            elif onward[at]:
                walk.append(onward[at].pop())
                at = walk[-1][1]
            else:
                break
        if walk:
            raise ValueError('at a corner fewer edges begin than end')
    return rings


def twice_the_area(ring):
    return sum(ax * by - bx * ay for (ax, ay), (bx, by) in ring)


def parts_of(edges):
    edges = [tuple(tuple(Fraction(v) for v in corner) for corner in edge) for edge in edges]
    parts = []
    for piece in pieces_of(edges):
        rings = []
        for ring in loops_of(piece):
            start = min(range(len(ring)), key=lambda i: low(ring[i][0]))
            rings.append(ring[start:] + ring[:start])
        outer = [ring for ring in rings if twice_the_area(ring) > 0]
        if len(outer) != 1:
            raise ValueError('a piece has not one outer ring')
        parts.append(outer + sorted((ring for ring in rings if ring is not outer[0]), key=lambda ring: by_edge(ring[0])))
    parts.sort(key=lambda part: by_edge(part[0][0]))
    return [[[edge[0] for edge in ring] for ring in part] for part in parts]


# ================================================ whole questions

def edges_program():
    here = os.path.dirname(os.path.abspath(__file__))
    folder = os.environ.get('REPAIRED_OUTLINES') or os.path.join(here, '..', 'repaired_outlines')
    if folder not in sys.path:
        sys.path.append(folder)
    import repaired_outlines
    return repaired_outlines


def answer(question):
    got = edges_program().answer(question)
    if 'refused' in got:
        return got['refused']
    answers = []
    for reason, edges in got['answer']['outlines']:
        answers.append((reason, parts_of([tuple(tuple(Fraction(*v) for v in corner) for corner in edge) for edge in edges])))
    return answers


def numbers(answers):
    """One list of whole numbers. For each outline its reason and the number of its parts, for each part the number of its rings, for each
    ring the number of its corners, and for each corner x and y, each as numerator and denominator."""
    result = []
    for reason, parts in answers:
        result += [reason, len(parts)]
        for part in parts:
            result.append(len(part))
            for ring in part:
                result.append(len(ring))
                for x, y in ring:
                    result += [x.numerator, x.denominator, y.numerator, y.denominator]
    return result


def text(answers):
    """One line for each outline: the numbers as above, a corner as (x,y), a fraction as 1/3 and a whole number without the 1."""
    lines = []
    for reason, parts in answers:
        words = [reason, len(parts)]
        for part in parts:
            words.append(len(part))
            for ring in part:
                words += [len(ring), *(f'({x},{y})' for x, y in ring)]
        lines.append(' '.join(map(str, words)))
    return '\n'.join(lines)


if __name__ == '__main__':
    import json
    for line in sys.stdin:
        asked = json.loads(line)
        got = answer(asked[0] if isinstance(asked, list) else asked)
        print('refused ' + got if isinstance(got, str) else text(got), flush=True)
