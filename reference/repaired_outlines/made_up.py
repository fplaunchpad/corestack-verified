"""Made-up questions for the repaired outlines, each with an answer from a second way that takes nothing from repaired_outlines.py.

made_up.py [SEED [COUNT]] [--write]. It ends with an error when the two ways differ, when an answer does not meet the four conditions of
the rule, when an answer that is spoilt on purpose meets them, or when a case of the list comes too seldom. With --write it prints one
line of JSON for each question and its answer. made_up.py SEED 1 large asks for the largest sizes.
"""
import importlib.util
import json
import os
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

spec = importlib.util.spec_from_file_location('shape_questions', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shape_chains', 'made_up.py'))
second = importlib.util.module_from_spec(spec)
spec.loader.exec_module(second)
D, laid, rect, turned = second.D, second.laid, second.rect, second.turned
# less than the way between any two different things of a question
TINY = Fraction(1, 10**250)
FILLS = 'odd', 'round', 'side'


# ================================================ the points of S

def turns_around(ring, p):
    """How often the ring goes round a point that is on none of its edges, by the quarters it passes."""
    x, y = p
    quarters = [((0 if u > x else 1) if v > y else (2 if u <= x else 3)) for u, v in ring]
    total = 0
    for i, now in enumerate(quarters):
        step = (now - quarters[i - 1]) % 4
        if step == 2:
            (ax, ay), (bx, by) = ring[i - 1], ring[i]
            step = 2 if (ax - x) * (by - y) - (ay - y) * (bx - x) > 0 else -2
        total += -1 if step == 3 else step
    return total // 4


def in_s(outline, fill, p):
    """Whether the point, which is on no line, is one of the repaired outline."""
    total = 0
    for part in outline:
        its = [turns_around(ring, p) if ring else 0 for ring in part]
        if fill == 'odd' and sum(its) % 2:
            return True
        if fill == 'round' and its and its[0] and its[1:] == [0] * (len(its) - 1):
            return True
        for n, (ring, t) in enumerate(zip(part, its)):
            t = t if second.fan([[ring]])[0] and runs_against_the_clock(ring) else -t
            total += t if n == 0 else -t
    return fill == 'side' and total > 0


def runs_against_the_clock(ring):
    ox, oy = ring[0]
    return sum((b[0] - ox) * (c[1] - oy) - (b[1] - oy) * (c[0] - ox) for b, c in zip(ring[1:], ring[2:])) > 0


# ================================================ the second way

def cut(edges):
    """For each edge its pieces between the points at which another edge meets it, as pairs of ends in its direction."""
    result = []
    for a, b in edges:
        along = 0 if a[0] != b[0] else 1
        at = {a, b}
        for c, d in edges:
            if any(max(c[i], d[i]) < min(a[i], b[i]) or min(c[i], d[i]) > max(a[i], b[i]) for i in (0, 1)):
                continue
            at |= set(common(a, b, c, d))
        at = sorted(at, key=lambda p: p[along], reverse=a[along] > b[along])
        result.append(list(zip(at, at[1:])))
    return result


def common(a, b, c, d):
    """The points that two edges with a length have in common. When they share a piece, its two ends."""
    def cross(p, q, v):
        return (q[0] - p[0]) * (v[1] - p[1]) - (q[1] - p[1]) * (v[0] - p[0])

    def between(p, q, v):
        return min(p[0], q[0]) <= v[0] <= max(p[0], q[0]) and min(p[1], q[1]) <= v[1] <= max(p[1], q[1])
    here, there = cross(a, b, c), cross(a, b, d)
    if here == there == 0:
        return {v for v in (c, d) if between(a, b, v)} | {v for v in (a, b) if between(c, d, v)}
    if here == there:
        return set()
    k = Fraction(here) / (here - there)
    p = c[0] + k * (d[0] - c[0]), c[1] + k * (d[1] - c[1])
    return {p} if 0 <= k <= 1 and between(a, b, p) else set()


def line_of(a, b):
    """The same three numbers for all edges in one line."""
    p, q = b[1] - a[1], a[0] - b[0]
    r = p * a[0] + q * a[1]
    p, q, r = (Fraction(v) for v in (p, q, r))
    first = p or q
    return p / first, q / first, r / first


def beside(a, b):
    """The points to the left and to the right of the middle of an edge."""
    x, y, ux, uy = Fraction(a[0] + b[0]) / 2, Fraction(a[1] + b[1]) / 2, b[0] - a[0], b[1] - a[1]
    return (x - uy * TINY, y + ux * TINY), (x + uy * TINY, y - ux * TINY)


def expected_edges(outline, fill):
    """All pieces of one line are looked at together, from one end of the line to the other."""
    lines = [(tuple(a), tuple(b)) for a, b in second.sides_of(outline) if a != b]
    on_line = defaultdict(set)
    for pieces in cut(lines):
        for a, b in pieces:
            on_line[line_of(a, b)].add((min(a, b), max(a, b)))
    kept, degree = {}, Counter()
    for line, pieces in on_line.items():
        its = []
        for a, b in sorted(pieces):
            left, right = (in_s(outline, fill, p) for p in beside(a, b))
            if left != right:
                its.append((a, b, left))
                degree.update([a, b])
        kept[line] = its
    found = []
    for its in kept.values():
        run = None
        for a, b, forward in its:
            if run and run[1] == a and degree[a] == 2:
                run[1] = b
                continue
            if run:
                found.append(run)
            run = [a, b, forward]
        if run:
            found.append(run)
    found = [(a, b) if forward else (b, a) for a, b, forward in found]
    return sorted(found, key=lambda edge: [v for x, y in edge for v in (y, x)])


def in_numbers(edges):
    return [[[[v.numerator, v.denominator] for v in map(Fraction, corner)] for corner in edge] for edge in edges]


def expected(q):
    edges = [None if outline is None else expected_edges(outline, q['fill']) for outline in q['outlines']]
    return {'outlines': [[1, []] if its is None else [0 if its else 2, in_numbers(its)] for its in edges], 'remain': [i + 1 for i, its in enumerate(edges) if its]}, edges


# ================================================ the four conditions, on any list of edges

def counted(edges, p):
    """The edges that count for the point and go north, less those that go south, by the words of places section 2."""
    total = 0
    for a, b in edges:
        south, north = (a, b) if a[1] < b[1] else (b, a)
        if south[1] <= p[1] < north[1] and south[0] + Fraction(p[1] - south[1]) * (north[0] - south[0]) / (north[1] - south[1]) > p[0]:
            total += 1 if south == a else -1
    return total


def in_box(p, ends):
    (ax, ay), (bx, by) = ends
    return (ax <= p[0] <= bx or bx <= p[0] <= ax) and (ay <= p[1] <= by or by <= p[1] <= ay)


def broken(outline, fill, edges):
    """Which of the conditions 1 to 4 do not hold.

    The first is looked at on both sides of each piece of each line and each edge, level ones too, so in every face that the lines and
    edges make, and in eight directions around each corner."""
    wrong = set()
    if any(a == b for a, b in edges):
        return {3}
    lines = {(tuple(a), tuple(b)) for a, b in second.sides_of(outline) if a != b}
    every = [*{(min(edge), max(edge)) for edge in lines | set(edges)}]
    points = {p for pieces in cut(every) for a, b in pieces for p in beside(a, b)}
    for x, y in {corner for edge in edges for corner in edge}:
        around = [(x + i * TINY, y + j * TINY) for i, j in product((-1, 0, 1), repeat=2)]
        # the eight points are on no line and no edge that is farther away than they are
        near = [(a, b) for a, b in every if in_box((x, y), ((min(a[0], b[0]) - TINY, min(a[1], b[1]) - TINY), (max(a[0], b[0]) + TINY, max(a[1], b[1]) + TINY)))]
        points |= {p for p in around if not any(in_box(p, (a, b)) and (b[0] - a[0]) * (p[1] - a[1]) == (b[1] - a[1]) * (p[0] - a[0]) for a, b in near)}
    if any(counted(edges, p) != in_s(outline, fill, p) for p in points):
        wrong.add(1)
    begins, ends = Counter(a for a, _ in edges), Counter(b for _, b in edges)
    if begins != ends:
        wrong.add(2)
    boxes = [tuple(f(corner[i] for corner in edge) for f in (min, max) for i in (0, 1)) for edge in edges]
    for (one, a), (other, b) in combinations(zip(edges, boxes), 2):
        if a[2] < b[0] or b[2] < a[0] or a[3] < b[1] or b[3] < a[1]:
            continue
        shared = common(*one, *other)
        if len(shared) > 1 or shared - (set(one) & set(other)):
            wrong.add(3)
    before, behind = {b: a for a, b in edges}, dict(edges)
    for p in begins:
        if begins[p] == ends[p] == 1 and line_of(before[p], p) == line_of(p, behind[p]):
            wrong.add(4)
    return wrong


def spoilt(r, edges):
    """(what is done to the edges, the edges, the condition that must be broken)."""
    level = [edge for edge in edges if edge[0][1] == edge[1][1]]
    if level:
        yield 'all level edges are left out', [edge for edge in edges if edge not in level], 2
        yield 'one level edge is left out', [edge for edge in edges if edge != level[0]], 2
    i = r.randrange(len(edges))
    a, b = edges[i]
    rest = edges[:i] + edges[i + 1:]
    half = (Fraction(a[0] + b[0]) / 2, Fraction(a[1] + b[1]) / 2)
    yield 'an edge is left out', rest, 2
    yield 'an edge is cut in the middle', rest + [(a, half), (half, b)], 4
    yield 'an edge is given twice', edges + [(a, b)], 3
    yield 'an edge of length 0', edges + [(a, a)], 3
    yield 'an edge there and back', edges + [(half, (half[0] + 1, half[1] + 1)), ((half[0] + 1, half[1] + 1), half)], 3
    yield 'all edges run the other way', [(b, a) for a, b in edges], 1


# ================================================ what is asked

def by_chance(r, size, corners):
    return [[r.randint(0, size), r.randint(0, size)] for _ in range(corners)]


def an_outline(r, turn, names):
    way = r.random()
    if way < .1:
        names.add('`M`')
        return None
    if way < .45:
        name, its = second.drawn_shape(r, turn, second.SHAPES, .06)
        names.add(name)
    elif way < .75:
        size = r.choice([2, 3, 4, 6])
        its = [[by_chance(r, size, r.choice([3, 4, 5, 6, 8])) for _ in range(r.choice([1, 1, 2]))] for _ in range(r.choice([1, 1, 2]))]
        if r.random() < .15:
            # corners that are not on the net, so that a crossing has long numbers
            its = [[[[v + Fraction(r.randint(0, 10**6), 10**6) for v in corner] for corner in ring] for ring in part] for part in its]
    elif way < .85:
        # rectangles with sides in common
        its = [[rect(w, s, w + r.randint(1, 3), s + r.randint(1, 3))[::r.choice([1, -1])] for w, s in by_chance(r, 3, r.choice([1, 1, 2]))] for _ in range(r.choice([2, 3, 4]))]
        if r.random() < .6:
            # two holes with land in common, in the same direction or not
            w, s = r.randint(1, 3), r.randint(1, 3)
            its = [[rect(0, 0, 6, 6), rect(1, 1, 4, 4), rect(w, s, w + r.randint(1, 2), s + r.randint(1, 3))]]
    elif way < .93:
        # corners in the middle of sides, spikes and corners given twice
        ring = rect(0, 0, 4, 4)
        for _ in range(r.choice([2, 3, 4])):
            i = r.randrange(len(ring))
            a, b = ring[i - 1], ring[i]
            middle = [Fraction(a[0] + b[0], 2), Fraction(a[1] + b[1], 2)]
            ring[i:i] = r.choice([[middle], [[*a]], [middle, [middle[0] + r.randint(-3, 3), middle[1] + r.randint(-3, 3)], middle]])
        its = [[[[4 * v for v in corner] for corner in ring]]]
    else:
        its = [[by_chance(r, 8, r.randint(13, 18))]]
    its = turned(r, its)
    u = r.choice([1, 1, 2, 10**12, r.randint(1, 10**13)])
    x, y = r.choice([(0, 0), (-3 * u, -2 * u), (78 * D, 13 * D + D // 2), (r.randint(-179 * D, 179 * D), r.randint(-59 * D, 59 * D)), (-180 * D, -60 * D)])
    if any(isinstance(v, Fraction) and v.denominator > 4 for part in its for ring in part for corner in ring for v in corner):
        u = max(u, 10**6)
    v = r.choice([u, u, 2 * u])
    if (x, y) == (-180 * D, -60 * D):
        # no corner is beyond the end of the range, and one can be on it
        x, y = (at - min([corner[i] for part in its for ring in part for corner in ring] or [0]) * size for i, at, size in ((0, x, u), (1, y, v)))
    return laid(its, (x, y, u, v))


def make(r, turn):
    names = set()
    return {'fill': FILLS[turn % 3], 'outlines': [an_outline(r, turn // 3 + 7 * i, names) for i in range(r.choice([1, 1, 2, 3]) if turn % 40 else 0)]}, names


# ================================================ what is reached

def look(tags, q, edges):
    fill = q['fill']
    tags.add(f'`{fill}`')
    if not q['outlines']:
        tags.add('no outline in the list')
    for outline, its in zip(q['outlines'], edges):
        if outline is None:
            continue
        second.look_outlines(tags, [outline])
        lines = [(tuple(a), tuple(b)) for a, b in second.sides_of(outline) if a != b]
        others = [expected_edges(outline, other) for other in FILLS if other != fill]
        degree = Counter(corner for edge in its for corner in edge)
        corners = {tuple(corner) for part in outline for ring in part for corner in ring}
        pieces = {(min(piece), max(piece)) for all_of in cut(lines) for piece in all_of}
        near = Counter(p for piece in pieces for p in piece)
        found = {
            f'reason 0, `{fill}`': its, f'reason 2, `{fill}`': not its, 'an outline without an edge of any length': not lines, 'edges, and none remains': lines and not its, f'`{fill}` gives other edges than another way': any(other != its for other in others),
            'a level edge': any(a[1] == b[1] for a, b in its), 'an upright edge': any(a[0] == b[0] for a, b in its), 'a slanting edge': any(a[0] != b[0] and a[1] != b[1] for a, b in its),
            'a corner that is a fraction': any(Fraction(v).denominator > 1 for corner in degree for v in corner), 'a corner where two lines cross': any(corner not in corners for corner in degree), 'four edges or more meet': any(v >= 4 for v in degree.values()), 'six edges or more meet': any(v >= 6 for v in degree.values()),
            'three lines cross in one point': any(v >= 6 for v in near.values()), 'a corner in the middle of a side is gone': any(corner in near and corner not in degree and any(common(*edge, corner, (corner[0] + 1, corner[1])) & {corner} for edge in its) for corner in corners),
            'an edge of several pieces': any((min(edge), max(edge)) not in pieces for edge in its), 'a line that is no border': any(not any(common(*piece, *edge) and line_of(*piece) == line_of(*edge) and len(common(*piece, *edge)) > 1 for edge in its) for piece in pieces),
            'edges that lie on one another': len(pieces) < sum(map(len, cut(lines))), 'a line on a straight way through where four edges meet': any(degree[p] >= 4 and any(line_of(*e) == line_of(*f) for e, f in combinations([edge for edge in its if p in edge], 2)) for p in degree),
            'a hole': sum((a[0] * b[1] - b[0] * a[1]) for a, b in its) and hole_in(its), 'numbers of more than 64 bits in a corner': any(max(abs(Fraction(v).numerator), Fraction(v).denominator) >= 2**63 for corner in degree for v in corner)}
        tags |= {name for name, holds in found.items() if holds}


def hole_in(edges):
    """Whether, of the rings that turn as far left as they can, one runs with the clock."""
    left = defaultdict(list)
    for a, b in edges:
        left[a].append(b)
    while any(left.values()):
        start = next(a for a, its in left.items() if its)
        ring, here, last = [start], start, None
        while True:
            its = left[here]
            if last is not None and len(its) > 1:
                way = here[0] - last[0], here[1] - last[1]
                its.sort(key=lambda b: second.math.atan2(float(way[0] * (b[1] - here[1]) - way[1] * (b[0] - here[0])), float(way[0] * (b[0] - here[0]) + way[1] * (b[1] - here[1]))))
            last, here = here, its.pop()
            if here == start:
                break
            ring.append(here)
        if not runs_against_the_clock(ring):
            return True
    return False


CASES = [f'`{fill}`' for fill in FILLS] + [f'reason {n}, `{fill}`' for n in (0, 2) for fill in FILLS] + [f'`{fill}` gives other edges than another way' for fill in FILLS] + ['`M`', 'no outline in the list', 'an outline without an edge of any length', 'edges, and none remains', 'a level edge', 'an upright edge', 'a slanting edge',
         'a corner that is a fraction', 'a corner where two lines cross', 'four edges or more meet', 'six edges or more meet', 'three lines cross in one point', 'a corner in the middle of a side is gone', 'an edge of several pieces', 'a line that is no border', 'edges that lie on one another', 'a line on a straight way through where four edges meet', 'a hole',
         'numbers of more than 64 bits in a corner', *second.PARTS, *second.SHAPES]
SPOILT = ['all level edges are left out', 'one level edge is left out', 'an edge is left out', 'an edge is cut in the middle', 'an edge is given twice', 'an edge of length 0', 'an edge there and back', 'all edges run the other way']

# ================================================ what is refused

FAULTS = {'Argument': [second.word('fill')], 'Range': second.corner_out('an outline', lambda q: second.rings_of(q['outlines']))}


def spoil(r, turn, changes):
    for _ in range(80):
        q = json.loads(json.dumps(make(r, r.randrange(1, 10**6))[0]))
        try:
            for _, change in sorted(changes, key=lambda each: each[0] == 'Argument'):
                change(r, q)
            return q
        except IndexError:
            continue


def plans():
    rows = [(refusal, f'{refusal}: {name}', [(refusal, change)]) for refusal, faults in FAULTS.items() for _, name, change in faults for _ in range(20)]
    rows += [('Argument', 'Argument beside Range', [('Argument', a[2]), ('Range', b[2])]) for a, b in product(*FAULTS.values()) for _ in range(6)]
    random.Random('plans').shuffle(rows)
    return rows


def made(seed, count, kind='repaired'):
    """(question, cases, answer), all without repaired_outlines.py."""
    rows = plans()
    accepted = refused = 0
    for turn in range(count):
        r = random.Random(f'{seed} {turn}')
        if (turn + 1) * len(rows) // 2_000 > turn * len(rows) // 2_000:
            name, tag, changes = rows[refused % len(rows)]
            refused += 1
            yield {'question': kind, **spoil(r, turn, changes)}, {tag}, {'refused': name}
            continue
        q, names = make(r, accepted)
        accepted += 1
        found, edges = expected(q)
        tags = set(names)
        look(tags, q, edges)
        yield {'question': kind, **q}, tags, {'answer': found}


def large(seed):
    """(name, question, answer) for the largest sizes and the first that are refused. Most hold one list many times."""
    million, bad = 10**6, [200 * D, 0]
    q = {'question': 'repaired', 'fill': 'odd'}
    box = [[rect(0, 0, 2, 2)]]
    yield '1,000,000 outlines', {**q, 'outlines': [None] * (million - 1) + [box]}, {'answer': {'outlines': [[1, []]] * (million - 1) + [[0, in_numbers(expected_edges(box, 'odd'))]], 'remain': [million]}}
    yield '1,000,001 outlines', {**q, 'outlines': [None] * million + [[[[bad]]]]}, {'refused': 'Size'}
    yield '1,000,001 outlines, and another word', {**q, 'fill': 'even', 'outlines': [None] * (million + 1)}, {'refused': 'Argument'}
    yield '100,000,101 things', {**q, 'outlines': [[[[bad] * million] * 50]] * 2}, {'refused': 'Size'}
    r = random.Random(f'large {seed}')
    for fill in FILLS:
        its = {'fill': fill, 'outlines': [laid([[by_chance(r, 10**6, 60)]], (78 * D, 13 * D, 10**6, 10**6)), laid(turned(r, second.many_parts(r, 6, 200)), (78 * D, 13 * D, 2 * 10**11, 2 * 10**11))]}
        yield f'60 corners by chance, and six parts with rings of 200 corners, `{fill}`', {'question': 'repaired', **its}, {'answer': expected(its)[0]}


def read(edges):
    return [tuple(tuple(Fraction(*v) for v in corner) for corner in edge) for edge in edges]


def main():
    from repaired_outlines import answer
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    if arguments[2:3] == ['large']:
        for name, q, wanted in large(seed):
            if answer(q) != wanted:
                sys.exit(f'DIFFERS: {name}')
            print(f'agrees   {name}')
        return
    reached, refused, checked = Counter(), 0, 0
    for turn, (q, tags, wanted) in enumerate(made(seed, count)):
        got = answer(q)
        if got != wanted:
            sys.exit(f'DIFFERS: {json.dumps(q)[:3000]}\nrepaired_outlines.py {got}\nmade_up.py {wanted}')
        if write:
            print(json.dumps([q, got]))
            continue
        reached.update(tags)
        refused += 'refused' in got
        r = random.Random(f'spoilt {seed} {turn}')
        for outline, (_, edges) in zip(q['outlines'], got['answer']['outlines'] if 'answer' in got else []):
            if outline is None:
                continue
            edges = read(edges)
            wrong = broken(outline, q['fill'], edges)
            checked += 1
            if wrong:
                sys.exit(f'CONDITION {wrong} does not hold: {json.dumps(outline)[:3000]} {q["fill"]} {edges}')
            for name, its, condition in spoilt(r, edges) if edges and len(edges) < 20 else []:
                if condition not in broken(outline, q['fill'], its):
                    sys.exit(f'NOT SEEN: {name}: {json.dumps(outline)[:3000]} {q["fill"]}')
                reached[f'seen as wrong: {name}'] += 1
    if write:
        return
    print(f'repaired: {count} questions, {refused} of them refused. The four conditions hold for the edges of {checked} outlines')
    cases = [*dict.fromkeys(CASES + [f'seen as wrong: {name}' for name in SPOILT] + [tag for _, tag, _ in sorted(plans(), key=lambda row: ('beside' in row[1], row[1]))])]
    few = 0
    for name in cases + sorted(set(reached) - set(cases)):
        low = name in cases and reached[name] * 2_000 < 20 * count
        few += low
        print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in cases else '  (not in the list)'))
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
