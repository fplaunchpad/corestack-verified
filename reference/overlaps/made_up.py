"""Made-up inputs for overlaps.py.

    python made_up.py SEED [COUNT] [FILE]

Makes COUNT cases (default 300) of each kind, each with one or two shapes and a layer or a
grid, prints how often each branch, answer and refusal is reached, and writes the cases
with their answers to FILE, one JSON object in a line. Fractions are written as texts such
as 1/3, and what is not known as null. A name with count 0 was not reached.
"""
import json
import random
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

import overlaps

F = Fraction
MANY = F(1, 10**9)


# ------------------------------------------------------------- shapes, in lattice steps

def box(x, y, w, h):
    return [(x, y), (x + w, y), (x + w, y + h), (x, y + h)]


def ring(r, n=8):
    """Corners on a lattice, so that shapes often share corners and borders."""
    kind = r.choice(['box'] * 6 + ['triangle'] * 3 + ['any'] * 3
                    + ['eight', 'twice', 'line', 'out and back', 'two corners', 'point', 'empty'])
    x, y, w, h = r.randint(0, n - 1), r.randint(0, n - 1), r.randint(1, n), r.randint(1, n)
    b = box(x, y, w, h)
    out = {'box': b, 'triangle': b[:3], 'eight': [b[0], b[2], b[1], b[3]], 'twice': b * 2,
           'any': [(r.randint(0, n), r.randint(0, n)) for _ in range(r.randint(3, 6))],
           'line': [b[0], (x + w, y + h), (x + 2 * w, y + 2 * h)], 'two corners': b[:2],
           'out and back': b[:2] + [(x + 2 * w, y - h), b[1]] + b[2:], 'point': b[:1],
           'empty': []}[kind]
    if r.random() < 0.5:
        out = out[::-1]
    if out and r.random() < 0.2:
        out = out + out[:1]
    return out


def shape(r):
    parts = []
    for _ in range(r.choice([1, 1, 1, 2, 2, 3])):
        part = [ring(r)]
        if r.random() < 0.3:                              # holes, inside or sticking out
            x, y = r.randint(0, 6), r.randint(0, 6)
            part = [box(0, 0, 8, 8) if r.random() < 0.6 else part[0], box(x, y, r.randint(1, 4), r.randint(1, 4))]
            if r.random() < 0.4:
                part.append(part[1] if r.random() < 0.4 else ring(r))
        parts.append(part)
    return parts


def plain(r):
    return [[ring_of_area(r)]]


def ring_of_area(r):
    return box(r.randint(0, 4), r.randint(0, 4), r.randint(2, 8), r.randint(1, 8))


def moved(s, dx, dy):
    return [[[(x + dx, y + dy) for x, y in g] for g in part] for part in s]


def split(r, W, count):
    """Boxes side by side across all of W, so that shares are simple and sums are exact."""
    xs = [x for p in W for g in p for x, _ in g] or [0]
    west, wide = min(xs), max(max(xs) - min(xs), 1)
    at = sorted({F(0), F(1), *(F(r.randint(1, 19), 20) for _ in range(count - 1))})
    if r.random() < 0.3:
        at = [F(i, count) for i in range(count + 1)]       # equal ones, so ties
    return [[[box(west + a * wide, -1, (b - a) * wide, 20)]] for a, b in zip(at, at[1:])]


def place(r):
    """The south-west corner of the lattice and its step. Many have borders of strips
    among the lines of the lattice, or between them."""
    step = r.choice([F(1, 1000)] * 5 + [F(1, 400), F(1, 100), F(1, 7000)])
    if r.random() < 0.01:
        step = F(1, 16)                                    # tens of strips
    return r.choice([(F(78), F(13) - 4 * step), (F(78), F('13.001')), (F(78), F('13.0005')),
                     (F(80), -3 * step), (F(-180), F(-60)), (F(180) - 16 * step, F(60) - 16 * step),
                     (F(r.randint(-170, 170)), F(r.randint(-5800, 5800), 100)),
                     (F(77) + F(r.randint(0, 10**7), 10**7), F(29) + F(r.randint(0, 10**7), 10**7))]), step


def put(s, at):
    (x0, y0), step = at
    return [[[(x0 + x * step, y0 + y * step) for x, y in g] for g in part] for part in s]


def shapes_of(r):
    """One or two shapes in lattice steps, the second at times equal to the first."""
    one = shape(r) if r.random() < 0.6 else plain(r)
    return [one] + ([one if r.random() < 0.2 else shape(r)] if r.random() < 0.25 else [])


def spoiled(r, shapes):
    """At times a shape that has to be refused, beside the others."""
    if r.random() < 0.05:
        box_out = r.choice([box(F(10), F(60), 1, MANY), box(F(180), F(0), MANY, 1), box(F(0), F(-61), 1, 1)])
        return [[[box_out]]] + shapes
    if r.random() < 0.02:
        return shapes + [[]]
    return shapes


def layer_shapes(r, W):
    kind = r.choice(['split', 'split', 'any', 'any', 'mixed', 'around', 'sliver', 'none'])
    if kind == 'none':
        return []
    if kind == 'around':                                   # a hole around W, or beside W
        return [[[box(-5, -5, 40, 40), *(W[0] if W else [])]], moved(plain(r), 20, 0)]
    if kind == 'sliver':                                   # over the west side of W by a hair
        xs = [x for p in W for g in p for x, _ in g] or [0]
        return [[[box(min(xs) - 1, 0, 1 + F(1, r.choice([10**4, 10**7, 10**12])), 8)]]] + split(r, W, 1)[:r.randint(0, 1)]
    out = split(r, W, r.randint(1, 4)) if kind != 'any' else []
    if kind == 'split' and out and r.random() < 0.4:
        out.pop(r.randrange(len(out)))
    if kind != 'split':
        out += [shape(r) for _ in range(r.randint(1, 3))]
    if out and r.random() < 0.15:
        out.append(out[0])
    r.shuffle(out)
    return out


def limit(r, exact_shares, usual):
    """A limit that is often met exactly, or missed by a little."""
    k = r.random()
    if exact_shares and k < 0.5:
        v = r.choice(exact_shares)
        return min(v if k < 0.35 else v + MANY, F(1))
    if k > 0.985:
        return r.choice([F(-1, 100), 1 + MANY])
    return r.choice([usual, F(0), F(1, 2), F(1, 1000), F(1)])


def surface(r):
    return 'plane' if r.random() < 0.005 else r.choice(['steps'] * 5 + ['degrees'])


def bad_corner(r):
    """A polygon with a corner that refuses the run, or that is just within range."""
    p = r.choice([(F(1), F(90) + MANY), (F(-180) - MANY, F(1)), (None, F(1)), (F(1), None), (F(180), F(-90))])
    return [[[(F(0), F(0)), p, (F(1), F(1))]]]


def keyed(r, W, at, keys):
    layer = [(put(s, at), r.choice(keys)) for s in layer_shapes(r, W)]
    if r.random() < 0.03:
        layer.append((bad_corner(r), 1))
    if r.random() < 0.02:
        layer.append(([], r.choice([-1, 10**9 + 1])))
    if r.random() < 0.02:
        layer.append(([], 10**9))
    return layer


def shares_met(W, layer):
    """Exact shares for a limit. Nothing if this input is refused."""
    try:
        A = overlaps.check_W(W, 'steps')[1]
        met, C, _ = overlaps.measure(W, overlaps.check_layer(layer), 'steps')
        return [v / A for v in met.values()], C / A
    except overlaps.Refused:
        return [], F(0)


# ------------------------------------------------------------- one case of each kind

def start(r):
    at, flat = place(r), shapes_of(r)
    return at, flat[0], [put(W, at) for W in flat]


def case_shares(r):
    at, W, shapes = start(r)
    return spoiled(r, shapes), dict(layer=keyed(r, W, at, [0, 1, 1, 2, 3, 40]), surface=surface(r))


def case_largest(r):
    at, W, shapes = start(r)
    layer = keyed(r, W, at, [0, 1, 2, 3, 4])
    found, _ = shares_met(shapes[0], layer)
    return spoiled(r, shapes), dict(layer=layer, enough=limit(r, found and [max(found)], F(0)), surface=surface(r))


def case_list(r):
    at, W, shapes = start(r)
    layer = keyed(r, W, at, [0, 1, 2, 3, 4])
    return spoiled(r, shapes), dict(layer=layer, least=limit(r, shares_met(shapes[0], layer)[0], F(1, 1000)),
                                    surface=surface(r))


def case_yield(r):
    at, W, shapes = start(r)
    polygons = [(put(s, at), r.choice([None, None, 0, 100, 300, 1600, 10_000])) for s in layer_shapes(r, W)]
    if r.random() < 0.02:
        polygons.append(([], r.choice([-1, 10_001])))
    if r.random() < 0.02:
        polygons.append((bad_corner(r), None))
    _, C = shares_met(shapes[0], [(s, i) for i, (s, y) in enumerate(polygons, 1) if y is not None])
    return spoiled(r, shapes), dict(polygons=polygons, known=limit(r, C and [C], F(1, 2)), surface=surface(r))


def case_rocks(r):
    at, W, shapes = start(r)
    return spoiled(r, shapes), dict(layer=keyed(r, W, at, r.choice([[0, 2, 14], [2, 2, 14], [2, 3, 5, 14], [0]])),
                                    alluvium=14, by=r.choice(['rock', 'polygon']), surface=surface(r))


def case_extraction(r):
    at, W, shapes = start(r)
    polygons = [(put(s, at), r.choice(['Safe', 'Critical', 'Over Exploited', None, ' ']), {'stage': r.randint(0, 200)})
                for s in layer_shapes(r, W)]
    found, _ = shares_met(shapes[0], [(p[0], i) for i, p in enumerate(polygons, 1)])
    if r.random() < 0.02:
        polygons.append((bad_corner(r), 'Safe', {}))
    return spoiled(r, shapes), dict(polygons=polygons, enough=limit(r, found and [max(found)], F(0)), surface=surface(r))


def case_tehsil(r):
    """Several watersheds as one shape."""
    at, W, shapes = start(r)
    sheds = shapes + [put(shape(r), at) for _ in range(r.randint(0, 2))]
    return [overlaps.as_one_shape(sheds)], dict(layer=keyed(r, W, at, [0, 4, 4, 13]), surface=surface(r))


def case_zone(r):
    at, W, shapes = start(r)
    return spoiled(r, shapes), dict(layer=keyed(r, W, at, [0, 4, 4, 13]), surface=surface(r))


def case_villages(r):
    at, W, shapes = start(r)
    return spoiled(r, shapes), dict(layer=keyed(r, W, at, [0, 621738, 621739, 7]), surface=surface(r))


def grid_of(r, at):
    """A grid with its lines on the lattice, between its lines, or at any place."""
    (x0, y0), step = at
    size = r.choice([1, 2, 4, 4, F(5, 2), F(7, 3)])
    shift = r.choice([0, 0, 0, 0, 1, F(1, 3), -2 if x0 > -180 else 0, 0, 9])
    rows, columns = r.randint(1, 4), r.randint(1, 4)
    dx, dy = step * size, step * size * r.choice([1, 1, F(1, 2)])
    return [x0 + shift * step, min(y0 + rows * dy + r.choice([0, 0, 1]) * step, F(60)), dx, dy], rows, columns


def spoil_grid(r, grid, maps):
    what = r.choice(['dx', 'dy', 'no pixel', 'no column', 'size', 'ragged', 'east', 'north', 'south', 'no map'])
    if what in ('dx', 'dy'):
        grid[2 if what == 'dx' else 3] = r.choice([F(0), F(-1, 1000)])
    elif what == 'east':
        grid[0] = 180 - len(maps[0][0]) * grid[2] + MANY
    elif what == 'north':
        grid[1] = 60 + MANY
    elif what == 'south':
        grid[1] = -60 + len(maps[0]) * grid[3] - MANY
    elif what in ('no pixel', 'no column'):
        maps[:] = [[] if what == 'no pixel' else [[]] for _ in maps]
    elif what == 'size':
        maps[-1] = maps[-1] + maps[-1][:1]
        maps.insert(0, maps[-1][1:])
    elif what == 'ragged':
        maps[0] = maps[0] + [maps[0][0] + [1]]
    else:
        maps.clear()


def grid_case(r, value, count):
    at, W, shapes = start(r)
    grid, rows, columns = grid_of(r, at)
    maps = [[[value() for _ in range(columns)] for _ in range(rows)] for _ in range(count)]
    if r.random() < 0.1:                        # a farm of exactly one pixel
        shapes[0] = overlaps.pixel(grid, r.randrange(rows), r.randrange(columns))
    return shapes, grid, maps


def known_share(shapes, grid, values):
    a = overlaps.for_each(shapes[:1], overlaps.farm_mean, grid, values)
    if isinstance(a, dict) or 'refused' in a[0]:
        return []
    return [min(a[0]['exact']['known share'], F(1))]


def case_mean(r):
    values = r.choice([[None, -1, 2], [0, 1, 2, 3], [0], [None, F(5, 2), F(1, 3), 0, 7, F(-1, 9)]])
    shapes, grid, maps = grid_case(r, lambda: r.choice(values), 1)
    enough = limit(r, known_share(shapes, grid, maps[0]), F(1, 2))
    if r.random() < 0.08:
        spoil_grid(r, grid, maps)
        maps = maps[:1] or [[]]
    return spoiled(r, shapes), dict(grid=grid, values=maps[0], enough=enough, surface=surface(r))


def case_intensity(r):
    codes = r.choice([[8, 9, 10, 11, 6, 0], [1, 5, 7, 12, 13], [0, 14, 255, -1, 6, 8], [11], [0, None, 14], [8, 10, 11, 6], [0, 6, 6, 9, 11]])
    shapes, grid, maps = grid_case(r, lambda: r.choice(codes), r.choice([1, 2, 3]))
    codes_0 = [[1 if v in range(1, 14) else None for v in row] for row in maps[0]]
    enough = limit(r, known_share(shapes, grid, codes_0), F(0))
    if r.random() < 0.08:
        spoil_grid(r, grid, maps)
    return spoiled(r, shapes), dict(grid=grid, maps=maps, gap=r.choice(['known', 'zero']), enough=enough,
                                    surface=surface(r))


def in_tehsil(W, layer, surface):
    return overlaps.zones_of_tehsil([W], layer, surface=surface)


KINDS = [('shares', case_shares, overlaps.shares_of_layer), ('largest', case_largest, overlaps.largest),
         ('list', case_list, overlaps.listed), ('yield', case_yield, overlaps.specific_yield),
         ('rocks', case_rocks, overlaps.rocks), ('extraction', case_extraction, overlaps.extraction_stage),
         ('zones of a tehsil', case_tehsil, in_tehsil), ('zone of an area', case_zone, overlaps.zone_of_area),
         ('mean', case_mean, overlaps.farm_mean), ('intensity', case_intensity, overlaps.farm_intensity),
         ('villages', case_villages, overlaps.villages_of)]


def check_facts(kind, shapes, case, answers):
    """What the rule says has to hold of every answer."""
    if kind != 'shares' or isinstance(answers, dict):
        return
    for a in answers:
        if 'refused' not in a:
            e = a['exact']
            assert all(0 < v <= e['A'] for v in e['I']) and 0 <= e['C'] <= e['A'] and e['D'] >= 0
            assert sum(e['I']) == e['C'] + e['D']


def cases(seed, count, counted):
    """Gives (kind, shapes, arguments, answers), the same ones for the same seed. Only the
    work for the answers is added to `counted`."""
    r = random.Random(seed)
    for _ in range(count):
        for kind, make, function in KINDS:
            shapes, case = make(r)
            overlaps.seen.clear()
            answers = overlaps.for_each(shapes, function, **case)
            counted.update(overlaps.seen)
            check_facts(kind, shapes, case, answers)
            yield kind, shapes, case, answers


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    status, branches = Counter(), Counter()
    for kind, shapes, case, answers in cases(seed, count, branches):
        if out:
            out.write(json.dumps({'kind': kind, 'shapes': shapes, 'case': case, 'answers': answers}, default=str) + '\n')
        for a in [answers] if isinstance(answers, dict) else answers:
            status[f"refused, {a['refused']}: {a['why']}" if 'refused' in a else f'answered: {kind}'] += 1
    if out:
        out.close()
    source = Path(overlaps.__file__).read_text()
    names = re.findall(r"'((?:nearest|point|edges|strips|layer|largest|list|yield|rocks|extraction|pixels|mean|intensity|villages): [^'{]+)'", source)
    names += ['rocks: Alluvium', 'rocks: Hard-Rock', 'rocks: No Data']
    print('Branches')
    for name in dict.fromkeys(names):
        print(f'{branches[name]:9}  {name}')
    print('Answers')
    for why in re.findall(r"'(?:run|shape)',\s*'([^']+)'\)", source):
        if not any(s.endswith(': ' + why) for s in status):
            status[f'refused: {why}'] = 0
    for name in sorted(status):
        print(f'{status[name]:9}  {name}')


if __name__ == '__main__':
    main()
