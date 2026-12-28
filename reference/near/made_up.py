"""Made-up inputs for near.py.

    python made_up.py SEED [COUNT] [FILE]

Makes COUNT cases (default 400) for each of the sections 3 to 9, prints how often each
branch and status is reached, and writes the cases with their answers to FILE, one JSON
object in a line. Fractions are written as texts such as 1/3. A name with count 0 was not
reached.
"""
import json
import random
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

import near

F = Fraction
UNIT = F(1, 10_000)       # the step of the lattice on which most corners lie


def lattice(r, n=8):
    return r.randint(0, n), r.randint(0, n)


def ring(r, n=8):
    """Corners on the lattice, so that shapes often share points: a box, a triangle, any
    corners (which may cross), a line or a figure of eight."""
    kind = r.choice(['box'] * 5 + ['triangle'] * 3 + ['any'] * 3 + ['line', 'eight', 'uneven'])
    (x, y), w, h = lattice(r, n), r.randint(1, n), r.randint(1, n)
    out = {'box': [(x, y), (x + w, y), (x + w, y + h), (x, y + h)],
           'triangle': [(x, y), (x + w, y), (x, y + h)],
           'any': [lattice(r, n) for _ in range(r.randint(3, 7))],
           'line': [(x, y), (x + w, y), (x + 2 * w, y)],
           'eight': [(x, y), (x + w, y + h), (x + w, y), (x, y + h)],
           'uneven': [(x, y), (x + 1, y + 1), (x + 1, y), (x, y + F(1001, 1000))]}[kind]
    if r.random() < 0.5:
        out.reverse()
    if r.random() < 0.1:
        out.append(out[0])
    return out


def holed(r, n=8):
    """A box with one or two holes, which may touch each other or the box."""
    part = [[(0, 0), (n, 0), (n, n), (0, n)]]
    for _ in range(r.choice([1, 1, 2])):
        x, y = r.randint(0, n - 2), r.randint(0, n - 2)
        w, h = r.randint(1, n - x), r.randint(1, n - y)
        part.append([(x, y), (x, y + h), (x + w, y + h), (x + w, y)])
    return part


def outline(r):
    """In lattice steps."""
    parts = []
    for _ in range(r.choice([1, 1, 1, 2, 3])):
        parts.append(holed(r) if r.random() < 0.35 else [ring(r)])
        if r.random() < 0.1:
            parts[-1].append(ring(r))
        if r.random() < 0.5:
            shift = r.randint(1, 12)
            parts[-1] = [[(x + shift, y) for x, y in g] for g in parts[-1]]
    return parts


def line(r):
    def p():
        if r.random() < 0.6:
            return lattice(r, 20)
        return F(r.randint(-40, 200), 10), F(r.randint(-40, 200), 10)
    return [[p() for _ in range(r.choice([1, 2, 2, 3, 5]))] for _ in range(r.choice([1, 1, 2]))]


def place(r):
    """Where the lattice lies, and how large its step is."""
    x, y = r.choice([(78, 13), (78, F(27, 2)), (0, 0), (F(r.randint(-1790, 1790), 10), F(r.randint(-590, 590), 10))] * 4
                    + [(-180, -60), (F(1799972, 10_000), F(599980, 10_000))])
    return F(x), F(y), r.choice([UNIT] * 8 + [F(1, 100), F(1, 3 * 10**5)])


def put(shape, at):
    """Lattice steps to degrees, in lists of any depth."""
    if isinstance(shape, tuple):
        return at[0] + shape[0] * at[2], at[1] + shape[1] * at[2]
    return [put(s, at) for s in shape]


def spoil(r, o):
    """An outline that has to be refused, or that is just wide enough."""
    what = r.choice(['no part', 'no ring', 'short', 'east', 'south', 'wide', '2 degrees'])
    square = [(F(10), F(10)), (F(12), F(10)), (F(12), F(12)), (F(10), F(12))]
    if what == 'no part':
        return []
    if what == 'no ring':
        return [*o, []]
    if what == 'short':
        return [*o[:-1], [*o[-1], o[-1][0][:2]]]
    if what == 'east':
        return [[[(F(180) + F(1, 10**9), F(1)), (F(179), F(1)), (F(179), F(2))]]]
    if what == 'south':
        return [[[(F(1), F(-60) - F(1, 10**9)), (F(1), F(-59)), (F(2), F(-59))]]]
    if what == 'wide':
        return [[square[:1] + [(F(12) + F(1, 10**9), F(10))] + square[2:]]]
    return [[square]]


def body(r, at):
    o = put(outline(r), at)
    return spoil(r, o) if r.random() < 0.06 else o


def bad_line(r, at):
    return r.choice([[], [[]], [[(F(181), F(0))]], [put([(1, 1)], at), []]])


def case_3(r):
    at = place(r)
    lines = [put(line(r), at) for _ in range(r.choice([0, 1, 1, 2]))]
    if r.random() < 0.04:
        lines.append(bad_line(r, at))
    return dict(body=body(r, at), lines=lines)


def case_4(r):
    at = place(r)
    b = body(r, at)
    D = r.choice([500, 500, 100, 50, 0, 1, 10_000, r.randint(0, 2000)])
    try:
        ky = near.flat_map(near.centre_of(b)[1])[1]
    except (near.Refused, IndexError):
        ky = 110_000_000
    top = max((p[1] for p in near.corners_of(b)), default=F(0))
    xs = [p[0] for p in near.corners_of(b)] or [F(0)]

    def feature(names):
        kind = r.choice(['line', 'line', 'outline'])
        if kind == 'line' and r.random() < 0.7 and top < 59:        # level, so many mm north
            mm = 1000 * D + r.choice([0, 0, 1, -1, r.randint(-1000 * D, 1000 * D)])
            y = top + F(max(mm, 0), ky)
            shape = [[(min(xs), y), (max(xs), y)]]
        elif kind == 'line':
            shape = put(line(r), at)
        else:
            far = r.choice([0, 0, 3, 9, 40])
            shape = put([[[(x + far, y) for x, y in g] for g in part] for part in outline(r)], at)
        f = {'kind': kind, 'shape': shape}
        for n in names:
            if r.random() < 0.6:
                f[n] = f'{n} {r.randint(1, 99)}'
        if r.random() < 0.02:
            f.update(kind='line', shape=bad_line(r, at))
        elif r.random() < 0.02:
            f.update(kind='outline', shape=spoil(r, put([[ring(r)]], at)))
        return f

    def features(kind):
        n = r.choice([None, 0, 1, 2, 3])
        out = None if n is None else [feature(near.FIELDS[kind]) for _ in range(n)]
        if out and r.random() < 0.2:                                # an equal one
            out.append({**out[0], 'name': 'the same again'})
        return out

    limit = r.choice([-1, 10_001]) if r.random() < 0.03 else D
    return dict(body=b, rivers=features('river'), canals=features('canal'), D=limit,
                partial=r.choice(['plain', 'unknown']), pick=r.choice(['nearest', 'first']),
                unnamed=r.choice(['accept', 'skip']))


def case_5(r):
    at = place(r)
    x0, y0, step = F(at[0]), min(at[1] + 20 * at[2], F(60)), at[2]
    grid = (x0, y0, step, step * r.choice([1, 1, F(1, 2)]))

    def layer(values):
        big = step * r.choice([1, 2, 3, 3, 3, F(29, 10)])
        shift = r.choice([0, 0, 0, F(1, 2), 1, F(-3, 2)]) * step
        nodata = r.choice([None, 255, -9999])
        rows, columns = r.choice([(0, 0), (1, 1), (3, 3), (5, 5), (5, 5), (12, 12)])
        return {'grid': (max(x0 + shift, F(-180)), y0, big, big), 'nodata': nodata,
                'values': [[nodata if nodata is not None and r.random() < 0.2 else r.choice(values)
                            for _ in range(columns)] for _ in range(rows)]}
    c = dict(order_map=layer([0, 1, 1, 2, 3, 5, 9, -1]), catchment_map=layer([0, 8, 9, 17, 18, 36, 144, 2304, -1]),
             pick=r.choice(['fine', 'coarse']), pixels=None, grid=grid, outline=None)
    if c['pick'] == 'fine' or r.random() < 0.6:
        r0, c0 = lattice(r)
        c['pixels'] = sorted({(r0 + r.randint(0, 3), c0 + r.randint(0, 3))
                              for _ in range(r.choice([1, 2, 5, 12]))})
    else:      # an outline over the maps, with corners that often lie on centres
        half = r.choice([F(1), F(1, 2)])
        flat = [[[(x * half, 20 - y * half) for x, y in g] for g in part] for part in outline(r)]
        c['outline'] = put(flat, (x0, y0 - 20 * step, step))
        if r.random() < 0.08:
            c['outline'] = spoil(r, c['outline'])
    if r.random() < 0.04:
        k = r.choice(['order_map', 'catchment_map'])
        g = list(c[k]['grid'])
        g[r.choice([2, 3])] = r.choice([F(0), F(-1)])
        c[k]['grid'] = tuple(g)
    return c


def shares(r, years):
    kind = r.choice(['zero', 'few', 'any', 'any', 'full'])

    def one():
        if r.random() < 0.1:
            return -1
        return {'zero': 0, 'few': r.choice([0, 0, 1, 100]), 'any': r.choice([0, 3000, r.randint(0, 10_000)]),
                'full': r.choice([10_000, 10_000, 9999])}[kind]
    lists = [[one() for _ in years] for _ in range(3)]
    if r.random() < 0.4:
        lists[2] = [0] * len(years)
        if r.random() < 0.4:
            lists[1] = [r.choice([0, -1]) for _ in years]
    if r.random() < 0.02 and years:
        lists[r.randint(0, 2)][0] = r.choice([-2, 10_001])
    if r.random() < 0.02:
        lists[r.randint(0, 2)].append(0)
    return [years, *lists]


def case_6(r):
    years = list(range(2017, 2017 + r.choice([0, 1, 3, 7, 9])))
    bodies = [shares(r, years[r.choice([0, 0, 0, 1]):]) for _ in range(r.choice([0, 1, 2, 4, 8]))]
    return dict(bodies=bodies, score=r.choice(['lead', 'sum']), layer=r.choice(['top', 'votes']))


def case_7(r):
    return dict(body=body(r, place(r)), parts=r.choice(['all', 'first']))


def case_8(r):
    at = place(r)
    rows, columns = r.randint(3, 9), r.randint(3, 9)
    if r.random() < 0.1:
        rows = columns = 1
    if r.random() < 0.03:
        rows, columns = r.choice([(0, 0), (2, 0)])
    n = r.choice([1, 2, 3])
    wet = r.choice([0, 0.05, 0.2, 0.6])
    grid = (at[0], at[1] + 9 * at[2] if at[1] < 59 else F(60), at[2], at[2] * r.choice([1, 1, 2]))
    maps = [[[r.choice([2, 3, 4]) if r.random() < wet else r.choice([0, 1, 5, 6, 13, 255])
              for _ in range(columns)] for _ in range(rows)] for _ in range(n)]
    # a centre, a corner, a side or any place, on the map or beside it
    u, v = [r.choice([F(r.randint(0, 7)), F(r.randint(0, 6)) + F(1, 2), F(r.randint(-300, 1200), 100)])
            for _ in range(2)]
    point = (grid[0] + u * grid[2], grid[1] - v * grid[3])
    D = r.choice([1500, 10_000, 0, 1, 20, 30, r.randint(0, 100)])
    need = r.randint(1, n)
    if r.random() < 0.1 and near.in_range(point):    # a centre that is exactly at the limit
        kx = near.flat_map(point[1])[0]
        D = r.choice([20, 100])
        grid = (point[0] + F(1000 * D + r.choice([0, 0, 1]), kx) - grid[2] / 2, point[1] + grid[3] / 2, *grid[2:])
        maps = [[[2 if c == rw == 0 else 6 for c in range(columns)] for rw in range(rows)] for _ in range(n)]
    c = dict(point=point, maps=maps, grid=grid, D=D, need=need)
    if r.random() < 0.12:
        what = r.choice(['point', 'D', 'no map', 'size', 'dx', 'need'])
        if what == 'point':
            c['point'] = r.choice([(F(-181), F(0)), (F(0), F(601, 10))])
        elif what == 'D':
            c['D'] = r.choice([-1, 10_001])
        elif what == 'no map':
            c['maps'] = []
        elif what == 'size':
            c['maps'] = maps + [maps[0] + [[2] * (columns + 1)]]
        elif what == 'dx':
            c['grid'] = (grid[0], grid[1], F(0), grid[3])
        elif what == 'need':
            c['need'] = r.choice([0, n + 1])
    return c


def case_9(r):
    at = place(r)
    sheds = [body(r, at) for _ in range(r.choice([0, 1, 2, 4]))]
    point = put(r.choice([lattice(r), lattice(r), (F(r.randint(-300, 1500), 100), F(r.randint(0, 800), 100))]), at)
    D = r.choice([1500, 100, 20, 0, 10_000])
    if r.random() < 0.15 and near.in_range(point):   # a box with its side at the limit
        kx = near.flat_map(point[1])[0]
        x = point[0] + F(1000 * D + r.choice([0, 1, F(1, 2), F(-1, 2)])) / kx
        if x < 179 and abs(point[1]) < 59:
            sheds.append([[[(x, point[1] - UNIT), (x + UNIT, point[1] - UNIT),
                            (x + UNIT, point[1] + UNIT), (x, point[1] + UNIT)]]])
    if r.random() < 0.05:
        if r.random() < 0.5:
            D = r.choice([-1, 10_001])
        else:
            point = (F(0), F(-601, 10))
    return dict(point=point, watersheds=sheds, D=D)


KINDS = [('section 3', case_3, near.on_drainage), ('section 4', case_4, near.river_or_canal),
         ('section 5', case_5, near.order_and_catchment), ('section 6', case_6, near.year_of_layer),
         ('section 7', case_7, near.farthest_corner), ('section 8', case_8, near.nearest_water),
         ('section 9', case_9, near.watersheds_near)]


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    r = random.Random(seed)
    for _ in range(count):
        for kind, make, answer in KINDS:
            c = make(r)
            yield kind, c, answer(**c)
            if kind == 'section 6':
                for b in c['bodies']:
                    one = dict(zip(('years', 'k', 'kr', 'krz'), b), score=c['score'])
                    yield 'section 6, a body', one, near.best_year(**one)


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    status, unsure = Counter(), 0
    for kind, case, answer in cases(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': answer}, default=str) + '\n')
        if isinstance(answer, dict) and 'refused' in answer:
            status[f"{kind}, refused: {answer['refused']}"] += 1
        else:
            status[kind + ', answered'] += 1
            if isinstance(answer, dict):
                unsure += answer.get('sure') is False
                for _, why in answer.get('refused watersheds', []):
                    status['section 9, one watershed: ' + why] += 1
    print('Branches')
    for name in dict.fromkeys(re.findall(r"note\('([^']+)'\)", Path(near.__file__).read_text())):
        print(f'{near.seen[name]:9}  {name}')
    print('Answers')
    for name in sorted(status):
        print(f'{status[name]:9}  {name}')
    print(f'kx or ky not sure: {unsure}')


if __name__ == '__main__':
    main()
