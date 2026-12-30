"""Published outlines, and the same with corners moved, through the program repaired_outlines and through shapely.

real_outlines.py ROOT FOLDER [MOVES [SEED]]    ROOT has native/build with the published layers, FOLDER the program. Needs shapely. MOVES outlines are made of each published one.

Areas are compared exactly: the corners that shapely gives are 64-bit numbers, and their exact values are taken.
"""
import collections
import json
import pathlib
import random
import subprocess
import sys
import tempfile
from fractions import Fraction

import shapely
from shapely.geometry import MultiPolygon, Polygon, mapping, shape

UNIT = 2**49  # so that each 64-bit number of a published corner is a whole number, and both programs get the same outline
LAYERS = {
    'watersheds': 'native/build/india/watersheds.json',
    'water bodies': 'native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json',
    'panchayats': 'native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json',
    'district': 'native/build/pipelines/D/district.geojson',
}
FILLS = 'odd', 'round', 'side'
SMALL = Fraction(1, 10**9)


def whole(v):
    assert v.denominator == 1
    return int(v)


def outline(g):
    """In units, exactly. The last corner of a ring in a file is the first one again."""
    def ring(line):
        its = []
        for p in list(line.coords)[:-1]:
            its.append(tuple(whole(Fraction(v) * UNIT) for v in p[:2]))
        return its
    return [[ring(p.exterior), *map(ring, p.interiors)] for p in polygons(g)]


def polygons(g):
    if g.geom_type == 'Polygon':
        return [] if g.is_empty else [g]
    return [p for q in getattr(g, 'geoms', ()) for p in polygons(q)]


def in_shapely(o):
    its = [Polygon([(x / UNIT, y / UNIT) for x, y in p[0]], [[(x / UNIT, y / UNIT) for x, y in h] for h in p[1:]]) for p in o]
    return its[0] if len(its) == 1 else MultiPolygon(its)


def twice(ring):
    return sum(a[0] * b[1] - b[0] * a[1] for a, b in zip(ring, ring[1:] + ring[:1]))


def area(g):
    """In degree², from the exact values of the corners."""
    total = Fraction(0)
    for p in polygons(g):
        for i, line in enumerate([p.exterior, *p.interiors]):
            total += abs(twice([(Fraction(x), Fraction(y)) for x, y, *_ in list(line.coords)[:-1]])) * (-1 if i else 1)
    return total / 2


def ask(folder, outlines):
    lines = []
    for fill in range(3):
        for i in range(0, len(outlines), 100):
            its = outlines[i:i + 100]
            v = [6, fill, len(its)]
            for o in its:
                v.append(len(o))
                for p in o:
                    v.append(len(p))
                    for r in p:
                        v += [len(r), *(c for q in r for c in q)]
            lines.append(' '.join(map(str, v)))
    with tempfile.TemporaryDirectory() as t:
        pathlib.Path(t, 'in').write_text('\n'.join(lines) + '\n')
        subprocess.run([f'{folder}/repaired_outlines', f'{t}/in', f'{t}/out'], check=True, stdout=subprocess.DEVNULL)
        replies = pathlib.Path(t, 'out').read_text().splitlines()
    every = []
    for line in replies:
        v = iter(map(int, line.split()))
        assert next(v) == 0, line
        for reason in v:
            every.append((reason, [[[(Fraction(next(v), next(v)), Fraction(next(v), next(v))) for _ in range(next(v))] for _ in range(next(v))] for _ in range(next(v))]))
    n = len(outlines)
    assert len(every) == 3 * n
    return [{f: every[n * k + i] for k, f in enumerate(FILLS)} for i in range(n)]


def moved(r, o):
    """One outline with corners moved, and how."""
    o = [[list(ring) for ring in p] for p in o]
    ring = r.choice(r.choice(o)) if r.random() < .5 else max((ring for p in o for ring in p), key=len)
    n = len(ring)
    xs, ys = [p[0] for p in ring], [p[1] for p in ring]
    wide, high = max(xs) - min(xs), max(ys) - min(ys)
    how = r.choice(['two corners exchanged', 'a corner on another', 'corners moved', 'a corner on another side', 'a piece run twice', 'a corner all but on another'])
    i, j = r.sample(range(n), 2)
    if how == 'two corners exchanged':
        ring[i], ring[j] = ring[j], ring[i]
    elif how == 'a corner on another':
        ring[i] = ring[j]
    elif how == 'corners moved':
        for k in r.sample(range(n), min(n, r.randint(1, 4))):
            ring[k] = ring[k][0] + r.randint(-wide, wide) // 4, ring[k][1] + r.randint(-high, high) // 4
    elif how == 'a corner on another side':
        a, b = ring[j], ring[(j + 1) % n]
        ring[i] = (a[0] + b[0]) // 2, (a[1] + b[1]) // 2
    elif how == 'a piece run twice':
        i, j = sorted((i, j))
        j = min(j, i + 12)
        ring[j:j] = ring[i:j]
    else:
        ring[i] = ring[j][0] + 8 * r.randint(-3, 3), ring[j][1] + 8 * r.randint(-3, 3)
    # corners that are 64-bit numbers
    return how, [[[(whole(Fraction(x / UNIT) * UNIT), whole(Fraction(y / UNIT) * UNIT)) for x, y in ring] for ring in p] for p in o]


def main(root, folder, moves=0, seed=1):
    r = random.Random(f'real {seed}')
    given, known = [], set()
    for name, path in LAYERS.items():
        for f in json.loads(pathlib.Path(root, path).read_text())['features']:
            g = shapely.force_2d(shape(f['geometry']))
            if g.wkb not in known:
                known.add(g.wkb)
                given.append((name, outline(g), g))
    for name, o, g in given:
        assert g.equals_exact(in_shapely(o), 0) or g.geom_type == 'MultiPolygon' and len(o) == 1 and g.geoms[0].equals_exact(in_shapely(o), 0), name
    asked = [(name, o) for name, o, _ in given] + [(how, m) for _ in range(moves) for _, o, _ in given if max(len(ring) for p in o for ring in p) > 3 and all(len(ring) > 1 for p in o for ring in p) for how, m in [moved(r, o)]]
    count = collections.defaultdict(collections.Counter)
    largest = collections.defaultdict(Fraction)
    for start in range(0, len(asked), 2000):
        some = asked[start:start + 2000]
        for (name, o), got in zip(some, ask(folder, [o for _, o in some])):
            c = count[name]
            g = in_shapely(o)
            valid = g.is_valid
            c['outlines'] += 1
            c['valid for shapely'] += valid
            sums = {}
            for fill, (reason, parts) in got.items():
                c[f'reason {reason}, {fill}'] += 1
                sums[fill] = sum((abs(twice(ring)) * (-1 if i else 1) for p in parts for i, ring in enumerate(p)), Fraction(0)) / 2 / UNIT**2
                # as 64-bit numbers
                its = [Polygon([(float(x / UNIT), float(y / UNIT)) for x, y in p[0]], [[(float(x / UNIT), float(y / UNIT)) for x, y in h] for h in p[1:]]) for p in parts]
                one = its[0] if len(its) == 1 else MultiPolygon(its)
                if not one.is_valid:
                    c[f'not valid when its corners are 64-bit numbers, {fill}'] += 1
                    again = one.buffer(0)
                    largest[name, 'land lost when that is repaired by buffer(0)'] = max(largest[name, 'land lost when that is repaired by buffer(0)'], abs(area(again) - sums[fill]) / (sums[fill] or 1))
            exact = abs(area(g))
            if valid:
                for fill in FILLS:
                    c['valid, and another area'] += abs(sums[fill] - exact) > SMALL * exact
                    c['valid, and another number of parts'] += len(got[fill][1]) != len(polygons(g))
                c['valid, and fewer corners: those in the middle of a side'] += sum(len(ring) for p in got['odd'][1] for ring in p) < sum(len(ring) for p in o for ring in p)
                continue
            c['not valid'] += 1
            c['not valid: odd and side have other areas'] += sums['odd'] != sums['side']
            for way, h in (('buffer(0)', g.buffer(0)), ('make_valid', shapely.make_valid(g))):
                a = area(h)
                c[f'{way}: nothing is left'] += a == 0
                c[f'{way}: with lines or points beside the polygons'] += any(q.geom_type not in ('Polygon', 'MultiPolygon') for q in getattr(h, 'geoms', [h]))
                for fill in FILLS:
                    off = abs(a - sums[fill]) > SMALL * max(a, sums[fill])
                    c[f'{way}: another area than {fill}'] += off
                    c[f'{way}: the area of {fill} and another number of parts'] += not off and len(polygons(h)) != len(got[fill][1])
                    if off:
                        largest[name, f'{way} and {fill}, share of the larger'] = max(largest[name, f'{way} and {fill}, share of the larger'], abs(a - sums[fill]) / max(a, sums[fill]))
                    if off and (way, fill) == ('buffer(0)', 'side'):
                        print('LOOK', name, way, fill, float(a), float(sums[fill]), 'parts', len(polygons(h)), len(got[fill][1]), 'corners', sum(len(ring) for p in o for ring in p), flush=True)
                        LOOK.append((name, o))
                    if any(reason == 3 for reason, _ in got.values()):
                        print('REASON 3', o)
    for name, c in count.items():
        print(name)
        for k, v in c.items():
            v and print('   ', k, v)
        for (n, k), v in largest.items():
            n == name and v and print('   ', k, f'{float(v):.3g}')


LOOK = []
if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], *map(int, sys.argv[3:]))
    if LOOK:
        pathlib.Path('look.json').write_text(json.dumps(LOOK))
