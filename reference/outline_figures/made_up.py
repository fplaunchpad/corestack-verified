"""Made-up questions for the two figures of outlines, each with an answer from a second way that takes nothing from outline_figures.py.

made_up.py [SEED [COUNT [KIND]]] [--write]. Without KIND, COUNT questions of each of the two kinds. It ends with an error when
the two ways differ or a case of the lists comes too seldom. With --write it prints one line of JSON for each question and its answer.
KIND `large` asks for the largest sizes. The geometry of the second way and the shapes are those of ../shape_chains/made_up.py.
"""
import importlib.util
import json
import os
import random
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product

spec = importlib.util.spec_from_file_location('shape_questions', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shape_chains', 'made_up.py'))
second = importlib.util.module_from_spec(spec)
spec.loader.exec_module(second)
D, half_up, laid, rect, turned = second.D, second.half_up, second.laid, second.rect, second.turned
A14 = 10**14
NAMES = {(0, 1): 1, (1, 1): 2, (1, 0): 3, (1, -1): 4, (0, -1): 5, (-1, -1): 6, (-1, 0): 7, (-1, 1): 8}


# ================================================ the second way

def order(a, b):
    return (a > b) - (a < b)


def expected_sides(q):
    region = [part for outline in q['watersheds'] for part in outline]
    c = second.exact_centre(region)
    result = []
    for place in q['places']:
        if c is None:
            result.append([None, 5])
        elif place is None:
            result.append([None, 4])
        else:
            way = order(place[0], c[0]), order(place[1], c[1])
            result.append([0 if way == (0, 0) or q['axis'] == 'centre' and 0 in way else NAMES[way], 0])
    return {'sides': result, 'centre': c and [half_up(v / 10**6) for v in c]}, {'centre': c, 'region': region}


def pi_100():
    """By the formula of Machin, with 110 digits."""
    with localcontext() as context:
        context.prec = 120
        return 4 * sum(w * sum((-1)**i / ((2 * i + 1) * Decimal(n)**(2 * i + 1)) for i in range(90)) for w, n in ((4, 5), (-1, 239)))


PI = pi_100()


def whole_k(p, a):
    """The perimeter over that of the circle with the same area, in hundredths, nearest. p in thousandths of a mm, a in cm² and above 0."""
    with localcontext() as context:
        context.prec = 110
        circle = 2 * (PI * a * 100).sqrt() * 1_000
        return int(100 * Decimal(p) / circle + Decimal('0.5'))


def perimeter_of(outline, kx, ky):
    with localcontext() as context:
        context.prec = 60
        return sum(second.rounded_length(b[0] - a[0], b[1] - a[1], kx, ky) for a, b in second.sides_of(outline))


def expected_compactness(q):
    centre, kx, ky = second.with_scales(q['outline'])
    p = perimeter_of(q['outline'], kx, ky)
    drawn = second.ground(q['outline'])
    a = q['stored'] if q['area'] == 'stored' else half_up(drawn)
    figure = [None, 4] if a is None else [None, 5] if a == 0 else [whole_k(p, a), 0]
    return {'compactness': figure, 'perimeter': half_up(Fraction(p, 1_000)), 'area': a, 'centre': centre, 'kx': kx, 'ky': ky}, {'p': p, 'drawn': drawn}


# ================================================ what is asked

def with_equal_corners(r, outline):
    """A corner once more behind itself, or a ring of a few equal corners, in one part."""
    its = json.loads(json.dumps(outline))
    rings = [ring for part in its for ring in part if ring]
    if rings:
        ring = r.choice(rings)
        i = r.randrange(len(ring))
        if r.random() < .6:
            ring[i:i] = [[*ring[i]]] * r.choice([1, 2])
        else:
            r.choice(its).append([[*ring[i]]] * r.choice([2, 3, 4]))
    return its


def large_outline(r):
    """Two degrees wide and high, or a little less."""
    w, s = r.choice([77, 80]) * D, r.choice([0, -1, 13, 25, 34]) * D
    x, y = (2 * D - r.choice([0, 1, r.randint(1, D // 50)]) for _ in (0, 1))
    outer = [[w, s], [w + x, s], [w + x, s + y], [w, s + y]]
    hole = [[w + D // 2, s + D // 2], [w + D, s + D // 2], [w + D, s + D]]
    return turned(r, [[outer] + ([hole] if r.random() < .4 else [])])


def make_sides(r, turn):
    names, outlines = set(), []
    way = r.random()
    if way < .02:
        outlines = [[]] * r.choice([1, 2, 3])
    elif way < .04:
        its = second.shape(r, 'rings that nearly cancel', 10**6)
        outlines = [laid(turned(r, its), (78 * D, 13 * D, 10**12, 10**12))]
    elif way < .1:
        outlines = [laid(turned(r, second.shape(r, name)), (78 * D, 13 * D, 10**12, 10**12)) for name in r.choices([*second.EMPTY], k=r.choice([1, 2, 3]))]
    elif way < .14:
        outlines = [large_outline(r)]
        if r.random() < .9:
            outlines.append(large_outline(r))
    else:
        unit = r.choice([10**12, 10**11, 3 * r.randint(1, 10**12), r.randint(1, 100), 10**6])
        frame = [r.choice([78 * D, r.randint(68 * D, 96 * D), -5 * unit]), r.choice([13 * D, r.randint(-59 * D, 50 * D), -4 * unit]), unit, r.choice([unit, 2 * unit])]
        if r.random() < .2:
            unit = 10**6
            frame[2:] = unit, unit
            frame[:2] = (v // 10**6 * 10**6 + 5 * 10**5 for v in frame[:2])
        for i in range(r.choice([1, 1, 2, 3, 4])):
            name, its = second.drawn_shape(r, turn // 2 + 7 * i, second.SHAPES, .3)
            names.add(name)
            outlines.append(laid(its, frame))
            frame[r.randrange(2)] += r.choice([8, 8, 8, 4, 0]) * unit
        if r.random() < .1:
            outlines.append(r.choice(outlines))
        if r.random() < .15:
            outlines.insert(0, [])
    if r.random() < .2:
        i = r.randrange(len(outlines))
        outlines[i] = with_equal_corners(r, outlines[i])
    region = [part for outline in outlines for part in outline]
    c = second.exact_centre(region)
    places = []
    for _ in range(r.choice([0, 1, 3, 6, 10, 10, 20])):
        kind = r.random()
        if kind < .1:
            places.append(None)
        elif c is None or kind < .2:
            places.append([r.randint(68 * D, 96 * D), r.randint(-60 * D, 60 * D)])
        else:
            place = []
            for v in c:
                low = v.numerator // v.denominator
                near = half_up(v / 10**6) * 10**6
                place.append(r.choice([low, low, low, low + 1, low - 1, near, near, (low + near) // 2, low + r.randint(-10**13, 10**13), low + 10**6]))
            places.append([max(-180 * D, min(180 * D, place[0])), max(-60 * D, min(60 * D, place[1]))])
    return {'axis': ('centre', 'single')[turn % 2], 'watersheds': outlines, 'places': places}, names - {second.MANY_PARTS}


def stored_at_limit(r, p):
    """The largest area with some k, or one more. None when it is out of range. In some questions the k is one whose limit is nearest to a whole area."""
    if r.random() < .7:
        with localcontext() as context:
            context.prec = 110
            whole = 100 * Decimal(p)**2 / (PI * 10**6)
            least = max(1, int((whole / A14).sqrt() / 2) + 2)
            limits = [whole / (2 * k - 1)**2 for k in range(least, least + 8_000)]
            limit = min((v for v in limits if v > 1), key=lambda v: abs(v - round(v)) / v, default=None)
            return limit and round(limit)
    for _ in range(20):
        k = r.choice([1, 1, 1, 1, r.randint(1, 400), r.randint(100, 200)])
        with localcontext() as context:
            context.prec = 110
            a = int(100 * Decimal(p)**2 / (PI * 10**6 * (2 * k - 1)**2)) + r.choice([0, 1])
        if 0 < a <= A14:
            return a


def drawn_at_limit(r):
    """A rectangle whose k changes when it is one unit wider."""
    x, y = r.randint(70 * D, 95 * D), r.randint(8 * D, 36 * D)
    height = r.choice([10**12, r.randint(10**9, 10**13)])

    def k_of(width):
        outline = [[[[x, y], [x + width, y], [x + width, y + height], [x, y + height]]]]
        _, kx, ky = second.with_scales(outline)
        return whole_k(perimeter_of(outline, kx, ky), half_up(second.ground(outline))), outline
    low, high = 2 * height, 2 * height + height // 4
    start = k_of(low)[0]
    while high - low > 1:
        m = (low + high) // 2
        low, high = (m, high) if k_of(m)[0] == start else (low, m)
    return k_of(r.choice([low, high]))[1]


def half_perimeter(r):
    """A rectangle with a perimeter of a whole number of mm and a half."""
    for _ in range(4_000):
        x, y, w, h = 78 * D, 13 * D, r.randint(10**6, 10**9), r.randint(10**6, 10**9)
        outline = [[[[x, y], [x + w, y], [x + w, y + h], [x, y + h]]]]
        _, kx, ky = second.with_scales(outline)
        if perimeter_of(outline, kx, ky) % 1_000 == 500:
            return outline


def make_compactness(r, turn):
    names, way = set(), r.random()
    if way < .1:
        outline = drawn_at_limit(r)
        names.add('a drawn area beside the limit between two k')
    elif way < .16:
        outline = large_outline(r)
    elif way < .2:
        outline = half_perimeter(r) or [[rect(78 * D, 13 * D, 79 * D, 14 * D)]]
    elif way < .36:
        # a drawn area of some cm² or of none
        x, y, u = r.randint(70 * D, 95 * D), r.randint(8 * D, 36 * D), r.choice([1, r.randint(1, 1_000), r.randint(10**5, 10**7), r.randint(10**6, 2 * 10**7), r.randint(10**7, 4 * 10**7)])
        name, its = second.drawn_shape(r, turn, second.WITH_CENTRE, .1)
        outline = laid(its, (x, y, u, u))
        names.add(name)
        if not second.with_scales(outline):
            outline = laid([[rect(0, 0, 2, 3)]], (x, y, u, u))
            names = set()
    else:
        names, outline, _ = second.outline_with_centre(r, turn, r.choice([10**12, 10**11, 2 * r.randint(10**9, 10**12)]))
    if r.random() < .25:
        other = with_equal_corners(r, outline)
        outline = other if second.with_scales(other) else outline
    if r.random() < .15:
        ring = r.choice(outline)[0]
        if ring:
            outline = [*outline, [r.choice([[[*ring[0]]], [[*ring[0]], [ring[0][0] + 5 * 10**8, ring[0][1]]], []])]]
        outline = outline if second.with_scales(outline) else outline[:-1]
    area = 'drawn' if 'a drawn area beside the limit between two k' in names and r.random() < .9 else ('stored', 'drawn')[turn % 2]
    _, kx, ky = second.with_scales(outline)
    p = perimeter_of(outline, kx, ky)
    stored = r.choice([None, 0, 1, A14, r.randint(1, 10**12), r.randint(10**9, A14)] + ([stored_at_limit(r, p)] * 14 if p else [1]))
    return {'area': area, 'outline': outline, 'stored': stored}, names - {second.MANY_PARTS}


# ================================================ what is reached

def flags(tags, *pairs):
    tags |= {name for name, holds in pairs if holds}


def look_rings(tags, outline):
    rings = [ring for part in outline for ring in part]
    second.look_outlines(tags, [outline])
    flags(tags, ('a ring of one corner', any(len(ring) == 1 for ring in rings)), ('a ring of two corners', any(len(ring) == 2 for ring in rings)), ('a ring without a corner', any(not ring for ring in rings)),
          ('equal corners that follow each other', any(a == b for ring in rings if len(ring) > 1 for a, b in second.sides(ring))), ('a ring of equal corners alone', any(len(ring) > 1 and all(corner == ring[0] for corner in ring) for ring in rings)))


RINGS = [*second.PARTS, 'six parts', 'a ring of 25 to 200 corners', 'a ring of one corner', 'a ring of two corners', 'a ring without a corner', 'equal corners that follow each other', 'a ring of equal corners alone']


def look_sides(tags, q, found, seen):
    axis, c, region = q['axis'], seen['centre'], seen['region']
    look_rings(tags, region)
    flags(tags, ('a region of two watersheds or more', len(q['watersheds']) > 1), ('no place', not q['places']), ('a watershed with an empty outline, and a centre', c and [] in q['watersheds']), ('only empty outlines', not region),
          ('no centre, and a place', c is None and any(q['places'])), ('no centre, and a place that is `M`', c is None and None in q['places']))
    if c is None:
        return
    xs, ys = ([corner[i] for part in region for ring in part for corner in ring] for i in (0, 1))
    nano = [v * 10**6 for v in found['centre']]
    middles = [second.exact_centre(outline) for outline in q['watersheds']]
    first = middles[0]
    flags(tags, ('a centre of thirds', any(v.denominator % 3 == 0 for v in c)), ('a centre of whole units', all(v.denominator == 1 for v in c)), ('the centre is no position', abs(c[0]) > 180 * D or abs(c[1]) > 60 * D),
          ('a region of more than two degrees', max(xs) - min(xs) > 2 * D or max(ys) - min(ys) > 2 * D), ('a centre is an exact half of 10^-9 degree', any((2 * v / 10**6).denominator == 1 and (v / 10**6).denominator == 2 for v in c)))
    if len(region) > 1 and sum(len(ring) for part in region for ring in part) < 100:
        flags(tags, ('land that counts twice in the centre', 2 * second.area_by_border([region], False) < second.fan(region)[0]))
    for place, (side, _) in zip(q['places'], found['sides']):
        if place is None:
            tags.add('a place that is `M`, and a centre')
            continue
        tags.add(f'side {side}, `{axis}`')
        x, y = place
        dx, dy = x - c[0], y - c[1]
        flags(tags, (f'exactly on the latitude, `{axis}`', dy == 0 and dx != 0), (f'exactly on the longitude, `{axis}`', dx == 0 and dy != 0), (f'exactly on the centre, `{axis}`', dx == dy == 0),
              ('one unit beside the latitude', abs(dy) == 1), ('one unit beside the longitude', abs(dx) == 1), ('less than one unit beside the latitude', 0 < abs(dy) < 1), ('less than one unit beside the longitude', 0 < abs(dx) < 1),
              ('the rounded centre would give another side', any(order(v, exact) != order(v, rounded) for v, exact, rounded in zip(place, c, nano))),
              ('the centre of the first watershed would give another side', first and any(order(v, a) != order(v, b) for v, a, b in zip(place, c, first))))


SIDES_CASES = RINGS + [f'side {i}, `centre`' for i in (0, 2, 4, 6, 8)] + [f'side {i}, `single`' for i in range(9)] + [f'exactly on the {name}, `{axis}`' for name in ('latitude', 'longitude', 'centre') for axis in ('centre', 'single')] + \
    ['one unit beside the latitude', 'one unit beside the longitude', 'less than one unit beside the latitude', 'less than one unit beside the longitude', 'the rounded centre would give another side', 'the centre of the first watershed would give another side',
     'a centre of thirds', 'a centre of whole units', 'a centre is an exact half of 10^-9 degree', 'the centre is no position', 'a region of more than two degrees', 'land that counts twice in the centre', 'a region of two watersheds or more', 'a watershed with an empty outline, and a centre', 'only empty outlines', 'no centre, and a place', 'no centre, and a place that is `M`',
     'a place that is `M`, and a centre', 'no place', *second.SHAPES]


def look_compactness(tags, q, found, seen):
    (k, reason), stored, drawn, p = found['compactness'], q['stored'], seen['drawn'], seen['p']
    look_rings(tags, q['outline'])
    whole = half_up(drawn)
    xs, ys = ([corner[i] for part in q['outline'] for ring in part for corner in ring] for i in (0, 1))
    flags(tags, (f"`{q['area']}`", True), (f"no answer, `{q['area']}`", reason == 5), ('blank', reason == 4), ('k is 0', k == 0), ('k is 1', k == 1), ('k is 1,000 or more', k and k >= 1_000),
          ('a perimeter of 0', p == 0), ('a perimeter of a half mm', p % 1_000 == 500), ('a drawn area that is rounded to 0', q['area'] == 'drawn' and whole == 0 and drawn > 0), ('a drawn area of 1 to 9 cm²', q['area'] == 'drawn' and 0 < whole < 10),
          ('a drawn area above 10^14', q['area'] == 'drawn' and whole > A14), ('nearly or exactly two degrees wide and high', max(xs) - min(xs) > D * 19 // 10 and max(ys) - min(ys) > D * 19 // 10),
          *((f"a stored area {name}, `{q['area']}`", holds) for name, holds in (('of 0', stored == 0), ('of 1', stored == 1), ('that is `M`', stored is None), ('of 10^14', stored == A14))),
          ('stored and drawn area give another k', stored and whole and whole_k(p, stored) != whole_k(p, whole)))
    if k and p and found['area'] > 1:
        with localcontext() as context:
            context.prec = 110
            limits = [100 * Decimal(p)**2 / (PI * 10**6 * (2 * n - 1)**2) for n in (k, k + 1)]
            flags(tags, ('a limit nearly on a whole area', any(v and abs(v - found['area']) < v / 10**15 for v in limits)))
    if k is not None:
        with localcontext() as context:
            context.prec = 110
            # the k of an area one cm² larger or smaller
            sides = {whole_k(p, found['area'] + s) for s in (-1, 1) if found['area'] + s}
        flags(tags, (f"one cm² changes k, `{q['area']}`", sides != {k}), ('one cm² changes k from 1 to 0 or back', {0, 1} <= sides | {k} and p and stored != 1))


COMPACTNESS_CASES = RINGS + ['`stored`', '`drawn`', 'no answer, `stored`', 'no answer, `drawn`', 'blank', 'k is 0', 'k is 1', 'k is 1,000 or more', 'a limit nearly on a whole area', 'one cm² changes k, `stored`', 'one cm² changes k, `drawn`', 'one cm² changes k from 1 to 0 or back', 'a drawn area beside the limit between two k',
                             'a perimeter of 0', 'a perimeter of a half mm', 'a drawn area that is rounded to 0', 'a drawn area of 1 to 9 cm²', 'a drawn area above 10^14', 'nearly or exactly two degrees wide and high', 'stored and drawn area give another k'] + \
    [f'a stored area {name}, `{area}`' for name in ('of 0', 'of 1', 'that is `M`', 'of 10^14') for area in ('stored', 'drawn')] + ['the scales are others at the exact centre', 'two degrees wide and high', *second.WITH_CENTRE]

# ================================================ what is refused

def no_area(r, q):
    q.update(area='stored', stored=None, outline=[])


FAULTS = {
    'sides': {'Argument': [second.word('axis')], 'Size': [('region', 'a region without a watershed', second.put('watersheds', []))],
              'Range': second.corner_out('a watershed', lambda q: second.rings_of(q['watersheds'])) + second.position_out('a place', lambda q: [(q['places'], i) for i in range(len(q['places']))])},
    'compactness': {'Argument': [second.word('area')], 'Range': second.corner_out('the outline', lambda q: second.rings_of([q['outline']])) + [('stored area', f'a stored area is {v:,}', second.put('stored', v)) for v in (-1, A14 + 1)], 'Centre': second.CENTRES + [('no centre', 'no part, and the stored area is `M`', no_area)]},
}
MAKE = {'sides': make_sides, 'compactness': make_compactness}
EXPECTED = {'sides': expected_sides, 'compactness': expected_compactness}
LOOK = {'sides': look_sides, 'compactness': look_compactness}
CASES = {'sides': SIDES_CASES, 'compactness': COMPACTNESS_CASES}


def spoil(r, kind, turn, changes):
    """A small question with the changes, that of the outline first. None when a change finds no place."""
    for _ in range(80):
        q = json.loads(json.dumps(MAKE[kind](r, turn * 5 + r.randrange(1, 9))[0]))
        if len(json.dumps(q)) > 5_000:
            continue
        try:
            for _, change in sorted(changes, key=lambda each: ('Centre', 'Size', 'Range', 'Argument').index(each[0])):
                change(r, q)
            return q
        except IndexError:
            continue


def plans(kind):
    """The faults alone, 20 times each, and each two of different names that can meet, twice or more."""
    rows = [(refusal, f'{refusal}: {name}', [(refusal, change)]) for refusal, faults in FAULTS[kind].items() for _, name, change in faults for _ in range(20)]
    names = [*FAULTS[kind]]
    for i, one in enumerate(names):
        for other in names[i + 1:]:
            pairs = []
            for a, b in product(FAULTS[kind][one], FAULTS[kind][other]):
                if spoil(random.Random('a trial'), kind, 1, [(one, a[2]), (other, b[2])]):
                    pairs.append((one, f'{one} beside {other}', [(one, a[2]), (other, b[2])]))
            rows += (pairs * 28)[:max(28, len(pairs) * 2)]
    random.Random(kind).shuffle(rows)
    return rows


PLANS = {}


def made(seed, count, kind):
    """(question, cases, answer), all without outline_figures.py."""
    rows = PLANS.setdefault(kind, plans(kind))
    accepted = refused = 0
    for turn in range(count):
        r = random.Random(f'{seed} {kind} {turn}')
        if (turn + 1) * len(rows) // 2_000 > turn * len(rows) // 2_000:
            name, tag, changes = rows[refused % len(rows)]
            refused += 1
            yield {'question': kind, **spoil(r, kind, turn, changes)}, {tag}, {'refused': name}
            continue
        q, names = MAKE[kind](r, accepted)
        accepted += 1
        found, seen = EXPECTED[kind](q)
        tags = set(names)
        LOOK[kind](tags, q, found, seen)
        yield {'question': kind, **q}, tags, {'answer': found}


def large(seed):
    """(name, question, answer) for the largest sizes and the first that are refused. Most hold one list many times."""
    r = random.Random(f'large {seed}')
    million, bad = 10**6, [200 * D, 0]
    box = laid([[rect(0, 0, 8, 8)]], (78 * D, 13 * D, 10**12, 10**12))
    q = {'question': 'sides', 'axis': 'single', 'watersheds': [box], 'places': []}
    middle = [78 * D + 4 * 10**12, 13 * D + 4 * 10**12]
    centre = [v // 10**6 for v in middle]
    yield 'sides: 1,000,000 places', {**q, 'places': [None] * (million - 1) + [[middle[0], middle[1] + 1]]}, {'answer': {'sides': [[None, 4]] * (million - 1) + [[1, 0]], 'centre': centre}}
    yield 'sides: 1,000,001 places, and one is out of range', {**q, 'places': [None] * million + [bad]}, {'refused': 'Size'}
    yield 'sides: 1,000,000 watersheds', {**q, 'watersheds': [[]] * (million - 1) + [box], 'places': [middle]}, {'answer': {'sides': [[0, 0]], 'centre': centre}}
    yield 'sides: 1,000,001 watersheds, and a corner is out of range', {**q, 'watersheds': [[]] * million + [[[[bad]]]]}, {'refused': 'Size'}
    yield 'sides: 1,000,001 watersheds, and another word', {**q, 'axis': 'north', 'watersheds': [[]] * (million + 1)}, {'refused': 'Argument'}
    ring = [bad] * million
    yield 'sides: 100,000,101 things', {**q, 'watersheds': [[[ring] * 50], [[ring] * 50]]}, {'refused': 'Size'}
    yield 'compactness: 100,000,101 things', {'question': 'compactness', 'area': 'drawn', 'outline': [[ring] * 100], 'stored': -1}, {'refused': 'Size'}
    big = laid(turned(r, second.many_parts(r, 6, 200)), (78 * D, 13 * D, 2 * 10**11, 2 * 10**11))
    for q in ({'axis': 'single', 'watersheds': [big] * 20, 'places': [[78 * D + r.randint(0, 16 * 10**11), 13 * D + r.randint(0, 16 * 10**11)] for _ in range(1_000)]}, {'area': 'drawn', 'outline': big, 'stored': None}):
        kind = 'sides' if 'axis' in q else 'compactness'
        yield f'{kind}: six parts, each with a hole, and 200 corners in every ring', {'question': kind, **q}, {'answer': EXPECTED[kind](q)[0]}


def main():
    from outline_figures import answer
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    if arguments[2:3] == ['large']:
        for name, q, wanted in large(seed):
            if answer(q) != wanted:
                sys.exit(f'DIFFERS: {name}')
            print(f'agrees   {name}')
        return
    few = 0
    for kind in arguments[2:3] or [*MAKE]:
        reached, refused = Counter(), 0
        for q, tags, wanted in made(seed, count, kind):
            got = answer(q)
            if got != wanted:
                sys.exit(f'DIFFERS: {json.dumps(q)[:3000]}\noutline_figures.py {got}\nmade_up.py {wanted}')
            if write:
                print(json.dumps([q, got]))
            reached.update(tags)
            refused += 'refused' in got
        if write:
            continue
        print(f'\n{kind}: {count} questions, {refused} of them refused')
        cases = [*dict.fromkeys(CASES[kind] + [tag for _, tag, _ in sorted(PLANS[kind], key=lambda row: ('beside' in row[1], row[1]))])]
        for name in cases + sorted(set(reached) - set(cases)):
            low = name in cases and reached[name] * 2_000 < 20 * count
            few += low
            print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in cases else '  (not in the list)'))
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
