"""Made-up questions for together.py, and what they reach.

    python made_up_together.py [SEED [COUNT [KIND]]]
    python made_up_together.py SEED COUNT KIND --write
    python made_up_together.py --long

The kinds are `maps`, a series with class maps, and `ring_groups`, groups of rings. The first
form prints how often each case occurs, and ends with an error when one is too seldom. The
second prints one line of JSON for each question, with its answer. The third runs the few
questions of `long_questions`.

Each answer is worked out a second time by `second_maps` and `second_rings`, from the data and
without the code of sections 2 and 3, and a difference is an error. `questions(...,
check=False)` switches that off: the answers are then those of together.py as it is, right or
wrong, and the names of the cases still come from the second way.
"""
import json
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

import made_up as mu
import together

M = None
MILLION, NANO, TOP = 10**6, 10**9, 10**13
HALF = Fraction(1, 2)
EAST, NORTH = 180 * NANO, 60 * NANO

# The refusals in their order. Those of section 3 have a 3 where section 2 has the same name.
OF_GROUPS = ('Size', 'Weight', 'Class', 'Limits', 'Value', 'Least', 'Scale')
OF_RINGS = ('Size 3', 'Point', 'Degree', 'Ring', 'Position', 'Class 3', 'Height')
ORDER = {'maps': (*OF_GROUPS, 'Map', 'Unit'), 'ring_groups': (*OF_RINGS, *OF_GROUPS)}


def plain(name):
    return name.split()[0]


# ------------------------------------------------ the second way

def near(over, under):
    return (2 * over + under) // (2 * under)


def off(numbers, low, high):
    """Whether one of the lists has a number outside the range. A list that is there twice is read once."""
    return any(v is not None and (v < low or v > high) for one in {id(x): x for x in numbers}.values() for v in set(one))


def faults_of_groups(q, class_maps):
    """Every refusal of section 2 that holds, not the first alone."""
    n, images = len(q['weights']), q['images']
    lists = [g for g in q['groups'] if g != 'all']
    holds = {
        'Size': n > 10**7 or not 0 < len(q['groups']) < 301 or len(images) > 1000 or n * len(images) > 10**9
        or any(not 0 < len(g) < 257 for g in lists),
        'Weight': off([q['weights']], 1, 10**12), 'Class': off([*class_maps, *lists], 0, 255),
        'Limits': not -TOP <= q['lo'] <= q['hi'] <= TOP, 'Value': off(images, -TOP, TOP),
        'Least': not 0 <= q['least'] <= MILLION, 'Scale': not (1 <= q['a'] <= 10**9 and 1 <= q['b'] <= 10**12)}
    return holds


def tally(q, classes, numbers):
    """Pixel by pixel into a drawer for each class: [m, S] and, for each image of `numbers`,
    [k, K, Q]. The drawers of a group are then added up."""
    drawers = {}
    for i, (w, c) in enumerate(zip(q['weights'], classes)):
        row = drawers.setdefault(c, [0, 0, *([0, 0, 0] for _ in numbers)])
        row[0] += 1
        row[1] += w
        for its, t in zip(row[2:], numbers):
            v = q['images'][t][i]
            if v is not None and not (v < q['lo'] or v > q['hi']):
                its[0] += 1
                its[1] += w
                its[2] += w * v
    about, figures = [], []
    n, area = len(q['weights']), sum(q['weights'])
    for g in q['groups']:
        rows = [row for c, row in drawers.items() if g == 'all' or c is not None and c in g]
        m, S = sum(row[0] for row in rows), sum(row[1] for row in rows)
        about.append([m, S, near(MILLION * S, area) if n else M])
        of_group = []
        for place in range(2, 2 + len(numbers)):
            k, K, Q = (sum(row[place][j] for row in rows) for j in range(3))
            reason = 1 if n == 0 else 2 if m == 0 else 3 if k == 0 else 4 if K * MILLION < q['least'] * S else 0
            of_group.append([near(Q * q['a'], K * q['b']) if reason == 0 else M, reason, k, K, near(MILLION * K, S) if m else M])
        figures.append(of_group)
    return n, area, drawers.get(None, [0, 0])[1], about, figures


def second_maps(q):
    """The names of all refusals that hold, in their order, and the answer."""
    n, C = len(q['weights']), len(q['maps'])
    holds = faults_of_groups(q, q['maps'])
    holds['Size'] = holds['Size'] or not 1 <= C <= 1000 or n * C > 10**9
    holds['Map'] = any(not 1 <= name <= C for name in q['names'])
    holds['Unit'] = not (1 <= q['unit_a'] <= 10**9 and 1 <= q['unit_b'] <= 10**12)
    found = [name for name in ORDER['maps'] if holds[name]]
    if found:
        return found, {'refused': plain(found[0])}
    about_maps, figures = [], {}
    for c, classes in enumerate(q['maps']):
        its = [t for t in range(len(q['images'])) if q['names'][t] == c + 1]
        *_, without, about, of_groups = tally(q, classes, its)
        about_maps.append({'open': without, 'groups': [[*g, near(g[1] * q['unit_a'], q['unit_b'])] for g in about]})
        figures.update({t: [of_group[j] for of_group in of_groups] for j, t in enumerate(its)})
    return [], {'n': n, 'W': sum(q['weights']), 'maps': about_maps, 'figures': [figures[t] for t in range(len(q['images']))]}


def second_codes(q):
    """The ring by a root and a division: with r the smallest whole number of 10^-9 mm that
    reaches the pixel, its ring is the smallest k with inner + k * step at least r."""
    codes = []
    for x, y, c, height in q['pixels']:
        square = ((x - q['px']) * q['kx']) ** 2 + ((y - q['py']) * q['ky']) ** 2
        r = isqrt(square - 1) + 1 if square else 0
        k = -((q['inner'] * NANO - r) // (q['step'] * NANO))
        if square == 0 == q['inner']:
            k = 1
        surely_not = k < 1 or k > q['R'] or c is not None and c not in q['wanted'] or None not in (height, q['h']) and height >= q['h']
        codes.append(0 if surely_not else M if None in (c, height, q['h']) else k)
    return codes


def second_rings(q):
    pixels, heights = q['pixels'], [q['h']]
    faults = [not 0 <= len(pixels) <= 10**7 or not 1 <= q['R'] <= 255 or not 1 <= len(q['wanted']) <= 256,
              abs(q['px']) > EAST or abs(q['py']) > NORTH, not 1 <= min(q['kx'], q['ky']) <= max(q['kx'], q['ky']) <= 112 * MILLION,
              not 0 <= q['inner'] <= 10**7 or not 1 <= q['step'] <= 10**7]
    its = set(pixels)
    faults += [any(abs(x) > EAST or abs(y) > NORTH for x, y, _, _ in its), off([q['wanted'], [p[2] for p in its]], 0, 255),
               off([heights, [p[3] for p in its]], -100_000, MILLION)]
    holds = dict(zip(OF_RINGS, faults)) | faults_of_groups(q, [])
    found = [name for name in ORDER['ring_groups'] if holds[name]]
    if found:
        return found, {'refused': plain(found[0])}
    n, area, without, about, figures = tally(q, second_codes(q), range(len(q['images'])))
    return [], {'n': n, 'W': area, 'open': without, 'groups': about, 'figures': figures}


# ------------------------------------------------ questions without a fault

def choose_figures(r, turn, n, T):
    """What both kinds share: weights, images, limits, `least` and the scale."""
    heavy = r.choice([(1,), (1, 2, 3, 4, 5), (1, 3), (1, 10**12), range(1, 10**12)])
    values = r.choice([range(-3, 4), range(0, 6), range(-20, 0), (-TOP, TOP), (-9999, -1, 0, 40), range(-TOP, TOP + 1)])
    gaps = r.choice([0, 0.2, 0.4, 0.6])
    images = [[M if r.random() < gaps else r.choice(values) for _ in range(n)] for _ in range(T)]
    for t in range(1, T):                                # often the same values once more
        if r.random() < 0.5:
            images[t] = images[t - 1]
    lo, hi = -TOP, TOP
    some = [v for image in images for v in image if v is not None]
    if turn % 4 == 0 and some:
        lo = r.choice([-TOP, r.choice(some), 0])
        hi = max(lo, r.choice([TOP, r.choice(some)]))
    a, b = (mu.draw(r, 1, 10**9, (1, 3, 864)), mu.draw(r, 1, 10**12, (1, 2, 10**7))) if turn % 3 == 0 else (1, r.choice([1, 2]))
    return {'weights': [r.choice(heavy) for _ in range(n)], 'images': images, 'lo': lo, 'hi': hi,
            'least': r.choice([0, 0, 1, 500_000, 500_000, 800_000, MILLION, r.randint(0, MILLION)]), 'a': a, 'b': b}


REASON_PAIRS = [*combinations((0, 2, 3, 4), 2)]


def make_maps(r, turn):
    n = (0, 1, 2, 2, 3, 3, 4, 5, 6, 8)[turn % 10]
    T = r.choice([0, 1, 1, 2, 2, 3, 4])
    C = r.choice([1, 1, 2, 2, 3, 3, 4, 5])
    if turn % 25 == 7:
        C, T = 1000, r.choice([1, 2, 3])
    if turn % 25 == 8:
        T = 1000
    q = choose_figures(r, turn, n, T)
    pool = r.choice([(8, 6), (8, 10, 6, 12), (0, 255), (1, 2, 3)])
    base = [r.choice(pool) for _ in range(n)]
    change = r.choice([0, 0.3, 0.6, 1])
    maps = [[r.choice([*pool, M]) if r.random() < change else c for c in base] for _ in range(C)]
    if r.random() < 0.15:
        maps[r.randrange(C)] = [M] * n
    groups = [r.choice(['all', [r.choice(pool)], [r.choice(pool)], [*pool[:2]], [r.randrange(256)], [r.choice(pool)] * r.choice([2, 256])])
              for _ in range(r.choice([1, 2, 3]))]
    if turn % 4 == 1:                                    # one image on two maps, and a reason that differs
        q.update(choose_figures(r, 1, 2, 0))
        w, v = r.randint(1, 9), r.randint(-9, 9)
        q.update(weights=[w, w + r.randint(0, 9)], least=r.randint(500_001, MILLION))
        yes, no = r.sample(range(256), 2)
        on = {0: [yes, no], 2: [no, r.choice([no, M])], 3: [r.choice([no, M]), yes], 4: [yes, yes]}
        pair = [*REASON_PAIRS, (0, 0), (3, 3)][turn // 4 % 8]
        pair = r.sample(pair, 2)
        maps = [on[pair[0]], on[pair[1]], [M, yes]][:r.choice([2, 3])]
        if pair == [0, 0]:                               # the other pixel is the member, with another value
            maps[1] = [no, yes]
        q['images'], groups = [[v, v + r.randint(2, 9) if pair == [0, 0] else M]] * 2, [[yes], 'all'][:r.choice([1, 2])]
        T, C = 2, len(maps)
    if turn % 20 == 10:                                  # no pixel, and the group `all`
        groups = ['all', *groups]
    if turn % 20 == 6:                                   # groups apart, with sums that are odd
        q['weights'], groups = [r.choice([1, 3, 5]) for _ in range(n)], [[c] for c in pool]
        maps[0] = [pool[i % len(pool)] for i in range(n)]
    names = [r.choice([1, C, r.randint(1, C)]) for _ in range(T)]
    if turn % 4 == 1:
        names = [1, 2]
    sums = [sum(w for w, c in zip(q['weights'], entries) if c in g) for entries in maps[:3] for g in groups if g != 'all']
    S = r.choice([s for s in sums if s] or [sum(q['weights']) or 1])
    unit_a, unit_b = r.choice([(1, 1), (1, 2), (3, 2), (1, 100_000), (1, 2 * S), (1, 2 * S), (1, 2 * S + 1), (10**9, 1), (1, 10**12),
                               (r.randint(1, 10**9), r.randint(1, 10**12))])
    if turn % 20 == 6:
        unit_a, unit_b = 1, 2
    if turn % 20 == 18:
        q['weights'], unit_a, unit_b = [10**12] * n, 10**9, 1
    return {**q, 'maps': maps, 'groups': groups, 'names': names, 'unit_a': unit_a, 'unit_b': min(unit_b, 10**12)}


def make_rings(r, turn):
    if turn % 2:                                         # places from made_up.py, on circles and beside them
        q = mu.make_rings(r, turn // 2)
    else:                                                # most pixels in a ring, 1 mm is 10 units
        R = r.choice([1, 2, 3, 29, 255, 255])
        inner, step = r.choice([0, 50_000]), 50_000
        px, py, h = r.choice([0, 77 * NANO + 5]), r.choice([0, 13 * NANO + 7]), r.choice([1_000, 1_000, 1_000, 1_000, M, -99_999])
        wanted, pixels = r.choice([[1, 2, 8], [8, 9, 10, 11], [0, 8]]), []
        for _ in range(turn // 2 % 9):
            far = 10 * (inner + r.choice([1, 1, 2, R, R + 1]) * step) + r.choice([0, 0, 1, -7])
            dx, dy = r.choice([(far, 0), (0, -far), (far * 3 // 5, far * 4 // 5)])
            below = -100_000 if h is None else h - 1
            pixels.append((px + dx, py + dy, r.choice([8, 8, 8, r.choice(wanted), 6, M]), r.choice([below, below, below, below + 1, M])))
        q = {'px': px, 'py': py, 'h': h, 'kx': 10**8, 'ky': 10**8, 'inner': inner, 'step': step, 'R': R, 'wanted': wanted, 'pixels': pixels}
    T = 1000 if turn % 20 in (3, 13) else r.choice([0, 1, 1, 1, 2, 3])
    codes = [c for c in second_codes(q) if c] or [1]
    groups = [r.choice(['all', [r.choice(codes)], [r.choice(codes)], [r.choice(codes)], [0], [1, 2], [q['R']], [min(255, q['R'] + 1)], [8], [*range(256)]])
              for _ in range(r.choice([1, 2, 3, 4]))]
    if turn % 14 == 4:
        q['R'] = max(4, q['R'])
        groups = [[k] for k in range(1, q['R'] + 1)]
    q.update(choose_figures(r, turn, len(q['pixels']), T), groups=groups)
    if turn % 10 in (6, 8) and turn % 14 != 4:           # rings of which 1 is known in part, 2 in full, 3 not at all; none reaches 4
        px, py, w, v = q['px'], q['py'], r.randint(1, 9), r.randint(-9, 9)
        at = [(px, py), (px, py + 10 * step), (px - 20 * step, py), (px, py - 30 * step)]
        groups = r.sample([[1], [2], [3], [4]], 3) + r.choice([[], ['all']])
        q.update(inner=0, R=r.choice([3, 4]), h=1_000, groups=groups, lo=-TOP, hi=TOP, least=r.randint(500_001, MILLION),
                 pixels=[(*place, q['wanted'][0], 999) for place in at], weights=[w, w + r.randint(0, 9), w, w], images=[[v, M, v + 5, M]])
    if turn % 20 in (0, 2, 14) and turn % 14 != 4:       # one or two pixels: in the last ring, or without a class
        px, py = q['px'], q['py']
        far, c = (10 * (q['inner'] + 255 * step), q['wanted'][0]) if turn % 20 != 2 else (10 * (q['inner'] + step), M)
        n = 1 + turn // 20 % 2
        q.update(R=255, h=1_000 if turn % 40 != 2 else M, pixels=[(px + far, py, c, 999), (px, py - far, c, 5)][:n], groups=[[255], *groups])
        q.update(weights=[r.randint(1, 9) for _ in range(n)], images=[image[:n] + [M] * (n - len(image)) for image in q['images']])
    if turn % 20 == 10:                                  # nothing is known, or there is no pixel
        q.update(groups=['all', *groups], images=[[M] * len(q['pixels'])])
    if turn % 20 == 12:
        q.update(groups=['all', *groups], images=[[]], weights=[], pixels=[])
    return q


# ------------------------------------------------ which cases a question is

def many(n):
    return str(n) if n < 3 else 'more'


def look_at_maps(tags, q, got):
    n, C, T, names, maps, images = len(q['weights']), len(q['maps']), len(q['images']), q['names'], q['maps'], q['images']
    tags.update({f'pixels: {many(n)}' if n else 'no pixel', f'images: {many(T)}' if T < 1000 else '1,000 images',
                 f'maps: {many(C)}' if C < 1000 else '1,000 maps'})
    if T == 0:
        tags.add('no image')
        if C > 1:
            tags.add('no image and several maps')
    if n == 0 and T:
        tags.add('no pixel, and an image')
    if T and C > 1:
        for t in range(T):
            tags.add('an image names ' + ('the first map' if names[t] == 1 else 'the last map' if names[t] == C else 'a map between'))
        for one, other in zip(names, names[1:]):
            tags.add('an image names ' + ('the same map as the one before' if one == other else 'another map than the one before'))
            if other < one:
                tags.add('an image names an earlier map than the one before')
        if len({*names}) < C:
            tags.add('a map that no image names')
            if 1 not in names:
                tags.add('no image names the first map')
            if C not in names:
                tags.add('no image names the last map')
    for k in [0, *names[:3]]:
        for name in ('a', 'b'):
            mu.ends(tags, f'unit_{name}', q[f'unit_{name}'], 1, 10**9 if name == 'a' else 10**12)
    if C > 1 and any(sum(entries[i] is None for entries in maps) == 1 for i in range(n)):
        tags.add('a class that is missing on one map only')
    if n and any(all(c is None for c in entries) for entries in maps):
        tags.add('a map without any class')
    if len({of['open'] for of in got['maps']}) > 1:
        tags.add('`open` differs between maps')
    for of in got['maps'][:20]:
        for g, (m, S, _, other) in zip(q['groups'], of['groups']):
            exact = Fraction(S * q['unit_a'], q['unit_b'])
            if exact % 1 == HALF:
                tags.add("a half in S' goes up")
            if m == 0:
                tags.add("S' of a group without a member")
            elif other == 0:
                tags.add("S' is 0 with members")
            if 0 < HALF - exact % 1 < Fraction(1, 1000) or exact % 1 < HALF and S and (S + 1) * q['unit_a'] * 2 >= (2 * other + 1) * q['unit_b']:
                tags.add("S' just below a half")
            if other >= 10**21:
                tags.add("S' of 10^21 or more")
        lists = [g for g in q['groups'] if g != 'all']
        if len(lists) > 1 and len({c for g in lists for c in g}) == sum(len({*g}) for g in lists):
            its = [row for g, row in zip(q['groups'], of['groups']) if g != 'all']
            if sum(row[3] for row in its) != near(sum(row[1] for row in its) * q['unit_a'], q['unit_b']):
                tags.add("the S' of groups apart do not add up to that of their sum")
    for of in got['figures'][:20]:
        for g, figure in zip(q['groups'], of):
            tags.add(f'{"`all`" if g == "all" else "a list"}, reason {figure[1]}')
    for t, u in combinations(range(min(T, 6)), 2):
        if images[t] == images[u] and names[t] != names[u]:
            for one, other in zip(got['figures'][t], got['figures'][u]):
                low, high = sorted((one[1], other[1]))
                tags.add(f'the same image and other maps: reasons {low} and {high}')
                if low == high == 0 and one[0] != other[0]:
                    tags.add('the same image and other maps: other means')


MAPS_CASES = [
    'no pixel', 'no pixel, and an image', 'pixels: 1', 'pixels: 2', 'pixels: more', 'no image', 'no image and several maps', 'images: 1', 'images: 2',
    'images: more', '1,000 images', 'maps: 1', 'maps: 2', 'maps: more', '1,000 maps', 'an image names the first map', 'an image names the last map',
    'an image names a map between', 'an image names the same map as the one before', 'an image names another map than the one before',
    'an image names an earlier map than the one before', 'a map that no image names', 'no image names the first map', 'no image names the last map',
    'a class that is missing on one map only', 'a map without any class', '`open` differs between maps', "a half in S' goes up", "S' just below a half",
    "S' of a group without a member", "S' is 0 with members", "S' of 10^21 or more", "the S' of groups apart do not add up to that of their sum",
    *mu.both_ends('unit_a', 1, 10**9), *mu.both_ends('unit_b', 1, 10**12),
    *[f'{g}, reason {k}' for g in ('`all`', 'a list') for k in range(5) if (g, k) != ('`all`', 2)],
    *[f'the same image and other maps: reasons {j} and {k}' for j, k in [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), *REASON_PAIRS]],
    'the same image and other maps: other means']


def look_at_rings(tags, q, got):
    n, T, codes, pixels = len(q['weights']), len(q['images']), second_codes(q), q['pixels']
    tags.update({f'pixels: {many(n)}' if n else 'no pixel', ('no image' if T == 0 else '1,000 images' if T == 1000 else f'images: {many(T)}')})
    if n == 0 and T:
        tags.add('no pixel, and an image')
    without = codes.count(None)
    if n:
        tags.add('the code M: ' + ('no pixel' if not without else 'all pixels' if without == n else 'some pixels'))
    if None in codes:
        for i, c in enumerate(codes):
            if c is None:
                _, _, its, height = pixels[i]
                tags.add('the code M, for want of ' + ' and '.join(w for w, v in (('a class', its), ('a height', height), ('h', q['h'])) if v is None))
        if 'all' in q['groups']:
            tags.add('a pixel with the code M is in `all`')
        if any(0 in g for g in q['groups'] if g != 'all'):
            tags.add('a pixel with the code M beside a group with 0')
    if any(c == 0 and p[2] is None for c, p in zip(codes, pixels)):
        tags.add('a class is missing, and the code is 0')
    if 0 in codes and any(0 in g for g in q['groups'] if g != 'all'):
        tags.add('a group with 0 has members')
    if 255 in codes and any(255 in g for g in q['groups'] if g != 'all'):
        tags.add('ring 255 has members')
    if tally(q, [p[2] for p in pixels], range(min(T, 3)))[3] != got['groups']:
        tags.add('a group would differ with the classes in the place of the codes')
    for g, of_images in zip(q['groups'], got['figures']):
        kind = '`all`' if g == 'all' else 'a list with 0' if 0 in g else 'rings'
        if kind == 'rings' and min(g) > q['R']:
            tags.add('a group with a number beyond the last ring')
        for figure in of_images[:20]:
            if kind != 'a list with 0':
                tags.add(f'{kind}, reason {figure[1]}')
    if len(q['groups']) == q['R'] > 3 and all(g == [k + 1] for k, g in enumerate(q['groups'])):
        tags.add('each ring is a group')
    reasons = [{of[t][1] for of in got['figures']} for t in range(min(T, 20))]
    for j, k in REASON_PAIRS:
        if any({j, k} <= its for its in reasons):
            tags.add(f'one image, two groups: reasons {j} and {k}')


RINGS_CASES = [
    'no pixel', 'no pixel, and an image', 'pixels: 1', 'pixels: 2', 'pixels: more', 'no image', 'images: 1', 'images: 2', 'images: more', '1,000 images',
    'the code M: no pixel', 'the code M: some pixels', 'the code M: all pixels', 'the code M, for want of a class', 'the code M, for want of a height',
    'the code M, for want of h', 'the code M, for want of a class and a height', 'the code M, for want of a class and h',
    'a pixel with the code M is in `all`', 'a pixel with the code M beside a group with 0', 'a class is missing, and the code is 0',
    'a group with 0 has members', 'ring 255 has members', 'a group would differ with the classes in the place of the codes',
    'a group with a number beyond the last ring', 'each ring is a group',
    *[f'{g}, reason {k}' for g in ('`all`', 'rings') for k in range(5) if (g, k) != ('`all`', 2)],
    *[f'one image, two groups: reasons {j} and {k}' for j, k in REASON_PAIRS]]


# ------------------------------------------------ questions that are refused
#
# A fault is (refusal, what, change, needs, places). `needs` are of 'pixel', 'image', and
# `places` say where else than in any pixel of a question with an image the fault is tried.

BASE = ('some image', 'no image', 'no pixel')


def fault(refusal, what, change, needs='', places=()):
    fits = [p for p in BASE if not ('image' in needs and p == 'no image' or 'pixel' in needs and p == 'no pixel')]
    return refusal, what, change, needs, (*fits, *places)


def put(**arguments):
    return lambda r, q, at: q.update(arguments)


def beyond(refusal, name, low, high):
    return [fault(refusal, f'{name} {v:,}', put(**{name: v})) for v in (low - 1, high + 1)]


def with_entry(entries, i, v):
    return [*entries[:i], v, *entries[i + 1:]]


def weight(v):
    return lambda r, q, at: q.update(weights=with_entry(q['weights'], at['pixel'], v))


def value(v):
    def change(r, q, at):
        t = r.randrange(len(q['images']))
        q['images'] = with_entry(q['images'], t, with_entry(q['images'][t], at['pixel'], v))
    return change


def class_on_map(v):
    def change(r, q, at):
        k = at.get('map', r.randrange(len(q['maps'])))
        q['maps'] = with_entry(q['maps'], k, with_entry(q['maps'][k], at['pixel'], v))
    return change


def class_in_group(v):
    return lambda r, q, at: mu.spoil_list(v)(r, q)


def list_as_group(entries):
    return lambda r, q, at: mu.put_list(entries)(r, q)


def image_1001_times(r, q, at):
    q['images'] = [q['images'][0]] * 1001
    if 'names' in q:
        q['names'] = [q['names'][0]] * 1001


def pixel(place, v):
    def change(r, q, at):
        q['pixels'] = with_entry(q['pixels'], at['pixel'], (*with_entry(q['pixels'][at['pixel']], place, v),))
    return change


def name_map(which):
    def change(r, q, at):
        q['names'] = with_entry(q['names'], r.randrange(len(q['names'])), which(len(q['maps'])))
    return change


OTHER_CLASS = 'a pixel whose class is missing'
NO_GROUP = 'a pixel that is in no group'
FREE_MAP = 'a map that no image names'
ELSEWHERE = 'a pixel whose class is missing on the other maps'
NO_HEIGHT = 'a pixel whose height is missing'


def group_faults(of_maps):
    in_pixel = [fault('Class', f'a pixel of class {v}', class_on_map(v), 'pixel', (FREE_MAP, ELSEWHERE)) for v in (-1, 256)] if of_maps else []
    return [
        fault('Size', 'no group', put(groups=[])), fault('Size', '301 groups', put(groups=['all'] * 301)),
        fault('Size', '1,001 images', image_1001_times, 'image'), fault('Size', 'a list without an entry', list_as_group([])),
        fault('Size', 'a list of 257 entries', list_as_group([*range(256), 7])),
        *[fault('Weight', f'a weight {v:,}', weight(v), 'pixel', (OTHER_CLASS,)) for v in (0, 10**12 + 1)],
        *in_pixel, *[fault('Class', f'a class {v} in a list', class_in_group(v)) for v in (-1, 256)],
        fault('Limits', 'lo -10^13 - 1', put(lo=-TOP - 1)), fault('Limits', 'hi 10^13 + 1', put(hi=TOP + 1)),
        fault('Limits', 'lo is hi + 1', put(lo=5, hi=4)), fault('Limits', 'lo and hi are 10^13 + 1', put(lo=TOP + 1, hi=TOP + 1)),
        *[fault('Value', f'a value {v:,}', value(v), 'image pixel', (OTHER_CLASS, NO_GROUP)) for v in (-TOP - 1, TOP + 1)],
        *beyond('Least', 'least', 0, MILLION), *beyond('Scale', 'a', 1, 10**9), *beyond('Scale', 'b', 1, 10**12)]


FAULTS = {
    'maps': [
        fault('Size', 'no map', put(maps=[])), fault('Size', '1,001 maps', lambda r, q, at: q.update(maps=(q['maps'] * 1001)[:1001])),
        *group_faults(True), *[fault('Map', f'an image names map {what}', name_map(which), 'image')
                               for what, which in (('0', lambda C: 0), ('C + 1', lambda C: C + 1), ('-1', lambda C: -1))],
        *beyond('Unit', 'unit_a', 1, 10**9), *beyond('Unit', 'unit_b', 1, 10**12)],
    'ring_groups': [
        *beyond('Size 3', 'R', 1, 255), fault('Size 3', '`wanted` without an entry', put(wanted=[])),
        fault('Size 3', '`wanted` of 257 entries', put(wanted=[*range(256), 7])), *beyond('Point', 'px', -EAST, EAST), *beyond('Point', 'py', -NORTH, NORTH),
        *beyond('Degree', 'kx', 1, 112_000_000), *beyond('Degree', 'ky', 1, 112_000_000), *beyond('Ring', 'inner', 0, 10**7), *beyond('Ring', 'step', 1, 10**7),
        *[fault('Position', f'{"xy"[k]} {v:,}', pixel(k, v), 'pixel', (OTHER_CLASS,)) for k, end in enumerate((EAST, NORTH)) for v in (-end - 1, end + 1)],
        *[fault('Class 3', f'a pixel of class {v}', pixel(2, v), 'pixel', (NO_HEIGHT,)) for v in (-1, 256)],
        *[fault('Class 3', f'a class {v} in `wanted`', lambda r, q, at, v=v: mu.put_in('wanted', v)(r, q)) for v in (-1, 256)],
        *beyond('Height', 'h', -100_000, MILLION),
        *[fault('Height', f'a pixel of height {v:,}', pixel(3, v), 'pixel', (OTHER_CLASS,)) for v in (-100_001, MILLION + 1)],
        *group_faults(False)]}

# The second fault has no place beside the first, or would take it away.
APART = {('no group', 'a class'), ('no map', 'a pixel of'), ('`wanted` without', 'in `wanted`'), ('no map', 'an image names')}


def apart(first, second):
    return any(one in first and two in second for one, two in APART)


def prepare(r, kind, q, place):
    """Makes the question fit the place of the first fault. Gives where that fault and a later one go."""
    n = len(q['weights'])
    if place == 'no pixel':
        q.update(weights=[], images=[[] for _ in q['images']] or [[]])
        q.update({'maps': [[] for _ in q['maps']]} if kind == 'maps' else {'pixels': []})
    elif n < 2:
        q.update(weights=[1, 2, 3], images=[[4, M, 5] for _ in q['images']])
        q.update({'maps': [[8, 8, 6] for _ in q['maps']]} if kind == 'maps' else {'pixels': [(q['px'], q['py'], 8, 5)] * 3})
    n = len(q['weights'])
    q['images'] = [] if place == 'no image' else q['images'] or [[3] * n]
    one, other = r.sample(range(n), 2) if n else (M, M)
    first = {'pixel': one}
    if kind == 'maps':
        if place in (FREE_MAP, ELSEWHERE) and len(q['maps']) == 1:
            q['maps'] = q['maps'] * 2
        C = len(q['maps'])
        q['names'] = (q['names'] + [r.randint(1, C) for _ in q['images']])[:len(q['images'])]
        if place in (FREE_MAP, ELSEWHERE):
            first['map'] = r.randrange(C)
        if place == FREE_MAP:
            q['names'] = [r.choice([k + 1 for k in range(C) if k != first['map']]) for _ in q['names']]
        if place in (OTHER_CLASS, ELSEWHERE):
            q['maps'] = [with_entry(entries, one, M) for entries in q['maps']]
        if place == NO_GROUP:
            q['groups'] = [[8, 9] if g == 'all' else g for g in q['groups']]
            free = [c for c in range(256) if not any(c in g for g in q['groups'])]
            q['groups'] = q['groups'] if free else [[8, 9]]
            q['maps'] = [with_entry(entries, one, r.choice(free or [7])) for entries in q['maps']]
    elif place in (OTHER_CLASS, NO_HEIGHT):              # at the point itself, so that its code is M
        q.update(inner=0, h=1_000)
        q['pixels'] = with_entry(q['pixels'], one, (q['px'], q['py'], *((M, 5) if place == OTHER_CLASS else (q['wanted'][0], M))))
    elif place == NO_GROUP:                              # the code 0, and no group with 0
        q.update(wanted=[8], groups=[[1, 2] if g == 'all' or 0 in g else g for g in q['groups']])
        q['pixels'] = with_entry(q['pixels'], one, (q['px'], q['py'], 6, 5))
    return first, {'pixel': other}


def places_of(kind, q, first):
    """From the data: where the first fault is, for the list of cases."""
    n, T = len(q['weights']), len(q['images'])
    places = {'no pixel' if n == 0 else 'no image' if T == 0 else 'some image'}
    bad = {'Weight': lambda i: not 1 <= q['weights'][i] <= 10**12, 'Value': lambda i: any(image[i] is not None and abs(image[i]) > TOP for image in q['images'])}
    if kind == 'maps':
        its = [i for i in range(n) if first in bad and bad[first](i)]
        classes = {i: [entries[i] for entries in q['maps']] for i in its}
        if first == 'Class':
            for k, entries in enumerate(q['maps']):
                for i, c in enumerate(entries):
                    if c is not None and not 0 <= c <= 255:
                        if T and k + 1 not in q['names']:
                            places.add(FREE_MAP)
                        if len(q['maps']) > 1 and all(other[i] is None for j, other in enumerate(q['maps']) if j != k):
                            places.add(ELSEWHERE)
    else:
        bad |= {'Position': lambda i: abs(q['pixels'][i][0]) > EAST or abs(q['pixels'][i][1]) > NORTH,
                'Class 3': lambda i: q['pixels'][i][2] not in (M, *range(256)),
                'Height': lambda i: q['pixels'][i][3] is not None and not -100_000 <= q['pixels'][i][3] <= MILLION}
        its = [i for i in range(n) if first in bad and bad[first](i)]
        classes = {i: [q['pixels'][i][2]] for i in its}
        if first == 'Class 3' and any(q['pixels'][i][3] is None for i in its):
            places.add(NO_HEIGHT)
        if first in OF_GROUPS and its:                   # there the codes are what counts
            codes = second_codes(q)
            classes = {i: [codes[i]] for i in its}
    if any(all(c is None for c in classes[i]) for i in its):
        places.add(OTHER_CLASS)
    if first == 'Value' and any(all(c is not None and not any(g == 'all' or c in g for g in q['groups']) for c in classes[i]) for i in its):
        places.add(NO_GROUP)
    return places


def plans(kind, seed):
    """A list of (first fault, place, later refusals), long enough for each fault, each place of
    a refusal and each two refusals to be there 21 times or more, and each refusal alone too.
    One question can hold up to four later refusals: the answer has to be the first of all."""
    order, plan = ORDER[kind], []
    for number, first in enumerate(order):
        r = random.Random(f'{seed} {kind} {first}')
        pairs = [(f, place) for f in FAULTS[kind] if f[0] == first for place in f[4]]
        r.shuffle(pairs)
        later = [x for x in order[number + 1:] if plain(x) != plain(first)]
        wanted = {*(('fault', f[1]) for f, _ in pairs), *(('place', place) for _, place in pairs), *(('later', x) for x in later), ('alone', '')}
        times = Counter()
        while min(times[key] for key in wanted) < 21:
            f, place = min(pairs, key=lambda p: (times[p[0][1], p[1]], times['fault', p[0][1]] + times['place', p[1]]))
            fits = [x for x in later if any(g[0] == x and place_fits(g, place) and not apart(f[1], g[1]) for g in FAULTS[kind])]
            r.shuffle(fits)
            also = sorted(fits, key=lambda x: times['later', x])[:r.choice([0, 3, 4, 4])] if fits else []
            times.update([(f[1], place), ('fault', f[1]), ('place', place), *(('later', x) for x in also), *([] if also else [('alone', '')])])
            plan.append((f, place, sorted(also, key=order.index)))
    random.Random(f'{seed} {kind}').shuffle(plan)
    return plan


def place_fits(f, place):
    return not ('pixel' in f[3] and place == 'no pixel' or 'image' in f[3] and place == 'no image')


def spoil(r, kind, q, plan):
    f, place, also = plan
    at, at_later = prepare(r, kind, q, place)
    chosen = []
    for number, name in enumerate(also):                 # each fits beside those before it, and leaves a choice for those after it
        def fits(name, before):
            return [g for g in FAULTS[kind] if g[0] == name and place_fits(g, place) and not any(apart(h[1], g[1]) for h in before)]
        chosen.append(r.choice([g for g in fits(name, (f, *chosen)) if all(fits(x, (f, *chosen, g)) for x in also[number + 1:])]))
    f[2](r, q, at)
    for g in chosen:
        g[2](r, q, at_later)
    return {f[0], *(g[0] for g in chosen)}


# ------------------------------------------------ all together

KINDS = {'maps': (make_maps, look_at_maps, MAPS_CASES, second_maps), 'ring_groups': (make_rings, look_at_rings, RINGS_CASES, second_rings)}


def questions(kind, seed, count, check=True):
    """Each question with its answer and the names of its cases. With `check` it stops where the
    two ways differ."""
    make, look, _, second = KINDS[kind]
    refused = plans(kind, seed)
    share = len(refused) / 2000
    turn = 0                                             # counts the questions without a fault
    for i in range(count):
        r = random.Random(f'{seed} {kind} {i}')
        q, tags = make(r, turn), set()
        k = int(i * share)
        plan = refused[k % len(refused)] if int((i + 1) * share) > k else None
        turn += plan is None
        built = spoil(r, kind, q, plan) if plan else set()
        q = {'question': kind, **q}
        found, expected = second(q)
        first = found[0] if found else None
        if not built <= {*found} or first != (plan[0][0] if plan else None):
            sys.exit(f'{kind} {i}: built in {sorted(built)}, and found {found}')
        got = together.answer(q)
        if check and got != expected:
            sys.exit(f'{kind} {i}: the two ways differ\n{json.dumps(q)[:3000]}\ntogether.py: {str(got)[:1000]}\nsecond way:  {str(expected)[:1000]}')
        if found:
            tags.update({f'refused, {first}: {plan[0][1]}', *(f'refused, {first}, {place}' for place in places_of(kind, q, first)),
                         *(f'refused, {first} before {other}' for other in found[1:]), *([] if found[1:] else [f'refused, {first} alone'])})
        else:
            look(tags, q, expected)
        yield q, got, tags


def cases(kind):
    order, faults = ORDER[kind], FAULTS[kind]
    return [*KINDS[kind][2], *(f'refused, {f[0]}: {f[1]}' for f in faults), *(f'refused, {name} alone' for name in order),
            *dict.fromkeys(f'refused, {f[0]}, {place}' for f in faults for place in f[4]),
            *(f'refused, {one} before {two}' for one, two in combinations(order, 2) if plain(one) != plain(two))]


def long_questions():
    """A few with lists of up to 10,000,000 entries, one after the other: (what, question, the
    refusal). Where a product is at the end of its range, a later fault shows that it is allowed.
    One list stands for all maps or images, so that they fit into 1 GB."""
    def ask(kind, n, w=1, maps=1, images=0, **more):
        ones = [1] * n
        q = {'question': kind, 'weights': ones if w == 1 else [w] * n, 'groups': [[1]], 'images': [ones] * images, 'lo': 0, 'hi': 1, 'least': 0, 'a': 1, 'b': 1}
        q |= {'maps': [ones] * maps, 'names': [1] * images, 'unit_a': 1, 'unit_b': 1} if kind == 'maps' else {
            'px': 0, 'py': 0, 'h': 10, 'kx': 1, 'ky': 1, 'inner': 0, 'step': 1, 'R': 1, 'wanted': [8], 'pixels': [(0, 0, 8, 5)] * n}
        return q | more
    yield 'maps: n is 10,000,001', ask('maps', 10_000_001), 'Size'
    yield 'maps: 1,000,001 pixels and 1,000 maps, no image', ask('maps', 1_000_001, maps=1_000), 'Size'
    yield 'maps: 10,000,000 pixels and 101 maps', ask('maps', 10_000_000, maps=101), 'Size'
    yield 'maps: 1,000,001 pixels and 1,000 images', ask('maps', 1_000_001, images=1_000), 'Size'
    yield 'maps: 10,000,000 pixels and 100 maps are allowed, but a weight 0', ask('maps', 10_000_000, 0, maps=100), 'Weight'
    yield 'maps: 1,000,000 pixels, 1,000 maps and 1,000 images are allowed, but a weight 0', ask('maps', 1_000_000, 0, 1_000, 1_000), 'Weight'
    yield 'ring_groups: n is 10,000,001', ask('ring_groups', 10_000_001), 'Size'
    yield 'ring_groups: 10,000,000 pixels are allowed, but px is too large', ask('ring_groups', 10_000_000, px=EAST + 1), 'Point'
    yield 'ring_groups: 1,000,001 pixels and 1,000 images, and h too large', ask('ring_groups', 1_000_001, images=1_000, h=MILLION + 1), 'Height'
    yield 'ring_groups: 1,000,001 pixels and 1,000 images, and a weight 0', ask('ring_groups', 1_000_001, 0, images=1_000), 'Size'
    yield 'ring_groups: 1,000,000 pixels and 1,000 images are allowed, but a weight 0', ask('ring_groups', 1_000_000, 0, images=1_000), 'Weight'


def main():
    if '--long' in sys.argv:
        for what, q, expected in long_questions():
            got, (_, other) = together.answer(q), KINDS[q['question']][3](q)
            print(f'{expected:7} {what}', flush=True)
            if not got == other == {'refused': expected}:
                sys.exit(f'together.py: {got}, second way: {other}')
        return
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    few = 0
    for kind in arguments[2:] or KINDS:
        seen = Counter()
        for q, got, tags in questions(kind, seed, count):
            if '--write' in sys.argv:
                print(json.dumps([q, got]))
            seen.update(tags)
        if '--write' in sys.argv:
            continue
        print(f'\n{kind}, {count:,} questions, {sum(seen[f"refused, {f[0]}: {f[1]}"] for f in FAULTS[kind]):,} refused')
        names = cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = seen[name] * 2000 < 20 * count and name in names
            few += low
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
