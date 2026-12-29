"""Made-up questions for image_areas.py, and what they reach.

    python made_up.py [SEED [COUNT [KIND]]]
    python made_up.py SEED COUNT KIND --write

Makes COUNT (default 2,000) questions of each kind, `groups` and `rings`, and prints how often
each case occurs. It ends with an error when a case of the list occurs less than 20 times in
2,000 questions, or when a refusal is not the one that was built in. With --write it prints
instead one line of JSON for each question, with its answer. Questions with more than a million
numbers are left out there, and their number is printed at the end as an error message. A
question depends only on the seed, its kind and its number.

A part of the questions is built to be refused, for one fault or for two at once. The others
are drawn so that ends and ties are common. `look_at_...` says which cases a question and its
answer are, and does so from the words, apart from image_areas.py.
"""
import json
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations

import image_areas as ia

M = None
MILLION, NANO = 10**6, 10**9
TOP = 10**13
HALF = Fraction(1, 2)


def draw(r, low, high, often=()):
    """A number of a range: an end, a number that is often of interest, or any."""
    kind = r.random()
    if kind < 0.1:
        return low
    if kind < 0.2:
        return high
    return r.choice(often) if often and kind < 0.8 else r.randint(low, high)


def ends(tags, name, v, low, high):
    if v == low:
        tags.add(f'{name} is {low:,}')
    if v == high:
        tags.add(f'{name} is {high:,}')


def both_ends(name, low, high):
    return [f'{name} is {low:,}', f'{name} is {high:,}']


def size_name(n):
    return str(n) if n < 3 else 'more'


def put(**arguments):
    return lambda r, q: q.update(arguments)


def beyond_ends(refusal, name, low, high):
    return [(refusal, f'{name} {v:,}', put(**{name: v})) for v in (low - 1, high + 1)]


def put_in(name, v):
    """One entry of a list gets the number v. A list that is empty or is shared gets a new one."""
    def change(r, q):
        entries = q[name] = list(q[name])
        entries[r.randrange(len(entries))] = v
    return change


# ------------------------------------------------ figures of groups of pixels

def make_groups(r, turn):
    n = (0, 1, 2, 2, 3, 4, 5, 6, 8, 12)[turn % 10] if turn % 40 else 1_000
    case = turn // 10 % 8
    pool = r.choice([(8, 10, 6, 12), (0, 255), (1, 2, 3), (5,), range(256)])
    no_class = r.choice([0, 0, 0.3, 0.3, 1]) if n < 100 else 0.1
    classes = [M if r.random() < no_class else r.choice(pool) for _ in range(n)]
    heavy = r.choice([(1,), (1, 2, 3, 4, 5), (1, 3), (1, 10**12), (10**12,), range(1, 10**12), (1, 3 * MILLION)])
    weights = [r.choice(heavy) for _ in range(n)]

    def group():
        kind = r.random()
        if kind < 0.35:
            return 'all'
        if kind < 0.4:
            return r.sample(range(256), 256)
        if kind < 0.45:
            return [r.randrange(256)] * 256
        return [r.choice([*pool, *pool, r.randrange(256)]) for _ in range(r.choice([1, 1, 2, 3, 4]))]

    groups = [group() for _ in range(r.choice([1, 2, 3, 4]))]
    if turn % 20 == 3:                                   # a share of half a millionth, or less
        weights, classes, groups = [1, 2 * MILLION - 1 + turn // 20 % 2], [5, 6], [[5], [6]]
    images = r.choice([0, 1, 1, 1, 2, 3])
    if turn % 35 == 1:
        groups, n_small = [r.choice(['all', [c % 256]]) for c in range(300)], min(n, 4)
        weights, classes, n = weights[:n_small], classes[:n_small], n_small
    if turn % 35 == 2 and n < 100:
        images, groups = 1_000, groups[:1]
    values = r.choice([range(-3, 4), range(0, 6), range(-20, 0), (-TOP, TOP), (TOP,), (-9999, -1, 0, 40), range(-TOP, TOP + 1),
                       range(-MILLION, MILLION + 1)])
    gaps = r.choice([0, 0.2, 0.2, 0.5, 1])
    images = [[M if r.random() < gaps else r.choice(values) for _ in range(n)] for _ in range(images)]

    lo, hi = -TOP, TOP
    some = [v for image in images for v in image if v is not None]
    if case in (1, 2, 3, 4) and some:
        lo = r.choice([-TOP, r.choice(some), min(TOP, r.choice(some) + 1), 0])
        hi = r.choice([TOP, max(lo, r.choice(some)), max(lo, r.choice(some) - 1), lo])
    least = r.choice([0, 0, 1, MILLION, 500_000, r.randint(0, MILLION)])
    if case in (3, 4, 5, 6, 7) and images and n:         # at the known share of a group, or beside it
        image = r.choice(images)
        inside = [i for i in range(n) if groups[0] == 'all' or classes[i] in groups[0]]
        whole = sum(weights[i] for i in inside)
        part = sum(weights[i] for i in inside if image[i] is not None and lo <= image[i] <= hi)
        if whole:
            least = min(MILLION, max(0, MILLION * part // whole + r.choice([0, 0, 1, 1])))
    a, b = draw(r, 1, 10**9, (1, 1, 1, 3, 100, 864)), draw(r, 1, 10**12, (1, 1, 2, 2, 10**7))
    if r.random() < 0.5:
        a, b = 1, r.choice([1, 2, 2])
    if turn % 20 == 14:                                  # the largest means
        images, least, lo, hi, a, b = [[r.choice([-TOP, TOP])] * n], 0, -TOP, TOP, 10**9, 1
        classes, groups = [8] * n, ['all', [8]]
    if turn % 20 in (5, 15):                             # least at the known share, and means with a half
        (known, unknown), least = r.choice([((1, 1), 500_000), ((3, 1), 750_000), ((2, 1), 666_667), ((8, 1), 888_889)])
        weights, classes, groups = [known, unknown], [8, 8], [r.choice(['all', [8]]), [8, 9]]
        images = [[r.choice([-7, -1, 1, 5]), M] for _ in range(r.choice([1, 2]))]
        lo, hi, a, b = -TOP, TOP, 1, 2
    if turn % 40 == 6:                                   # limits at one end of their range
        lo = hi = r.choice([-TOP, TOP])
    return {'weights': weights, 'classes': classes, 'groups': groups, 'images': images, 'lo': lo, 'hi': hi,
            'least': least, 'a': a, 'b': b}


def look_at_groups(tags, q, got):
    weights, classes, groups, images = q['weights'], q['classes'], q['groups'], q['images']
    lo, hi, least = q['lo'], q['hi'], q['least']
    n = len(weights)
    tags.add('no pixel' if n == 0 else '1,000 pixels' if n == 1000 else f'pixels: {size_name(n)}')
    tags.add('1,000 images' if len(images) == 1000 else f'images: {size_name(len(images))}')
    tags.add('300 groups' if len(groups) == 300 else f'groups: {size_name(len(groups))}')
    for name, low, high in (('lo', -TOP, TOP), ('hi', -TOP, TOP), ('least', 0, MILLION), ('a', 1, 10**9), ('b', 1, 10**12)):
        ends(tags, name, q[name], low, high)
    if lo == hi:
        tags.add('lo is hi')
    for w in set(weights):
        ends(tags, 'a weight', w, 1, 10**12)
    for c in set(classes):
        ends(tags, 'the class of a pixel', c, 0, 255)
    without = sum(c is None for c in classes)
    if n:
        tags.add('open: ' + ('no pixel' if not without else 'all pixels' if without == n else 'some pixels'))
    for v in {v for image in images for v in image if v is not None}:
        ends(tags, 'a value', v, -TOP, TOP)
        if v == -9999:
            tags.add('the value -9999')
        for there, name in ((v == lo - 1, 'a value one below lo'), (v == lo, 'a value at lo'), (v == hi, 'a value at hi'), (v == hi + 1, 'a value one above hi')):
            if there:
                tags.add(name)
    lists = [set(g) for g in groups if g != 'all']
    for g in groups:
        if g != 'all':
            ends(tags, 'the length of a list', len(g), 1, 256)
            if len(set(g)) < len(g):
                tags.add('a class twice in a list')
            for c in set(g):
                ends(tags, 'a class in a list', c, 0, 255)
    if len(groups) < 10 and any(g & h & set(classes) for g, h in combinations(lists, 2)):
        tags.add('a pixel in two groups with lists')
    if len(groups) < 10 and 'all' not in groups and any(c is not None and not any(c in g for g in lists) for c in classes):
        tags.add('a pixel with a class in no group')
    if len(groups) < 10 and lists and 'all' in groups:
        tags.add('`all` beside a list')
    for g, (m, weight, part), of_images in zip(groups, got['groups'], got['figures']):
        kind = '`all`' if g == 'all' else 'a list'
        if n:
            tags.add(f'{kind}, members: {size_name(m)}')
            exact = Fraction(MILLION * weight, sum(weights))
            if m and part == 0:
                tags.add('a share of 0 with members')
            if exact < MILLION == part:
                tags.add('a share of 1,000,000 of a part')
            if exact % 1 == HALF:
                tags.add('a share with a half goes up')
            if kind == 'a list' and part == MILLION:
                tags.add('a list with all pixels')
        for t, (v, reason, k, of_known, known_share) in enumerate(of_images):
            tags.add(f'{kind}, reason {reason}')
            if not m:
                continue
            there = [i for i in range(n) if images[t][i] is not None and (g == 'all' or classes[i] in g and classes[i] is not None)]
            known = [i for i in there if lo <= images[t][i] <= hi]
            if reason == 3:
                tags.add('nothing known, ' + ('values outside the limits' if there else 'no values at all'))
                tags.add('nothing known, least is ' + ('0' if least == 0 else 'above 0'))
                continue
            if len(known) < len(there):
                tags.add('some values outside the limits, some inside')
            if k == m and least == MILLION:
                tags.add('all known and least 1,000,000')
            if of_known * MILLION == least * weight and k < m:
                tags.add('least is met exactly by a part')
            if reason == 4:
                if of_known * MILLION >= (least - 1) * weight:
                    tags.add('reason 4, and not with one millionth less')
                if known_share == least:
                    tags.add('reason 4 with a known share equal to least')
                continue
            if of_known * MILLION < (least + 1) * weight and k < m:
                tags.add('reason 0, and not with one millionth more')
            tags.add('the mean of ' + ('one value' if k == 1 else 'two values' if k == 2 else 'more values'))
            tags.add('the mean is ' + ('below 0' if v < 0 else '0' if v == 0 else 'above 0'))
            exact = Fraction(sum(weights[i] * images[t][i] for i in known) * q['a'], of_known * q['b'])
            if exact % 1 == HALF:
                tags.add('a mean with a half ' + ('above' if exact > 0 else 'below') + ' 0 goes up')
            if len({weights[i] for i in known}) > 1 and 2 * abs(sum(images[t][i] * (weights[i] * k - of_known) for i in known)) > of_known * k:
                tags.add('the weights change the mean by more than a half')
            if abs(v) == 10**22:
                tags.add('the largest or the smallest mean, 10^22')


GROUPS_CASES = [
    'no pixel', 'pixels: 1', 'pixels: 2', 'pixels: more', '1,000 pixels', 'images: 0', 'images: 1', 'images: 2', 'images: more',
    '1,000 images', 'groups: 1', 'groups: 2', 'groups: more', '300 groups', *both_ends('lo', -TOP, TOP), *both_ends('hi', -TOP, TOP),
    'lo is hi', *both_ends('least', 0, MILLION), *both_ends('a', 1, 10**9), *both_ends('b', 1, 10**12), *both_ends('a weight', 1, 10**12),
    *both_ends('the class of a pixel', 0, 255), 'open: no pixel', 'open: some pixels', 'open: all pixels', *both_ends('a value', -TOP, TOP),
    'the value -9999', 'a value one below lo', 'a value at lo', 'a value at hi', 'a value one above hi', *both_ends('the length of a list', 1, 256),
    'a class twice in a list', *both_ends('a class in a list', 0, 255), 'a pixel in two groups with lists', 'a pixel with a class in no group',
    '`all` beside a list', *[f'{g}, members: {m}' for g in ('`all`', 'a list') for m in ('0', '1', '2', 'more') if (g, m) != ('`all`', '0')],
    'a share of 0 with members', 'a share of 1,000,000 of a part', 'a share with a half goes up', 'a list with all pixels',
    *[f'{g}, reason {n}' for g in ('`all`', 'a list') for n in range(5) if (g, n) != ('`all`', 2)],
    'nothing known, values outside the limits', 'nothing known, no values at all', 'nothing known, least is 0', 'nothing known, least is above 0',
    'some values outside the limits, some inside', 'all known and least 1,000,000', 'least is met exactly by a part',
    'reason 4, and not with one millionth less', 'reason 4 with a known share equal to least', 'reason 0, and not with one millionth more',
    'the mean of one value', 'the mean of two values', 'the mean of more values', 'the mean is below 0', 'the mean is 0', 'the mean is above 0',
    'a mean with a half above 0 goes up', 'a mean with a half below 0 goes up', 'the weights change the mean by more than a half',
    'the largest or the smallest mean, 10^22']

LONG = {}                         # lists of millions of equal numbers, made once each


def long(v, n):
    if (v, n) not in LONG:
        LONG[v, n] = [v] * n
    return LONG[v, n]


def with_pixels(q):
    """At least one pixel and one image, so that an entry can be spoiled. Lists are new ones."""
    q['groups'] = [g if g == 'all' else list(g) for g in q['groups']]
    if not q['weights']:
        q.update(weights=[1], classes=[8], images=[[3] for _ in q['images']])
    q['images'] = q['images'] or [[3] * len(q['weights'])]


def spoil_value(v):
    def change(r, q):
        with_pixels(q)
        k = r.randrange(len(q['images']))
        image = list(q['images'][k])
        image[r.randrange(len(image))] = v
        q['images'] = q['images'][:k] + [image] + q['images'][k + 1:]
    return change


def value_in_no_group(r, q):
    q.update(weights=[1, 2], classes=[5, r.choice([M, 6])], groups=[[5]], images=[[1, r.choice([-TOP - 1, TOP + 1])]])


def spoil_pixel(name, v):
    def change(r, q):
        with_pixels(q)
        put_in(name, v)(r, q)
    return change


def spoil_list(v):
    """In one of the groups, or in one more when there is none with an entry."""
    def change(r, q):
        groups = q['groups'] = list(q['groups'])
        places = [k for k, g in enumerate(groups) if g]
        if not places:
            groups.append([8, v])
            return
        k = r.choice(places)
        groups[k] = [8, v] if groups[k] == 'all' else [*groups[k][:-1], v]
    return change


def put_list(entries):
    def change(r, q):
        k = r.randrange(len(q['groups']))
        q['groups'] = q['groups'][:k] + [entries] + q['groups'][k + 1:]
    return change


def many_pixels(n, images, weight=1):
    def change(r, q):
        q.update(weights=long(weight, n), classes=long(8, n), images=[long(1, n)] * images)
    return change


def many_images(r, q):
    q['images'] = [[r.choice([M, 4]) for _ in q['weights']]] * 1_001


def lo_above_hi(r, q):
    q['hi'] = draw(r, -TOP, TOP - 1, (0, 4))
    q['lo'] = q['hi'] + 1


GROUPS_FAULTS = [
    ('Size', '10,000,001 pixels', many_pixels(10_000_001, 0)), ('Size', '1,000,001 pixels and 1,000 images', many_pixels(1_000_001, 1_000)),
    ('Size', 'no group', put(groups=[])), ('Size', '301 groups', put(groups=['all'] * 301)), ('Size', '1,001 images', many_images),
    ('Size', 'a list without an entry', put_list([])), ('Size', 'a list of 257 entries', put_list([*range(256), 7])),
    ('Weight', 'a weight 0', spoil_pixel('weights', 0)), ('Weight', 'a weight 10^12 + 1', spoil_pixel('weights', 10**12 + 1)),
    ('Weight', '10,000,000 pixels and 100 images are allowed, but a weight 0', many_pixels(10_000_000, 100, 0)),
    ('Weight', '1,000,000 pixels and 1,000 images are allowed, but a weight 0', many_pixels(1_000_000, 1_000, 0)),
    *[('Class', f'a pixel of class {c}', spoil_pixel('classes', c)) for c in (-1, 256)],
    *[('Class', f'a class {c} in a list', spoil_list(c)) for c in (-1, 256)],
    ('Limits', 'lo -10^13 - 1', put(lo=-TOP - 1)), ('Limits', 'hi 10^13 + 1', put(hi=TOP + 1)), ('Limits', 'lo is hi + 1', lo_above_hi),
    ('Limits', 'lo and hi are 10^13 + 1', put(lo=TOP + 1, hi=TOP + 1)), ('Limits', 'lo and hi are -10^13 - 1', put(lo=-TOP - 1, hi=-TOP - 1)),
    ('Value', 'a value 10^13 + 1', spoil_value(TOP + 1)), ('Value', 'a value -10^13 - 1', spoil_value(-TOP - 1)),
    ('Value', 'a value of a pixel in no group', value_in_no_group), *beyond_ends('Least', 'least', 0, MILLION),
    *beyond_ends('Scale', 'a', 1, 10**9), *beyond_ends('Scale', 'b', 1, 10**12)]
NOT_IN_PAIRS = ('pixels and', '10,000,001', '10,000,000 pixels', 'in no group', 'no group', '`wanted` without')     # a second fault has no place there


# ------------------------------------------------ rings around a point

EAST, NORTH = 180 * NANO, 60 * NANO
STATES = [(c, height, h) for c in ('wanted', 'not wanted', 'missing') for height in ('lower', 'equal', 'higher', 'missing') for h in ('there', 'missing')
          if (h == 'there' or height in ('lower', 'missing'))]


def make_rings(r, turn):
    straight = turn % 3 > 0                              # circles that pass through places of whole units
    kx, ky = (100_000_000, r.choice([100_000_000, 50_000_000])) if straight else [r.choice([1, 112_000_000, draw(r, 1, 112_000_000), 60_000_000]) for _ in 'xy']
    inner = draw(r, 0, 10_000_000, (0, 0, 50_000, 50_000, 7))
    step = draw(r, 1, 10_000_000, (50_000, 50_000, 5, 1000))
    R = draw(r, 1, 255, (1, 2, 3, 29)) if turn % 10 else 255
    h = r.choice([M, M, M, -100_000, 1_000_000, 1_000, 1_000, 1_000, 0])
    px = r.choice([0, 0, -EAST, EAST, 77 * NANO + 5, r.randint(-EAST, EAST)])
    py = r.choice([0, 0, -NORTH, NORTH, 13 * NANO + 7, r.randint(-NORTH, NORTH)])
    wanted = r.choice([[8, 9, 10, 11], [8, 9, 10, 11], [8], [8, 8], [0, 8], [255, 8], [r.randrange(1, 255)] * 255 + [8]])
    near_h = 1_000 if h is None else h
    pixels = []
    for j in range(r.choice([1, 3, 6, 6, 9]) if turn % 30 else 0):
        k = r.choice([0, 0, 1, R - 1, R, R, R, r.randint(0, R)])       # the circle that the pixel lies on or beside
        circle = inner + k * step
        along_x, along_y = circle * NANO // kx, circle * NANO // ky
        dx, dy = r.choice([(along_x, 0), (0, along_y), (along_x * 3 // 5, along_y * 4 // 5), (along_x * 4 // 5, along_y * 3 // 5), (0, 0),
                           (r.randint(0, along_x), 0), (r.randint(0, along_x), r.randint(0, along_y))])
        if r.random() < 0.5:
            dx, dy = (dx + r.choice([-1, 1]), dy) if dx >= dy else (dx, dy + r.choice([-1, 1]))
        x, y = (px + dx, px - dx), (py + dy, py - dy)
        x, y = [v for v in x if abs(v) <= EAST], [v for v in y if abs(v) <= NORTH]
        x, y = r.choice(x or [-px, EAST, -EAST]), r.choice(y or [NORTH, -NORTH])
        if abs(px) == EAST and r.random() < 0.15:
            x = -px
        c, height, _ = STATES[(turn * 7 + j) % len(STATES)] if r.random() < 0.6 else ('wanted', 'lower', 0)
        c = {'wanted': r.choice(wanted), 'not wanted': r.choice([v for v in (0, 6, 255) if v not in wanted]), 'missing': M}[c]
        height = {'lower': r.choice([near_h - 1, near_h - 1, -100_000]), 'equal': near_h,
                  'higher': r.choice([near_h + 1, 1_000_000]), 'missing': M}[height]
        pixels.append((x, y, c, height and max(-100_000, min(1_000_000, height))))
    return {'px': px, 'py': py, 'h': h, 'kx': kx, 'ky': ky, 'inner': inner, 'step': step, 'R': R, 'wanted': wanted, 'pixels': pixels}


def look_at_rings(tags, q, got):
    for name, low, high in (('px', -EAST, EAST), ('py', -NORTH, NORTH), ('h', -100_000, 1_000_000), ('kx', 1, 112_000_000), ('ky', 1, 112_000_000),
                            ('inner', 0, 10_000_000), ('step', 1, 10_000_000), ('R', 1, 255)):
        ends(tags, name, q[name], low, high)
    px, py, h, inner, step, R, wanted = (q[name] for name in ('px', 'py', 'h', 'inner', 'step', 'R', 'wanted'))
    ends(tags, 'the length of `wanted`', len(wanted), 1, 256)
    if len(set(wanted)) < len(wanted):
        tags.add('a class twice in `wanted`')
    for c in wanted:
        ends(tags, 'a class in `wanted`', c, 0, 255)
    if q['kx'] != q['ky']:
        tags.add('kx is not ky')
    tags.add('no pixel' if not q['pixels'] else 'one pixel' if len(q['pixels']) == 1 else 'several pixels')

    def ring_at(square):
        """How many circles the place lies beyond, counted one by one."""
        beyond = sum(square > ((inner + k * step) * NANO) ** 2 for k in range(R + 1))
        return beyond

    for (x, y, c, height), found in zip(q['pixels'], got['codes']):
        ends(tags, 'x', x, -EAST, EAST)
        ends(tags, 'y', y, -NORTH, NORTH)
        ends(tags, 'the class of a pixel', c, 0, 255)
        ends(tags, 'the height of a pixel', height, -100_000, 1_000_000)
        tags.add('the code is ' + ('missing' if found is None else '0' if found == 0 else 'a ring'))
        if found == 255:
            tags.add('the code is 255')
        if abs(x - px) == 2 * EAST:
            tags.add('on the other side of the 180th meridian')
        dx, dy = abs(x - px), abs(y - py)
        square = (dx * q['kx']) ** 2 + (dy * q['ky']) ** 2
        beyond = ring_at(square)
        inside = 1 <= beyond <= R or square == inner == 0
        if square == 0:
            tags.add('the point itself, inner ' + ('is 0' if inner == 0 else 'above 0'))
        for k in {0, 1, R - 1, R, beyond, beyond - 1} & {*range(R + 1)}:
            circle = ((inner + k * step) * NANO) ** 2
            where = 'the inner circle' if k == 0 else 'the last circle' if k == R else 'a circle between'
            if circle == square and square:
                tags.add(f'on {where}')
                if dx and dy:
                    tags.add('on a circle, not on an axis')
            closer = min((abs(dx - 1) * q['kx']) ** 2 + (dy * q['ky']) ** 2 if dx else square, (dx * q['kx']) ** 2 + (abs(dy - 1) * q['ky']) ** 2 if dy else square)
            if square > circle >= closer and square:
                tags.add(f'the first place beyond {where}')
            if square < circle <= min(((dx + 1) * q['kx']) ** 2 + (dy * q['ky']) ** 2, (dx * q['kx']) ** 2 + ((dy + 1) * q['ky']) ** 2):
                tags.add(f'the last place before {where}')
        turned = ring_at((dx * q['ky']) ** 2 + (dy * q['kx']) ** 2)
        if turned != beyond and inside:
            tags.add('in another ring, or none, if kx and ky were exchanged')
        state = ('missing' if c is None else 'wanted' if c in wanted else 'not wanted')
        its = 'missing' if height is None else 'there' if h is None else 'lower' if height < h else 'equal' if height == h else 'higher'
        if inside:
            tags.add(f'in a ring: class {state}, height {its}, h ' + ('missing' if h is None else 'there'))
        else:
            tags.add('in no ring, ' + ('something is missing' if None in (c, height, h) else 'nothing is missing'))
            tags.add('in no ring, ' + ('beyond the last' if beyond > R else 'before the first'))


RINGS_CASES = [
    *both_ends('px', -EAST, EAST), *both_ends('py', -NORTH, NORTH), *both_ends('h', -100_000, 1_000_000), *both_ends('kx', 1, 112_000_000),
    *both_ends('ky', 1, 112_000_000), *both_ends('inner', 0, 10_000_000), *both_ends('step', 1, 10_000_000), *both_ends('R', 1, 255),
    *both_ends('the length of `wanted`', 1, 256), 'a class twice in `wanted`', *both_ends('a class in `wanted`', 0, 255), 'kx is not ky',
    'no pixel', 'one pixel', 'several pixels', *both_ends('x', -EAST, EAST), *both_ends('y', -NORTH, NORTH), *both_ends('the class of a pixel', 0, 255),
    *both_ends('the height of a pixel', -100_000, 1_000_000), 'the code is missing', 'the code is 0', 'the code is a ring', 'the code is 255',
    'on the other side of the 180th meridian', 'the point itself, inner is 0', 'the point itself, inner above 0',
    *[f'{how} {where}' for how in ('on', 'the first place beyond', 'the last place before') for where in ('the inner circle', 'a circle between', 'the last circle')],
    'on a circle, not on an axis', 'in another ring, or none, if kx and ky were exchanged',
    *[f'in a ring: class {c}, height {"there" if (height, h) == ("lower", "missing") else height}, h {h}' for c, height, h in STATES],
    *[f'in no ring, {what}' for what in ('something is missing', 'nothing is missing', 'beyond the last', 'before the first')]]


def spoil_ring_pixel(place, v):
    def change(r, q):
        pixels = q['pixels'] = list(q['pixels']) or [(0, 0, 8, 5)]
        k = r.randrange(len(pixels))
        pixels[k] = (*pixels[k][:place], v, *pixels[k][place + 1:])
    return change


def many_ring_pixels(n, **more):
    def change(r, q):
        q.update(pixels=long((0, 0, 8, 5), n), **more)
    return change


RINGS_FAULTS = [
    ('Size', '10,000,001 pixels', many_ring_pixels(10_000_001)), *beyond_ends('Size', 'R', 1, 255), ('Size', '`wanted` without an entry', put(wanted=[])),
    ('Size', '`wanted` of 257 entries', put(wanted=[*range(256), 7])),
    ('Point', '10,000,000 pixels are allowed, but px is too large', many_ring_pixels(10_000_000, px=EAST + 1)),
    *beyond_ends('Point', 'px', -EAST, EAST), *beyond_ends('Point', 'py', -NORTH, NORTH), *beyond_ends('Degree', 'kx', 1, 112_000_000),
    *beyond_ends('Degree', 'ky', 1, 112_000_000), *beyond_ends('Ring', 'inner', 0, 10_000_000), *beyond_ends('Ring', 'step', 1, 10_000_000),
    *[('Position', f'x {v:,}', spoil_ring_pixel(0, v)) for v in (-EAST - 1, EAST + 1)],
    *[('Position', f'y {v:,}', spoil_ring_pixel(1, v)) for v in (-NORTH - 1, NORTH + 1)],
    *[('Class', f'a pixel of class {c}', spoil_ring_pixel(2, c)) for c in (-1, 256)],
    *[('Class', f'a class {c} in `wanted`', put_in('wanted', c)) for c in (-1, 256)], *beyond_ends('Height', 'h', -100_000, 1_000_000),
    *[('Height', f'a pixel of height {v:,}', spoil_ring_pixel(3, v)) for v in (-100_001, 1_000_001)]]


# ------------------------------------------------ both

KINDS = {                         # how to make one, how to look at it, its cases, its faults, the order of its refusals
    'groups': (make_groups, look_at_groups, GROUPS_CASES, GROUPS_FAULTS, ('Size', 'Weight', 'Class', 'Limits', 'Value', 'Least', 'Scale')),
    'rings': (make_rings, look_at_rings, RINGS_CASES, RINGS_FAULTS, ('Size', 'Point', 'Degree', 'Ring', 'Position', 'Class', 'Height'))}


def spoilers(kind):
    """What is built in to be refused: each fault, and each two refusals at once. An entry is
    the refusal that is expected, its name in the list of cases, and the faults to choose from."""
    faults, order = KINDS[kind][3:]
    plans = [(name, f'refused, {name}: {what}', [[f]]) for name, what, f in faults]
    small = {name: [f for other, what, f in faults if other == name and not any(w in what for w in NOT_IN_PAIRS)] for name in order}
    return plans + [(one, f'refused, {one} before {two}', [small[one], small[two]]) for one, two in combinations(order, 2)]


def questions(kind, seed, count):
    """Each question with its answer and the names of its cases."""
    make, look = KINDS[kind][:2]
    plans = spoilers(kind)
    share = 21 * len(plans) / 2000
    turn = 0                                             # counts the questions without a fault
    for i in range(count):
        r = random.Random(f'{seed} {kind} {i}')
        q, tags = make(r, turn), set()
        k = int(i * share)
        plan = plans[k % len(plans)] if int((i + 1) * share) > k else None
        turn += plan is None
        if plan:
            for faults in plan[2]:                       # in the order of the refusals: a later fault keeps the earlier
                r.choice(faults)(r, q)
        q = {'question': kind, **q}
        got = ia.answer(q)
        if plan:
            if got != {'refused': plan[0]}:
                sys.exit(f'{kind} {i}: {plan[1]} was built in, and the answer is {str(got)[:200]}')
            tags.add(plan[1])
        else:
            if 'refused' in got:
                sys.exit(f'{kind} {i}: refused with {got["refused"]} and no fault was built in')
            look(tags, q, got)
        yield q, got, tags


def cases(kind):
    return [*KINDS[kind][2], *[plan[1] for plan in spoilers(kind)]]


def too_long(q):
    return len(q.get('pixels', q.get('weights'))) * (1 + len(q.get('images', []))) > MILLION


def main():
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    few, left_out = [], 0
    for kind in arguments[2:] or KINDS:
        seen = Counter()
        for q, got, tags in questions(kind, seed, count):
            if '--write' in sys.argv:
                if too_long(q):
                    left_out += 1
                else:
                    print(json.dumps([q, got]))
            seen.update(tags)
        if '--write' in sys.argv:
            continue
        print(f'\n{kind}, {count:,} questions')
        names = cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = seen[name] * 2000 < 20 * count and name in names
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
            if low:
                few.append(name)
    if left_out:
        print(f'{left_out} questions with more than a million numbers are left out', file=sys.stderr)
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
