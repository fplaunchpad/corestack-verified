"""Made-up questions for evapotranspiration from stored trees, and what they reach.

    python made_up.py [SEED [COUNT]]
    python made_up.py SEED COUNT --write

Makes COUNT (default 2,000) questions and prints in how many of them each case occurs. It ends with an
error when a case of the list occurs in less than 20 of 2,000 questions, or when an answer of
stored_forest.py is not the one that is worked out here. With --write it prints instead one line of
JSON for each question, with its answer. A question depends only on the seed and its number.

For another program:

    made(seed, count)                 gives (question, cases, answer)
    questions(seed, count, answer)    gives (question, answer(question), cases)
    large(seed)                       gives (name, question, answer) for a few large forests

`made` and `large` use no other module: questions, cases and answers come from this file alone, in
another way than in stored_forest.py. The features are decimal numbers of 120 digits, with the root
taken by its digits. The weather is taken between the cells first along x and then along y. In a
tree the leaf is looked for from which the way back leads to node 0.
"""
import json
import random
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import isqrt

M = None
H = 43_200_000                                           # 12 hours
W, L, TIME, PLACE = 10**18, 10**9, 10**14, 10**12        # the ends of a weather number and a limit, a leaf, a time, a place. A leaf is not below 0
BILLION = 10**9
TINY = Decimal(10)**-60
CELLS = ('lower left', 'lower right', 'upper left', 'upper right')
RATIOS = {1: (5, 6), 2: (5, 4), 3: (3, 5), 5: (6, 5), 6: (5, 7)}


# ------------------------------------------------ the answers, worked out in another way

def with_digits(function):
    def inside(*arguments):
        with localcontext() as context:
            context.prec = 120
            return function(*arguments)
    return inside


def compared(u, v):
    """-1, 0 or 1. All numbers that are compared here are equal or more than 10^-60 apart: they are
    fractions with less than 45 digits below the line, or one is such a fraction and the other a root of a small number."""
    return 0 if abs(u - v) < TINY else -1 if u < v else 1


def features_of(pixel, quantities):
    """All 26, in billionths."""
    b = [None, *map(Decimal, pixel)]
    twice = 2 * b[5] + 1
    found = {0: (twice - (twice * twice - 8 * (b[5] - b[4])).sqrt()) / 2, 4: Decimal('1.5') * (b[5] - b[4]) / (b[5] + b[4] + Decimal('0.5')),
             7: sum(Decimal(c) * v for c, v in zip(('0.356', '0.130', '0.373', '0.085', '0.072'), b[1:])) / Decimal('1.016') - Decimal('0.018') / Decimal('1.016'), 8: Decimal('0.00341802') * b[8] + 149}
    for k, (i, j) in RATIOS.items():
        found[k] = Decimal(0) if b[i] == b[j] == 0 else 1 - 2 * b[j] / (b[i] + b[j])
    return [found[k] * BILLION for k in range(9)] + [Decimal(v.numerator) / Decimal(v.denominator) for v in quantities]


def between(place, cells, short):
    """The number at the pixel. Along a side the number moves in a straight line, and so it does from side to side."""
    x1, x2, y1, y2, x, y = place
    if M not in cells:
        right, up = Fraction(x - x1, x2 - x1), Fraction(y - y1, y2 - y1)
        lower, upper = (one + (other - one) * right for one, other in (cells[:2], cells[2:]))
        return lower + (upper - lower) * up
    counting = [i for i in range(4) if not (x == x2 and i in (0, 2) or x == x1 and i in (1, 3) or y == y2 and i < 2 or y == y1 and i > 1)]
    those = [i for i in counting if cells[i] is not M]
    if not those or short == 'none' and len(those) < len(counting):
        return M
    sizes = {i: abs(x - (x1, x2)[1 - i % 2]) * abs(y - (y1, y2)[1 - i // 2]) for i in those}
    return sum(cells[i] * sizes[i] for i in those) / sum(sizes.values())


def leaf_of(tree, features):
    """The leaf from which the way back leads to node 0, and the splits on this way."""
    before = {}                                          # node -> the splits that send the pixel to it
    for i, node in enumerate(tree):
        if len(node) == 4:
            k, limit, first, second = node
            before.setdefault(second if compared(features[k], Decimal(limit)) > 0 else first, []).append(i)
    found = []
    ways = [[0]] + [[]] * (len(tree) - 1)                # for each node the splits before it that are reached
    reached = [True] + [False] * (len(tree) - 1)
    for i in range(1, len(tree)):
        ways[i] = [j for j in before.get(i, ()) if reached[j]]
        reached[i] = bool(ways[i])
    for i, node in enumerate(tree):
        if len(node) == 1 and reached[i]:
            found.append(i)
    if len(found) != 1 or any(len(way) > 1 for way in ways):
        sys.exit(f'{len(found)} leaves for one pixel')
    at, path = found[0], []
    while at:
        at = ways[at][0]
        path.append(at)
    return found[0], path[::-1]


def weather_of(q):
    """The images of the 24 hours, and the quantities at the pixel in billionths."""
    of_the_day = [quantities for t, quantities in q['images'] if -H <= t - q['time'] <= H - 1]
    found, cells = [], []
    for k in range(17):
        four = []
        for cell in range(4):
            those = [quantities[k][cell] for quantities in of_the_day if quantities[k][cell] is not M]
            four.append(Fraction(sum(those), len(those)) if those else M)
        cells.append(four)
        found.append(between(q['place'], four, q['short']))
    return of_the_day, found, cells


@with_digits
def expected(q):
    zones, forests = q['zones'], q['forests']
    of_the_day, quantities, cells = weather_of(q)
    model = [trees for zone, trees in forests if zones and zone == zones[0]]
    held = [reason for reason, holds in ((1, not zones), (2, zones and not model), (3, M in q['pixel']), (4, not of_the_day), (5, of_the_day and M in quantities)) if holds]
    seen = {'held': held, 'day': len(of_the_day), 'quantities': quantities, 'cells': cells}
    if held:
        return {'answer': [M, held[0], zones[0] if zones else M]}, seen
    features = features_of(q['pixel'], quantities)
    leaves, paths = zip(*(leaf_of(tree, features) for tree in model[0]))
    x = Decimal(sum(tree[i][0] for tree, i in zip(model[0], leaves))) / len(leaves) * q['a'] / q['b'] + Decimal('0.5')
    whole = x.to_integral_value()
    side = compared(x, whole)
    seen.update(features=features, paths=paths, half=side == 0, trees=model[0])
    return {'answer': [int(whole) - (side < 0), 0, zones[0]]}, seen


# ------------------------------------------------ the questions

SMOOTH = sorted(2**i * 5**j for i in range(18) for j in range(8) if 2**i * 5**j <= 131_070)


def beside(r, v):
    """A number that has a sum with v that divides a power of ten, so that their ratio ends soon."""
    return r.choice([s - v for s in SMOOTH if 0 <= s - v <= 65_535])


def make_pixel(r, turn):
    how = ('even', 'root', 'root', 'four', 'zero', 'zero', 'plain', 'small', 'four', 'near')[turn % 10] if turn % 20 not in (2, 7, 12) else 'near' if turn % 20 != 12 or turn % 3 else 'root'
    top = {'small': 40, 'zero': 40}.get(how, 65_535)
    b = [0] + [r.randint(0, top) for _ in range(7)]
    if how == 'even':
        b[5] = r.choice([0, 3_000, r.randint(1, 60_000)])
        b[3], b[4], b[6], b[7] = (beside(r, b[5]) for _ in range(4))
    if how == 'root':                                    # the root is 2·B5 - 1 + 2j, and feature 0 is 1 - j
        b[5], j = r.randint(1, r.choice([20, 9_000])), r.choice([0, 1, 2, 3])
        b[4] = j * (2 * b[5] - 1 + j) // 2
    if how == 'near':                                    # feature 0 is within 10^-12 of a billionth, and is none
        b[5] = r.randint(10_000, 65_535)
        while True:
            b[4] = r.randint(0, 65_535)
            under = ((2 * b[5] - 1)**2 + 8 * b[4]) * 10**30          # the root in parts of 10^15
            rest = isqrt(under) % (2 * 10**6)
            if (rest < 1_500 if turn // 20 % 2 else 2 * 10**6 - rest < 1_500) and isqrt(under)**2 != under:
                break
    if how == 'four':                                    # 2 (B5 + B4) + 1 is a power of 5, or three times one
        both = r.choice([12, 62, 312, 1_562, 7_812, 39_062, 7, 37, 187, 937, 4_687, 23_437])
        b[5] = r.randint(0, both)
        b[4] = both - b[5]
    if how == 'zero':
        b[5] = 0
        for i in (3, 4, 6, 7):
            b[i] = r.choice([0, 0, b[i]])
    if how == 'ends':
        b = [r.choice([0, 65_535]) for _ in b]
    if turn % 6:                                         # B1 so that feature 7 ends soon
        rest = 130 * b[2] + 373 * b[3] + 85 * b[4] + 72 * b[5] - 18
        start = r.randint(0, 65_535 - 127) if how not in ('small', 'zero') else 0
        b[1] = next(v for v in range(start, start + 127) if (356 * v + rest) % 127 == 0)
    return b[1:] + [r.choice([0, 65_535, 40_000, r.randint(0, 65_535), r.randint(0, 65_535)])]


def make_place(r, turn):
    far = r.choice([4, 4, 1_000, 2_500_000_000, 10**11])
    x1, y1 = (r.choice([0, r.randint(-far, far)]) for _ in 'xy')
    x2, y2 = (v + 4 * r.randint(1, max(1, far // 4)) for v in (x1, y1))
    if turn % 9 == 0:
        x1, x2 = r.choice([(-PLACE, PLACE), (-PLACE, x2), (x1, PLACE)])
        y1, y2 = r.choice([(-PLACE, PLACE), (y1, PLACE), (-PLACE, y2)])
    x, y = (r.choice([(v + w) // 2, v + (w - v) // 4, r.randint(v, w)]) for v, w in ((x1, x2), (y1, y2)))
    edge = turn % 16
    if edge in (0, 4, 5, 8):
        x = x1
    if edge in (1, 6, 7, 9):
        x = x2
    if edge in (2, 4, 6, 10):
        y = y1
    if edge in (3, 5, 7, 11):
        y = y2
    return [x1, x2, y1, y2, x, y]


OFFSETS = [[0], [0], [0], [-H], [H - 1], [-H, 0], [0, H], [-H - 1, 0], [-H - 1, -H, H - 1, H], [H - 1, H], [-H - 1, H], [-H, H - 1], [], [H], [-H - 1], [-2, -1, 0, 5], [-H - 1, -H]]


def make_weather(r, turn):
    """The time and the images, and the quantities with something missing."""
    offsets = OFFSETS[turn % len(OFFSETS)] if r.random() < 0.8 else sorted(r.sample(range(-2 * H, 2 * H), r.randint(1, 5)))
    time = r.choice([0, 1_700_000_000_000, r.randint(-TIME + 3 * H, TIME - 3 * H)])
    if r.random() < 0.1:
        time = r.choice([-TIME, TIME])
    offsets = [each for each in offsets if abs(time + each) <= TIME]
    images = []
    for each in offsets:
        quantities = []
        for k in range(17):
            size = r.choice([10, 10**6, 300 * BILLION, W])
            quantities.append([r.choice([W, -W, W, 0]) for _ in range(4)] if r.random() < 0.03 else [size // 16 * 16 // 16 * r.randint(-1, 1) if size == 10 else r.randint(-size, size) // 16 * 16 for _ in range(4)])
        images.append([time + each, quantities])
    chosen = []
    if images:
        for k in r.sample(range(17), r.choice([1, 1, 2])):
            chosen.append(k)
            cells = r.choice([[(turn + turn // 10) % 4]] * 26 + [r.sample(range(4), 2), r.sample(range(4), 3), r.sample(range(4), 3), range(4), range(4), range(4), r.sample(range(4), 3)])
            for quantities in ([r.choice(images)[1]] if r.random() < 0.3 else [each for _, each in images]):
                for cell in cells:
                    quantities[k][cell] = M
    return time, images, chosen


def grow(r, features, asked):
    """A tree of nodes that name each other: [number] or [feature, limit, first, second]. The side that
    the pixel takes goes on with the next feature of `asked`, and the other one ends soon."""
    def leaf():
        return [r.choice([r.randint(0, L), r.randint(0, 60 * 10**6), r.randint(0, 9), r.randint(0, 60 * 10**6), r.choice([L, L, 0, 0, 0])])]

    if not asked:
        return leaf()
    k = asked[0]
    f = features[k]
    whole = f.to_integral_value() if compared(f, f.to_integral_value()) == 0 else f.to_integral_value('ROUND_FLOOR')
    limit = int(whole) + r.choice([0, 0, 0, -1, -1, 1, 1])
    if r.random() < 0.12:
        limit = r.choice([-W, W, 0, r.randint(-W, W), int(whole) + r.randint(-10**10, 10**10)])
    if k == 0 and r.random() < 0.35:                     # far above the feature
        limit = int(whole) + r.randint(1, 10**r.randint(9, 17))
    if k == 0 and abs(f - f.to_integral_value()) < Decimal('0.001') and r.random() < 0.95:
        limit = int(f.to_integral_value())
    limit = max(-W, min(W, limit))
    going = grow(r, features, asked[1:])
    other = leaf() if r.random() < 0.7 else [r.randint(0, 25), r.randint(-10**12, 10**12), leaf(), leaf()]
    return [k, limit, other, going] if compared(f, Decimal(limit)) > 0 else [k, limit, going, other]


def as_table(r, root, lone=()):
    """The nodes with numbers, each after those that name it. `lone` are nodes that no node names."""
    named, nodes, stack = Counter(), {}, [root, *lone]
    while stack:
        node = stack.pop()
        if id(node) in nodes:
            continue
        nodes[id(node)] = node
        for to in node[2:] if len(node) == 4 else ():
            named[id(to)] += 1
            stack.append(to)
    order, ready, place = [], [], r.choice(['first', 'last', 'any'])
    ready.append(root)
    waiting = list(lone)
    while ready or waiting:
        if waiting and (not ready or order and r.random() < 0.3):
            ready.append(waiting.pop())
        node = ready.pop(0 if place == 'first' else -1 if place == 'last' else r.randrange(len(ready)))
        order.append(node)
        for to in node[2:] if len(node) == 4 else ():
            named[id(to)] -= 1
            if named[id(to)] == 0:
                ready.append(to)
    number = {id(node): i for i, node in enumerate(order)}
    return [list(node) if len(node) == 1 else [node[0], node[1], number[id(node[2])], number[id(node[3])]] for node in order]


@with_digits
def make(r, turn):
    pixel = make_pixel(r, turn)
    time, images, chosen = make_weather(r, turn // 10 + turn)
    q = {'pixel': pixel, 'time': time, 'images': images, 'place': make_place(r, turn // 3), 'zones': [], 'forests': [], 'short': r.choice(['none', 'leave', 'leave']) if chosen else r.choice(['none', 'leave']), 'a': 1, 'b': 1}
    quantities = [0 if v is M else v for v in weather_of(q)[1]]
    features = features_of(pixel, quantities)
    many = turn % 11 == 7
    count = r.choice([1, 1, 2, 2, 3, 5, 7, 9]) if not many else r.randint(100, 150)
    trees = []
    ks = [(5 * turn + 7 * i) % 26 for i in range(26)]
    halves = turn % 3 == 1 and (count == 2 or count % 2 and not many)
    for i in range(count):
        asked = ks[5 * i % 26:][:r.choice([0, 1, 4, 5, 6, 7, 8]) if not many else r.choice([0, 0, 1])]
        if chosen and i < 2 and turn % 10 % 7:                # else perhaps no tree asks for what is missing
            asked[:1] = [9 + k for k in chosen]
        elif chosen and turn % 10 % 7 == 0:
            asked = [k for k in asked if k - 9 not in chosen]
        if asked and i == 0:                             # what the pixel was made for
            asked[-1:] = {0: [r.choice([1, 5])], 1: [0, r.choice([1, 5])], 2: [0], 3: [4, 0], 4: r.sample(list(RATIOS), 3), 5: r.sample(list(RATIOS), 4), 6: [8], 7: [r.choice([1, 5, 6])] if turn % 20 == 17 else [0], 8: [4], 9: [0]}.get(turn % 10, asked[-1:])
        tree = as_table(r, grow(r, features, asked))
        if halves:                                       # the sum of the leaves is odd whichever they are
            tree = [[min(L - 1, node[0]) // 2 * 2 + (i == 0)] if len(node) == 1 else node for node in tree]
        trees.append(tree)
    zones = r.sample(range(1, 101), r.choice([1, 1, 2, 3, 5]))
    if r.random() < 0.04:
        zones = r.sample(range(1, 101), 20)
    if r.random() < 0.2:
        zones[0] = r.choice([1, 100])
        zones = list(dict.fromkeys(zones))
    others = [zone for zone in range(1, 101) if zone not in zones]
    forests = [[zones[0], trees]]
    small = lambda: [[[r.randint(0, L)]]] if r.random() < 0.5 else [[[r.randint(0, 25), r.randint(-W, W), 1, 2], [r.randint(0, L)], [r.randint(0, L)]]]
    for zone in zones[1:] + r.sample(others, 1 if r.random() < 0.9 else 19):
        if r.random() < 0.5 and len(forests) < 20 or len(zones) == 1 and r.random() < 0.1:
            forests.append([zone, small()])
    if r.random() < 0.05:                                # the most that are allowed
        forests += [[zone, small()] for zone in r.sample([zone for zone in range(1, 101) if zone not in [each for each, _ in forests]], 20 - len(forests))]
    r.shuffle(forests)
    q.update(zones=zones, forests=forests)
    q['a'], q['b'] = (count * r.choice([1, 3, 5]), 2) if halves and count % 2 else (1, 1) if halves else r.choice([(1, 1), (1, 10_000), (1, 7), (3, 10_000), (1, 10_000), (1_000, 1), (BILLION, 1), (1, BILLION), (1, BILLION), (1, BILLION), (1, BILLION), (BILLION, BILLION), (r.randint(1, BILLION), r.randint(1, BILLION))])
    if r.random() < 0.31:                                # what gives a question without a number, often two at once
        kinds = r.sample(['zones', 'forests', 'pixel', 'pixel'], r.choice([1, 2, 2, 2]))
        if 'pixel' in kinds:
            gone = r.sample(range(8), r.choice([1, 1, 2, 8]))
            q['pixel'] = [M if i in gone else v for i, v in enumerate(pixel)]
        if 'zones' in kinds:
            q['zones'] = []
        elif 'forests' in kinds:
            q['forests'] = [each for each in forests if each[0] != zones[0]] if r.random() < 0.7 else []
    return q


# ------------------------------------------------ the cases

NUMBERS = ('1', '2', '3 to 20', '100 or more')


def look(tags, q, found, seen):
    pixel, place = q['pixel'], q['place']
    for name, v, limits in (('a', q['a'], (1, BILLION)), ('b', q['b'], (1, BILLION)), ('the time', q['time'], (-TIME, TIME))):
        tags |= {f'{name} is {limit:,}' for limit in limits if v == limit}
    tags |= {f'a zone is {limit}' for limit in (1, 100) if limit in q['zones']}
    tags |= {f'a band is {limit:,}' for limit in (0, 65_535) if limit in pixel}
    tags |= {f'a place is {limit:,}' for limit in (-PLACE, PLACE) if limit in place}
    for name, count, limit in (('no weather image', len(q['images']), 0), ('20 zones', len(q['zones']), 20), ('no forest at all', len(q['forests']), 0), ('20 forests', len(q['forests']), 20)):
        if count == limit:
            tags.add(name)
    number, reason, zone = found['answer']
    tags.add(f'reason {reason}')
    tags |= {f'reasons {i} and {j} both hold' for i, j in combinations(seen['held'], 2)}
    if reason == 2 and any(each in q['zones'][1:] for each, _ in q['forests']):
        tags.add('reason 2, and a later zone has a forest')
    offsets = [t - q['time'] for t, _ in q['images']]
    if reason in (0, 5):
        tags |= {name for name, at in (('12 h and 1 ms before', -H - 1), ('12 h before', -H), ('at the time', 0), ('12 h less 1 ms after', H - 1), ('12 h after', H)) if at in offsets for name in [f'a weather image {name}']}
        tags.add('one weather image in the 24 hours' if seen['day'] == 1 else 'two or more weather images in the 24 hours')
    if reason == 5:
        asked = {node[0] - 9 for each, trees in q['forests'] if each == zone for tree in trees for node in tree if len(node) == 4}
        if not any(v is M and k in asked for k, v in enumerate(seen['quantities'])):
            tags.add('reason 5, and no tree asks for what is missing')
    if reason == 4 and offsets:
        tags.add('images, but none in the 24 hours')
        tags |= {f'none in the 24 hours, with one {name}' for name, at in (('12 h and 1 ms before', -H - 1), ('12 h after', H)) if at in offsets}
    x1, x2, y1, y2, x, y = place
    sides = [name for name, holds in (('left', x == x1), ('right', x == x2), ('lower', y == y1), ('upper', y == y2)) if holds]
    if reason in (0, 5):
        tags.add('the pixel is ' + ('inside' if not sides else f'on the {sides[0]} edge' if len(sides) == 1 else f'on a centre, {sides[1]} {sides[0]}'))
        counting = [not (x == (x2, x1)[i % 2] or y == (y2, y1)[i // 2]) for i in range(4)]
        asked = {tree[i][0] - 9 for tree, path in zip(seen['trees'], seen['paths']) for i in path} if reason == 0 else set()
        for k, (value, cells) in enumerate(zip(seen['quantities'], seen['cells'])):
            gone = [i for i in range(4) if cells[i] is M]
            for i in gone:
                if not counting[i]:
                    if value is not M and k in asked:
                        tags.add('a cell without a number has the weight 0, and a tree asks for the quantity')
                elif q['short'] == 'none':
                    tags.add(f'the {CELLS[i]} cell has no number, `none`')
                elif value is not M and k in asked:
                    tags.add(f'the {CELLS[i]} cell has no number, `leave`, and a tree asks for the quantity')
            if q['short'] == 'leave' and value is M:
                tags.add('no cell that counts has a number, `leave`' + (', and one with the weight 0 has' if len(gone) < 4 else ''))
            for i in range(4):
                those = [quantities[k][i] is M for t, quantities in q['images'] if -H <= t - q['time'] < H]
                if any(those) and not all(those) and k in asked:
                    tags.add('a cell has a number in some images and not in others, and a tree asks for the quantity')
    if reason:
        return
    tags.add('the answer is ' + ('above 0' if number else '0'))
    if seen['half']:
        tags.add('an exact half')
    if len(q['zones']) > 1 and any(each == q['zones'][1] for each, _ in q['forests']):
        tags.add('the second zone has a forest too')
    if q['forests'][0][0] != zone:
        tags.add('the forest of the first zone is not the first forest')
    count = len(seen['trees'])
    tags.add('trees: ' + NUMBERS[0 if count == 1 else 1 if count == 2 else 2 if count <= 20 else 3])
    for tree, path in zip(seen['trees'], seen['paths']):
        splits = [node for node in tree if len(node) == 4]
        tags |= {name for name, holds in (
            ('a tree of one leaf', len(tree) == 1), ('a way of five splits or more', len(path) >= 5),
            ('the second node of a split has the smaller number', any(node[2] > node[3] for node in splits)), ('the way goes to a node that is not the next one', any(tree[i][2] != i + 1 for i in path)),
            ('a leaf is 0', [0] in tree), (f'a leaf is {L:,}', [L] in tree), (f'a limit is {-W:,}', any(node[1] == -W for node in splits)), (f'a limit is {W:,}', any(node[1] == W for node in splits))) if holds}
        for i in path:
            k, limit = tree[i][:2]
            away = seen['features'][k] - limit
            side = compared(away, Decimal(0))
            if side == 0:
                tags.add(f'feature {k} is at its limit')
            elif abs(away) <= 1:
                tags.add(f'feature {k} is above its limit by a billionth or less' if side > 0 else f'feature {k} is below its limit by a billionth or less')
            if k in RATIOS and pixel[RATIOS[k][0] - 1] == pixel[RATIOS[k][1] - 1] == 0:
                tags.add(f'feature {k} is 0 : 0')
                if abs(limit) <= 1:
                    tags.add('0 : 0 with a limit of 0, 1 or -1 billionths')
            if k == 0:
                under = (2 * pixel[4] - 1)**2 + 8 * pixel[3]
                whole = isqrt(under)**2 == under
                tags.add('the root is whole' if whole else 'the root is not whole')
                if abs(away) <= 1 and not whole:
                    tags.add('the root is not whole, and the limit is within a billionth')
                    if abs(away) < Decimal('0.001'):
                        tags.add(f'the root is not whole, and nearer than 10^-12 to the limit, feature 0 is {"above" if side > 0 else "below"} it')
                s = (2 * pixel[4] + 1) * BILLION - 2 * limit
                tags.add('feature 0: s is ' + ('above 0' if s > 0 else '0 or below'))
                if s < 0 and s * s > under * BILLION**2:
                    tags.add('feature 0: s is below 0, and its square is larger than the number below the root')


CASES = [
    'reason 5, and no tree asks for what is missing', *[f'the root is not whole, and nearer than 10^-12 to the limit, feature 0 is {side} it' for side in ('above', 'below')],
    'a is 1', f'a is {BILLION:,}', 'b is 1', f'b is {BILLION:,}', f'the time is {-TIME:,}', f'the time is {TIME:,}', 'a zone is 1', 'a zone is 100', 'a band is 0', 'a band is 65,535', f'a place is {-PLACE:,}', f'a place is {PLACE:,}',
    'no weather image', '20 zones', 'no forest at all', '20 forests', *[f'reason {i}' for i in range(6)], *[f'reasons {i} and {j} both hold' for i, j in ((1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5))],
    'reason 2, and a later zone has a forest', *[f'a weather image {name}' for name in ('12 h and 1 ms before', '12 h before', 'at the time', '12 h less 1 ms after', '12 h after')], 'one weather image in the 24 hours', 'two or more weather images in the 24 hours',
    'images, but none in the 24 hours', 'none in the 24 hours, with one 12 h and 1 ms before', 'none in the 24 hours, with one 12 h after', 'the pixel is inside', *[f'the pixel is on the {side} edge' for side in ('left', 'right', 'lower', 'upper')],
    *[f'the pixel is on a centre, {cell}' for cell in CELLS], *[f'the {cell} cell has no number, `none`' for cell in CELLS], *[f'the {cell} cell has no number, `leave`, and a tree asks for the quantity' for cell in CELLS],
    'a cell without a number has the weight 0, and a tree asks for the quantity', 'no cell that counts has a number, `leave`', 'no cell that counts has a number, `leave`, and one with the weight 0 has', 'a cell has a number in some images and not in others, and a tree asks for the quantity',
    'the answer is above 0', 'the answer is 0', 'an exact half', 'the second zone has a forest too', 'the forest of the first zone is not the first forest', *[f'trees: {name}' for name in NUMBERS],
    'a tree of one leaf', 'a way of five splits or more', 'the second node of a split has the smaller number', 'the way goes to a node that is not the next one',
    'a leaf is 0', f'a leaf is {L:,}', f'a limit is {-W:,}', f'a limit is {W:,}', *[f'feature {k} is {what}' for k in range(26) for what in ('at its limit', 'above its limit by a billionth or less', 'below its limit by a billionth or less')],
    *[f'feature {k} is 0 : 0' for k in RATIOS], '0 : 0 with a limit of 0, 1 or -1 billionths', 'the root is whole', 'the root is not whole', 'the root is not whole, and the limit is within a billionth', 'feature 0: s is above 0', 'feature 0: s is 0 or below',
    'feature 0: s is below 0, and its square is larger than the number below the root']


# ------------------------------------------------ faults

def put(**arguments):
    return lambda r, q: q.update(arguments)


def one_of(*changes):
    return lambda r, q: r.choice(changes)(r, q)


def many_images(r, q):
    q['images'] = [[i, [[0] * 4] * 17] for i in range(101)]


def band(v):
    def change(r, q):
        q['pixel'][r.randrange(8)] = v
    return change


def times(*offsets):
    """Images at these times, from the time of the pixel."""
    def change(r, q):
        q['images'] = [[max(-TIME, min(TIME - 5, q['time'])) + each, [[r.randint(-9, 9)] * 4 for _ in range(17)]] for each in offsets]
    return change


def image_out(v):
    def change(r, q):
        q['images'] = [[v, [[0] * 4 for _ in range(17)]]]
    return change


def weather(v, offset):
    def change(r, q):
        times(offset)(r, q)
        if abs(q['images'][0][0]) > TIME:
            q['images'][0][0] = q['time']
        q['images'][0][1][r.randrange(17)][r.randrange(4)] = v
    return change


def beside_time(v, out):
    """For images or a time that are to be refused: a number out of range in an image that is there or, with
    `out`, in one more that is a day or more away from the pixel and from the others."""
    def change(r, q):
        if out or not q['images']:
            quantities = [[0] * 4 for _ in range(17)]
            last = max([q['time'], *(t for t, _ in q['images'])])
            if not out:
                q['images'].append([max(-TIME, min(TIME, q['time'])), quantities])
            elif last <= TIME - 2 * H:
                q['images'].append([last + 2 * H, quantities])
            else:
                q['images'].insert(0, [min([q['time'], *(t for t, _ in q['images'])]) - 2 * H, quantities])
        else:
            quantities = r.choice(q['images'])[1]
        quantities[r.randrange(17)][r.randrange(4)] = v
    return change


def place(change):
    def inside(r, q):
        x1, x2, y1, y2, x, y = q['place']
        q['place'] = change(x1, x2, y1, y2, x, y)
    return inside


def zone_twice(r, q):
    q['zones'] = [q['zones'][0], q['zones'][0]] if q['zones'] and len(q['zones']) < 20 else [5, 5]


def forest_twice(r, q):
    """Two forests of one zone. What is wrong in the first one stays."""
    q['forests'] = q['forests'][:19] or [[7, [[[1]]]]]
    q['forests'].append([q['forests'][0][0], [[[r.randint(1, 2)]]]])


def forest_zone(v):
    return lambda r, q: q.update(forests=[*q['forests'][:19], [v, [[[1]]]]])


def tree(change, other=False):
    """A tree of two splits that is changed, in the forest of the first zone or in another one."""
    def inside(r, q):
        k = lambda: r.randint(0, 25)
        its = [[k(), 0, 1, 2], [k(), r.randint(-W, W), 3, 4], [r.randint(0, L)], [5], [6]]
        zone = q['zones'][0] if q['zones'] else 7
        trees = change(r, its)
        q['forests'] = [[zone, [[[1]], *trees] if 0 < len(trees) < 1_000 else trees]]
        if other:
            q['forests'] = [[zone, [[[1]]]], [zone % 100 + 1, trees]]
    return inside


def node(i, **more):
    """Node i with other members: 0 its feature or number, 1 its limit, 2 and 3 its nodes."""
    def change(r, its):
        for member, v in more.items():
            its[i][int(member[1])] = v
        return [its]
    return change


def some(r, depth, least=0):
    """A tree of nodes that name each other, with `least` splits or more on one way."""
    if least <= 0 and (depth == 0 or r.random() < 0.4):
        return [r.randint(0, 60 * 10**6)]
    its = [some(r, depth - 1, least - 1), some(r, depth - 1)]
    r.shuffle(its)
    return [r.randint(0, 25), r.randint(-10**10, 10**10), *its]


def splits_of(node):
    return [node, *splits_of(node[2]), *splits_of(node[3])] if len(node) == 4 else []


def damaged(how, lost=False):
    """A whole tree with one damage. With `lost` the node that is replaced stays in the table, and nobody
    names it. So the table has as many names as a whole one."""
    def change(r, its):
        root, lone = some(r, 4, 2), []
        if how == 'one split':                           # it names a node twice
            split, to = r.choice(splits_of(root)), r.choice([2, 3])
            lone = [split[to]] if lost else []
            split[to] = split[5 - to]
        if how == 'two splits':                          # the second names a node that is further down on its other side
            up = r.choice([split for split in splits_of(root) if len(split[2]) == 4 or len(split[3]) == 4])
            to = 2 if len(up[3]) == 4 and (len(up[2]) == 1 or r.random() < 0.5) else 3
            lone = [up[to]] if lost else []
            up[to] = r.choice(r.choice(splits_of(up[5 - to]))[2:])
        if how == 'leaf':
            lone = [[r.randint(0, 9)] for _ in range(r.choice([1, 1, 2]))]
        if how == 'part':
            lone = [some(r, 3, 1)]
        return [as_table(r, root, lone)]
    return change


def loop(r, its):
    """Behind a whole tree a part of 1 to 3 splits in a ring, with a leaf at each. Each node but node 0 is named once."""
    n, size = len(its), r.choice([1, 1, 2, 3])
    ring = [[r.randint(0, 25), 0, *r.sample([n + (i + 1) % size, n + size + i], 2)] for i in range(size)]
    return [its + ring + [[r.randint(0, 9)] for _ in ring]]


def long_way(count, k):
    """`count` splits, each with a leaf as its first node and the next split as its second."""
    return [[k, 0, i + 1, i + 2] if i % 2 == 0 and i < 2 * count else [i] for i in range(2 * count + 1)]


FAULTS = [
    ('Size', '101 weather images', many_images), ('Size', '21 zones', put(zones=list(range(1, 22)))), ('Size', '21 forests', put(forests=[[i, [[[i]]]] for i in range(1, 22)])),
    ('Scene', 'a band is -1', band(-1)), ('Scene', 'a band is 65,536', band(65_536)),
    ('Time', 'the time of the pixel is out of range', one_of(put(time=-TIME - 1), put(time=TIME + 1))), ('Time', 'the time of a weather image is out of range', one_of(image_out(-TIME - 1), image_out(TIME + 1))),
    ('Time', 'two weather images have one time', one_of(times(0, 0), times(0, 1, 1))), ('Time', 'a weather image is before the one before it', one_of(times(1, 0), times(0, 2, 1))),
    ('Weather', f'a number is {-W - 1:,} or {W + 1:,}', one_of(weather(-W - 1, 0), weather(W + 1, 0))), ('Weather', 'the same in an image outside the 24 hours', one_of(weather(-W - 1, 2 * H), weather(W + 1, 2 * H))),
    ('Place', 'x1 = x2', place(lambda x1, x2, y1, y2, x, y: [x1, x1, y1, y2, x1, y])), ('Place', 'y1 = y2', place(lambda x1, x2, y1, y2, x, y: [x1, x2, y1, y1, x, y1])),
    ('Place', 'x1 > x2 or y1 > y2', one_of(place(lambda x1, x2, y1, y2, x, y: [x2, x1, y1, y2, x, y]), place(lambda x1, x2, y1, y2, x, y: [x1, x2, y2, y1, x, y]))),
    ('Place', 'the pixel is left or right of the centres', one_of(place(lambda x1, x2, y1, y2, x, y: [0, 4, y1, y2, -1, y]), place(lambda x1, x2, y1, y2, x, y: [0, 4, y1, y2, 5, y]))),
    ('Place', 'the pixel is below or above the centres', one_of(place(lambda x1, x2, y1, y2, x, y: [x1, x2, 0, 4, x, -1]), place(lambda x1, x2, y1, y2, x, y: [x1, x2, 0, 4, x, 5]))),
    ('Place', 'a centre is out of range', one_of(*(place(lambda *its, i=i: [*its[:i], (-1)**(i + 1) * (PLACE + 1), *its[i + 1:]]) for i in range(4)))),
    ('Zone', 'a zone is 0 or 101', one_of(put(zones=[0]), put(zones=[7, 101]))), ('Zone', 'a zone twice', zone_twice), ('Zone', 'two forests of one zone', forest_twice), ('Zone', 'the zone of a forest is 0 or 101', one_of(forest_zone(0), forest_zone(101))),
    ('Tree', 'no tree', tree(lambda r, its: [])), ('Tree', '1,001 trees', tree(lambda r, its: [[[1]]] * 1_001)), ('Tree', 'a tree without a node', tree(lambda r, its: [[]])),
    ('Tree', 'feature 26', one_of(tree(node(0, _0=26)), tree(node(1, _0=26)))), ('Tree', 'feature -1', one_of(tree(node(0, _0=-1)), tree(node(1, _0=-1)))),
    ('Tree', 'a limit is out of range', one_of(tree(node(0, _1=W + 1)), tree(node(1, _1=-W - 1)))), ('Tree', 'a leaf is -1', one_of(tree(node(2, _0=-1)), tree(node(4, _0=-1)), tree(lambda r, its: [[[-1]]]), tree(node(3, _0=-1), True))),
    ('Tree', f'a leaf is {L + 1:,}', one_of(tree(node(2, _0=L + 1)), tree(node(4, _0=L + 1)), tree(lambda r, its: [[[L + 1]]]), tree(node(3, _0=L + 1), True))),
    ('Tree', 'a split leads to itself', one_of(tree(node(1, _2=1)), tree(node(1, _3=1)), tree(node(0, _2=0)), tree(node(0, _3=0)))), ('Tree', 'a loop: a split leads to a node before it', one_of(tree(node(1, _2=0)), tree(node(1, _3=0)))),
    ('Tree', 'a split leads to a node that does not exist', one_of(tree(node(1, _2=5)), tree(node(1, _3=5)), tree(node(0, _3=1_000)))), ('Tree', 'a split leads to a node below 0', one_of(tree(node(1, _2=-1)), tree(node(0, _3=-1)))),
    *[('Tree', what, one_of(tree(change), tree(change), tree(change, True))) for what, change in (
        ('one split names a node twice', damaged('one split')), ('two splits name one node', damaged('two splits')), ('a leaf that nobody names', damaged('leaf')), ('a part that is cut off and whole in itself', damaged('part')),
        ('one split names a node twice, and nobody names another one', damaged('one split', True)), ('two splits name one node, and nobody names another one', damaged('two splits', True)), ('a part that is cut off and is a loop', loop))],
    ('Tree', 'a wrong tree in a forest that is not the model', one_of(tree(node(0, _0=26), True), tree(node(1, _3=1), True), tree(lambda r, its: [], True))),
    ('Tree', '100,001 nodes', tree(lambda r, its: [long_way(50_000, 8)])),
    ('Scale', 'a is 0 or 1,000,000,001', one_of(put(a=0), put(a=BILLION + 1))), ('Scale', 'b is 0 or 1,000,000,001', one_of(put(b=0), put(b=BILLION + 1)))]
ORDER = ('Size', 'Scene', 'Time', 'Weather', 'Place', 'Zone', 'Tree', 'Scale')


def plans():
    """What is built in to be refused, in 2,000 questions: (name, cases, changes in their order). For two
    neighbouring names each fault of the one is put beside each of the other, all of them once or more."""
    found = []
    for one, two in zip(ORDER, ORDER[1:]):
        first, second = ([fault for fault in FAULTS if fault[0] == name] for name in (one, two))
        both = [(x, y) for x in first for y in second]
        for i in range(max(21, len(both))):
            (_, this, change), (_, that, other) = both[i % len(both)]
            changes = other, change
            if one == 'Time':                            # the number goes into an image that is there
                changes = change, beside_time(sign_of(i) * (W + 1), 'outside' in that)
            found.append((one, (f'refused, {one} before {two}', f'refused, {one}: {this}', f'{one}: {this}, and {two}: {that}'), changes))
    for name, what, change in FAULTS:
        tag = f'refused, {name}: {what}'
        found += [(name, (tag,), (change,))] * (21 - sum(tag in tags for _, tags, _ in found))
    random.Random(1).shuffle(found)
    return found


def sign_of(i):
    return 1 if i % 3 else -1


PLANS = plans()
REFUSED = list(dict.fromkeys(tag for _, tags, _ in PLANS for tag in tags if tag.startswith('refused')))
PAIRS = list(dict.fromkeys(tag for _, tags, _ in PLANS for tag in tags if not tag.startswith('refused')))      # each occurs once or more
ALL_CASES = CASES + REFUSED


def made(seed, count):
    refused = accepted = 0
    for turn in range(count):
        r = random.Random(f'{seed} {turn}')
        spoiled = (turn + 1) * len(PLANS) // 2_000 > turn * len(PLANS) // 2_000
        q = make(r, turn if spoiled else accepted)
        if spoiled:
            name, tags, changes = PLANS[refused % len(PLANS)]
            refused += 1
            for change in changes:
                change(r, q)
            yield {'question': 'forest', **q}, set(tags), {'refused': name}
            continue
        accepted += 1
        tags = set()
        found, seen = expected(q)
        with localcontext() as context:
            context.prec = 120
            look(tags, q, found, seen)
        yield {'question': 'forest', **q}, tags, found


def questions(seed, count, answer=None):
    if answer is None:
        from stored_forest import answer
    for q, tags, _ in made(seed, count):
        yield q, answer(q), tags


def large(seed):
    r = random.Random(f'large {seed}')
    q = {'pixel': [9_000, 9_500, 10_500, 11_000, 17_000, 14_000, 11_500, 44_000], 'time': 1_700_000_000_000, 'images': [[1_700_000_000_000 + 900_000 * (i - 50), [[r.randint(-300 * BILLION, 300 * BILLION) for _ in range(4)] for _ in range(17)]] for i in range(100)],
         'place': [0, 250_000_000, 0, 250_000_000, 71_234_567, 180_000_001], 'zones': [8, 3], 'short': 'leave', 'a': 1, 'b': 10_000}
    limits = [(-10**10, 10**10), *[(-BILLION, BILLION)] * 6, (5_000 * BILLION, 20_000 * BILLION), (250 * BILLION, 330 * BILLION), *[(-50 * BILLION, 50 * BILLION)] * 17]

    def grown(count):
        """A tree with `count` splits, each put in the place of a leaf."""
        tree, leaves = [[0]], [0]
        for _ in range(count):
            i = leaves.pop(r.randrange(len(leaves)))
            k = r.randrange(26)
            tree[i] = [k, r.randint(*limits[k]), len(tree), len(tree) + 1]
            leaves += [len(tree), len(tree) + 1]
            tree += [[0], [0]]
        for i in leaves:
            tree[i] = [r.randint(0, 80 * 10**6)]
        return tree

    for name, forests in (('100 trees of 401 nodes, 100 weather images', [[8, [grown(200) for _ in range(100)]]]), ('1,000 trees', [[3, [[[1]]]], [8, [grown(r.randint(0, 9)) for _ in range(1_000)]]]),
                          ('a tree of 99,999 nodes', [[8, [grown(49_999)]]]), ('a tree of 99,999 nodes with a way of 49,999 splits', [[8, [long_way(49_999, 8)]]])):
        yield name, {'question': 'forest', **q, 'forests': forests}, expected({**q, 'forests': forests})[0]


def main():
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    from stored_forest import answer
    reached = Counter()
    for q, tags, wanted in made(seed, count):
        got = answer(q)
        if got != wanted:
            sys.exit(f'DIFFERS: {str(q)[:3000]}\nstored_forest.py {got}\nmade_up.py {wanted}')
        if write:
            print(json.dumps([q, got]))
        reached.update(tags)
    if write:
        return
    few = 0
    for name in ALL_CASES + sorted(set(reached) - set(ALL_CASES) - set(PAIRS)):
        low = name in ALL_CASES and reached[name] * 2_000 < 20 * count
        few += low
        print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in ALL_CASES else '  (not in the list)'))
    pairs = sum(name in reached for name in PAIRS)
    print(f'{pairs:6}  of {len(PAIRS)} pairs of two faults with neighbouring names')
    if few or pairs < len(PAIRS) and count >= 2_000:
        sys.exit(f'{few} cases occur too seldom, and {len(PAIRS) - pairs} pairs not at all')


if __name__ == '__main__':
    main()
