"""Made-up questions for evapotranspiration from stored trees, and what they reach.

    python made_up.py [SEED [COUNT [KIND]]]
    python made_up.py SEED COUNT KIND --write

Makes COUNT (default 2,000) questions and prints in how many of them each case occurs. It ends with an
error when a case of the list occurs in less than 20 of 2,000 questions, or when an answer of
stored_forest.py is not the one that is worked out here. KIND is `list` (default), with trees as
lists of nodes, or `text`, with most of them as texts. With --write it prints instead one line of
JSON for each question, with its answer. A question depends only on the seed and its number.

For another program:

    made(seed, count, kind, names)               gives (question, cases, answer)
    questions(seed, count, answer, kind, names)  gives (question, answer(question), cases)
    large(seed, names)                           gives (name, question, answer) for a few large forests

`names` are the names of the features 0 to 25 in the texts. Without it they are those of the rule.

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
W, L, TIME, PLACE = 10**18, 10**9, 10**14, 10**12        # the ends of a weather number and a limit, a leaf, a time, a place.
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
            cells = r.choice([[(turn + turn // 10) % 4]] * 32 + [r.sample(range(4), 2), r.sample(range(4), 3), r.sample(range(4), 3), range(4), range(4), range(4), r.sample(range(4), 3)])
            for quantities in ([r.choice(images)[1]] if r.random() < 0.3 else [each for _, each in images]):
                for cell in cells:
                    quantities[k][cell] = M
    return time, images, chosen


def grow(r, features, asked):
    """A tree of nodes that name each other: [number] or [feature, limit, first, second]. The side that
    the pixel takes goes on with the next feature of `asked`, and the other one ends soon."""
    def leaf():
        return [r.choice([r.randint(-L, L), r.randint(-60 * 10**6, 60 * 10**6), r.randint(-9, 9), r.randint(-60 * 10**6, 60 * 10**6), r.choice([-L, L, 0, 0, 0])])]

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
    q = {'pixel': pixel, 'time': time, 'images': images, 'place': make_place(r, turn // 3), 'zones': [], 'forests': [], 'short': r.choice(['none', 'none', 'leave', 'leave', 'leave', 'leave', 'leave']) if chosen else r.choice(['none', 'leave']), 'a': 1, 'b': 1}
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
            tree = [[max(-L + 1, min(L - 1, node[0])) // 2 * 2 + (i == 0)] if len(node) == 1 else node for node in tree]
        trees.append(tree)
    zones = r.sample(range(1, 101), r.choice([1, 1, 2, 3, 5]))
    if r.random() < 0.04:
        zones = r.sample(range(1, 101), 20)
    if r.random() < 0.2:
        zones[0] = r.choice([1, 100])
        zones = list(dict.fromkeys(zones))
    others = [zone for zone in range(1, 101) if zone not in zones]
    forests = [[zones[0], trees]]
    small = lambda: [[[r.randint(-L, L)]]] if r.random() < 0.5 else [[[r.randint(0, 25), r.randint(-W, W), 1, 2], [r.randint(-L, L)], [r.randint(-L, L)]]]
    for zone in zones[1:] + r.sample(others, 1 if r.random() < 0.9 else 19):
        if r.random() < 0.5 and len(forests) < 20 or len(zones) == 1 and r.random() < 0.1:
            forests.append([zone, small()])
    if r.random() < 0.05:                                # the most that are allowed
        forests += [[zone, small()] for zone in r.sample([zone for zone in range(1, 101) if zone not in [each for each, _ in forests]], 20 - len(forests))]
    r.shuffle(forests)
    q.update(zones=zones, forests=forests)
    q['a'], q['b'] = (count * r.choice([1, 3, 5]), 2) if halves and count % 2 else (1, 1) if halves else r.choice([(1, 1), (1, 10_000), (1, 7), (3, 10_000), (1, 10_000), (1_000, 1), (BILLION, 1), (1, BILLION), (1, BILLION), (1, BILLION), (1, BILLION), (BILLION, BILLION), (r.randint(1, BILLION), r.randint(1, BILLION))])
    if r.random() < 0.31:                                # what gives a question without a number, often two at once
        kinds = r.sample(['zones', 'forests', 'forests', 'pixel', 'pixel'], r.choice([1, 2, 2, 2]))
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
    tags.add('the answer is ' + ('above 0' if number > 0 else 'below 0' if number < 0 else '0'))
    if seen['half']:
        tags.add('an exact half ' + ('above 0' if number > 0 else 'below 0'))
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
            (f'a leaf is {-L:,}', [-L] in tree), ('a leaf is 0', [0] in tree), (f'a leaf is {L:,}', [L] in tree), (f'a limit is {-W:,}', any(node[1] == -W for node in splits)), (f'a limit is {W:,}', any(node[1] == W for node in splits))) if holds}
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
    'the answer is above 0', 'the answer is below 0', 'the answer is 0', 'an exact half above 0', 'an exact half below 0', 'the second zone has a forest too', 'the forest of the first zone is not the first forest', *[f'trees: {name}' for name in NUMBERS],
    'a tree of one leaf', 'a way of five splits or more', 'the second node of a split has the smaller number', 'the way goes to a node that is not the next one',
    f'a leaf is {-L:,}', 'a leaf is 0', f'a leaf is {L:,}', f'a limit is {-W:,}', f'a limit is {W:,}', *[f'feature {k} is {what}' for k in range(26) for what in ('at its limit', 'above its limit by a billionth or less', 'below its limit by a billionth or less')],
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
        its = [[k(), 0, 1, 2], [k(), r.randint(-W, W), 3, 4], [r.randint(-L, L)], [5], [6]]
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
        return [r.randint(-60 * 10**6, 60 * 10**6)]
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
            lone = [[r.randint(-9, 9)] for _ in range(r.choice([1, 1, 2]))]
        if how == 'part':
            lone = [some(r, 3, 1)]
        return [as_table(r, root, lone)]
    return change


def loop(r, its):
    """Behind a whole tree a part of 1 to 3 splits in a ring, with a leaf at each. Each node but node 0 is named once."""
    n, size = len(its), r.choice([1, 1, 2, 3])
    ring = [[r.randint(0, 25), 0, *r.sample([n + (i + 1) % size, n + size + i], 2)] for i in range(size)]
    return [its + ring + [[r.randint(-9, 9)] for _ in ring]]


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
    ('Tree', 'a limit is out of range', one_of(tree(node(0, _1=W + 1)), tree(node(1, _1=-W - 1)))), ('Tree', 'a leaf is -1,000,000,001', one_of(tree(node(2, _0=-L - 1)), tree(node(4, _0=-L - 1)), tree(lambda r, its: [[[-L - 1]]]), tree(node(3, _0=-L - 1), True))),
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


# ------------------------------------------------ trees as text

NAMES = ['MSAVI', 'NDMI', 'NDVI', 'NDWI', 'SAVI', 'NDBI', 'NDIIB7', 'Albedo', 'LST',
         'Rainf_tavg', 'RootMoist_inst', 'SoilMoi0_10cm_inst', 'CanopInt_inst', 'AvgSurfT_inst', 'Qair_f_inst', 'Wind_f_inst', 'Psurf_f_inst', 'SoilTMP0_10cm_inst',
         'Qsb_acc', 'Swnet_tavg', 'Lwnet_tavg', 'Qg_tavg', 'Qh_tavg', 'Qle_tavg', 'SWdown_f_tavg', 'Tair_f_inst']


def written(v, places, r=None):
    """v units of the last place as a decimal number. With `r` it has more zeros than it needs, now and then."""
    digits = str(abs(v)).rjust(places + 1, '0')
    whole, rest = digits[:-places], digits[-places:]
    least = max(1, len(rest.rstrip('0')))
    rest = rest[:least if r is None or r.random() < 0.7 else r.randint(least, places)]
    if r and not int(rest) and r.random() < 0.5:         # a whole number, without a point
        rest = ''
    sign = '-' if v < 0 or v == 0 and r and r.random() < 0.3 else ''
    return sign + ('00' if r and r.random() < 0.05 else '') + whole + ('.' + rest if rest else '')


def unused(r):
    """A number that the rule does not use."""
    return r.choice([str(r.randint(0, 4_000)), f'{r.randint(0, 900)}.{r.randint(0, 10**r.randint(1, 14))}', '0', '0.0', str(r.randint(0, 10**20)), f'{r.randint(0, 99)}.', f'.{r.randint(0, 99)}'])


def lines_of(r, tree, names):
    """The lines of a tree, each as [blanks, number, name, sign, limit, N, E, V, tail]. `tail` is a list of
    what follows V. The line of the root has no sign and no limit. The nodes are taken from the root down."""
    found = []
    stack = [(1, 0, 0, None)]
    while stack:
        k, steps, at, question = stack.pop()
        node = tree[at]
        value = written(node[0], 6, r) if len(node) == 1 else r.choice(['', '', '-']) + unused(r)
        tail = ([f'({unused(r)})'] if k == 1 else []) + (['*'] if len(node) == 1 else [])
        found.append(['  ' * steps, str(k), *([question[0], '>' if k % 2 else '<=', question[1]] if question else ['root', None, None]), unused(r), unused(r), value, tail])
        if len(node) == 4:
            asked = names[node[0]], written(node[1], 9, r)
            stack += [(2 * k + 1, steps + 1, node[3], asked), (2 * k, steps + 1, node[2], asked)]
    return found


def line_of(line):
    blanks, number, *words, tail = line
    return blanks + ' '.join([f'{number})', *(word for word in words if word is not None), *tail])


def text_of(lines):
    return ''.join(line_of(line) + '\n' for line in lines)


def is_number(word, places=None):
    """Whether the word is a number that the rule uses, with at most so many places. Without `places` one that it does not use."""
    whole, point, rest = word.partition('.')
    if not set(whole + rest) <= set('0123456789'):
        return False
    return bool(whole + rest) if places is None else bool(whole) and bool(rest) == bool(point) and len(rest) <= places


def table_of(text, names):
    """The table that a text says, or None. Its words are put in a list by the number of the node, and
    the text is written again from the root down. It has to come out as it was."""
    nodes = {}
    for row in text.split('\n')[:-1]:
        words = row.split()
        number = words[0][:-1] if words else ''
        if not number.isascii() or not number.isdigit() or int(number) in nodes:
            return None
        nodes[int(number)] = words
    again, order, stack = [], [], [1]
    while stack:
        k = stack.pop()
        if k not in nodes:
            return None
        order.append(k)
        again.append('  ' * (k.bit_length() - 1) + ' '.join(nodes[k]) + '\n')
        if nodes[k][-1] != '*':
            stack += [2 * k + 1, 2 * k]
    if ''.join(again) != text or len(order) != len(nodes):
        return None
    for k in order:
        first, *words = nodes[k]
        is_leaf = words[-1:] == ['*']
        if is_leaf:
            words.pop()
        if first != f'{k})' or len(words) != (5 if k == 1 else 6):
            return None
        if k == 1:
            inside = words.pop()
            if words[0] != 'root' or inside[0] + inside[-1] != '()' or not is_number(inside[1:-1]):
                return None
        else:
            name, sign, limit = words[:3]
            if name not in names or sign != ('<=', '>')[k % 2] or not is_number(limit.removeprefix('-'), 9):
                return None
        n, e, v = words[-3:]
        if not is_number(n) or not is_number(e) or not is_number(v.removeprefix('-'), 6 if is_leaf else None):
            return None
    table, place = [], {k: i for i, k in enumerate(sorted(order))}
    for k in sorted(order):
        if 2 * k not in nodes:
            table.append([int(Fraction(nodes[k][-2 - (k == 1)]) * 10**6)])
        elif nodes[2 * k][1] != nodes[2 * k + 1][1] or nodes[2 * k][3] != nodes[2 * k + 1][3]:
            return None
        else:
            table.append([names.index(nodes[2 * k][1]), int(Fraction(nodes[2 * k][3]) * BILLION), place[2 * k], place[2 * k + 1]])
    return table


# ------------------------------------------------ texts of another form

def at(choose, change):
    """Changes one line. `choose` says which lines will do."""
    def inside(r, lines, names):
        change(r, r.choice([line for line in lines if choose(line)]), names)
        return text_of(lines)
    return inside


def word(i, *changes):
    """Changes word i of a line: each change is a function of r and the word."""
    def change(r, line, names):
        line[i] = r.choice(changes)(r, line[i])
    return change


def is_child(line):
    return line[3] is not None


def is_leaf(line):
    return line[8][-1:] == ['*']


def is_split(line):
    return not is_leaf(line)


def any_line(line):
    return True


def in_text(change):
    """Changes the lines when they are written: a list of lines without their ends."""
    def inside(r, lines, names):
        rows = [line_of(line) for line in lines]
        found = change(r, rows)
        return found if type(found) is str else ''.join(row + '\n' for row in found)
    return inside


def on_a_row(change):
    def inside(r, rows):
        i = r.randrange(len(rows))
        rows[i] = change(r, rows[i])
        return rows
    return in_text(inside)


def put_in(r, row, new, places):
    i = r.choice(places)
    return row[:i] + new + row[i:]


def blanks_in(r, row):
    """The places of the blanks between words."""
    start = len(row) - len(row.lstrip(' '))
    return [i for i, c in enumerate(row) if c == ' ' and i > start]


def both(change):
    """Changes the question in the lines of both children of a node."""
    def inside(r, lines, names):
        first = r.choice([line for line in lines if line[3] == '<='])
        second = next(line for line in lines if int(line[1]) == int(first[1]) + 1)
        change(r, first, second, names)
        return text_of(lines)
    return inside


def other_name(r, first, second, names):
    second[2] = r.choice([name for name in names if name != first[2]])


def no_name(r, first, second, names):
    name = first[2]
    wrong = [each for each in (name + 'x', name + '0', '0' + name, 'root') if each not in names]
    first[2] = second[2] = r.choice(wrong)


def short_name(r, first, second, names):
    first[2] = second[2] = r.choice([name[:i] for name in names for i in range(1, len(name)) if name[:i] not in names])


def other_capitals(r, first, second, names):
    first[2] = second[2] = r.choice([each for name in names for each in (name.upper(), name.lower(), name.swapcase()) if each not in names])


def other_limit(r, first, second, names):
    limit = Decimal(second[4])
    second[4] = written(int(limit * BILLION) + r.choice([1, -1, BILLION]), 9)


def two_limits(*limits):
    def change(r, first, second, names):
        first[4] = second[4] = r.choice(limits)(r, first[4])
    return change


def two_signs(r, first, second, names):
    first[3], second[3] = r.choice([('>', '<='), ('<=', '<='), ('>', '>')])


def below(lines, k):
    """Whether a line is that of node k or of one below it."""
    def holds(line):
        n = int(line[1])
        return n >> max(0, n.bit_length() - k.bit_length()) == k
    return holds


def second_side_first(r, lines, names):
    k = 2 * int(r.choice([line for line in lines if is_split(line)])[1])
    first, second = ([line for line in lines if below(lines, each)(line)] for each in (k, k + 1))
    i = lines.index(first[0])
    lines[i:i + len(first) + len(second)] = second + first
    return text_of(lines)


def across(r, lines, names):
    """Line after line of one step from the root. A tree of seven nodes or more is not in this order from the root down."""
    return text_of(sorted(lines, key=lambda line: int(line[1])))


def part_is_missing(r, lines, names):
    k = int(r.choice([line for line in lines if is_split(line) and is_child(line)])[1])
    return text_of([line for line in lines if not below(lines, k)(line)])


def children_of_a_leaf(count):
    """Under a leaf, that keeps its star, `count` lines of children."""
    def inside(r, lines, names):
        line = r.choice([line for line in lines if is_leaf(line) and is_child(line)])
        k, i = int(line[1]), lines.index(line)
        lines[i + 1:i + 1] = [[line[0] + '  ', str(2 * k + side), names[3], ('<=', '>')[side], '0.5', '1', '1', '2.5', ['*']] for side in range(count)]
        return text_of(lines)
    return inside


def star(add):
    def change(r, line, names):
        line[8] = [*line[8], '*'] if add else line[8][:-1]
    return change


def inside_the_root(*tails):
    def inside(r, lines, names):
        lines[0][8][:1] = r.choice(tails)
        return text_of(lines)
    return inside


def numbers(*changes):
    """Changes N, E or, in a split, V."""
    def change(r, line, names):
        i = r.choice([5, 6] + ([7] if is_split(line) else []))
        line[i] = r.choice(changes)
    return at(any_line, change)


def number_of(change):
    return at(any_line, lambda r, line, names: line.__setitem__(1, change(r, int(line[1]))))


def deep_rounded(r, lines, names):
    """The same with a number that is the right one in floating point, and not in whole numbers."""
    lines = lines_of(r, as_table(r, shaped(r, r.choice([2, 3]), 70)), names)
    line = r.choice([line for line in lines if int(line[1]) > 2**58])
    k = int(line[1])
    line[1] = str(next(n for n in r.sample([k + d for d in range(-4, 5)], 9) if n != k and float(n) == float(k)))
    return text_of(lines)


def signs_with_another_end(r, first, second, names):
    """`<` and `>=`, in one line or in both."""
    first[3], second[3] = r.choice([('<', '>='), ('<', '>'), ('<=', '>=')])


def last_line_is_missing(r, lines, names):
    return text_of(lines[:-1])


def last_two_are_missing(r, lines, names):
    """The two last lines are the children of one node, and what is left would be whole if this node were a leaf."""
    return text_of(lines_of(r, as_table(r, shaped(r, 2, r.choice([1, 2, 3, 6]))), names)[:-2])


def other_piece(r, first, second, names):
    """One number written in two ways."""
    first[4], second[4] = r.sample(r.choice([['0.5', '0.50', '00.5'], ['7', '7.0', '07'], ['0.0', '-0.0', '0'], ['-1.25', '-1.250', '-01.25']]), 2)


def deep_number(r, lines, names):
    """A tree of 70 steps down, where a line far down has a number that is wrong by 1 or 2^64, or is written with an exponent."""
    lines = lines_of(r, as_table(r, shaped(r, r.choice([2, 3]), 70)), names)
    line = r.choice([line for line in lines if int(line[1]) > 2**64])
    k = int(line[1])
    line[1] = r.choice([str(k + 1), str(k - 1), str(k ^ 1), str(k + 2**64), str(k % 2**64), str(k % 2**63 or 1), f'{k:e}'])
    return text_of(lines)


def out_of_range(places, end):
    return lambda r, v: r.choice(['', '-']) + r.choice([written(end + 1, places), written(end * 10, places), str(end // 10**places + 1) + '.0'])


def ends_with_zeros(places):
    """One digit more than allowed after the point, or a few, which are zeros."""
    return lambda r, v: v.partition('.')[0] + '.' + v.partition('.')[2].ljust(places + r.choice([1, 1, 3]), '0')


def short_exponent(r, v):
    """So few digits that only the exponent is wrong."""
    return r.choice(['', '-']) + f'{r.randint(0, 9)}.{r.randint(0, 99)}' + r.choice(['e0', 'E-3', 'e+2', 'e1'])


def without_point_side(r, v):
    v = v.removeprefix('-')
    return r.choice(['', '-']) + r.choice([v.partition('.')[0] + '.', '.' + v.partition('.')[2]])


TEXTS = [
    ('the number of a node is another one', number_of(lambda r, k: str(r.choice([k + 1, k + 2, 2 * k, k + 2**64, 0])))), ('the number of a node far down is another one', deep_number), ('the number of a node far down is another one, and the same in floating point', deep_rounded), ('the number of a node has a leading zero', number_of(lambda r, k: f'0{k}')), ('no bracket after the number of a node', on_a_row(lambda r, row: row.replace(')', r.choice(['', '.', ' )', '))']), 1))),
    ('blanks before the number: one less or none', at(is_child, word(0, lambda r, v: v[1:], lambda r, v: ''))), ('blanks before the number: one or two more', at(any_line, word(0, lambda r, v: v + ' ', lambda r, v: v + '  '))),
    ('two blanks between words', on_a_row(lambda r, row: put_in(r, row, ' ', blanks_in(r, row)))), ('no blank between words', on_a_row(lambda r, row: (lambda i: row[:i] + row[i + 1:])(r.choice(blanks_in(r, row))))), ('a blank at the end of a line', on_a_row(lambda r, row: row + ' ')),
    ('a tab for blanks', on_a_row(lambda r, row: (lambda i: row[:i] + '\t' + row[i + 1:])(r.choice(blanks_in(r, row))) if r.random() < 0.7 or row[0] != ' ' else '\t' + row[2:])),
    ('a name that is none of the 26', both(no_name)), ('a name that is only the beginning of one of the 26', both(short_name)), ('a name in other capitals', both(other_capitals)), ('the two children have different names', both(other_name)), ('the root has another name', at(lambda line: not is_child(line), word(2, lambda r, v: 'Root', lambda r, v: 'roots', lambda r, v: NAMES[0]))), ('a line without a name', at(any_line, word(2, lambda r, v: None))),
    ('the signs of the two children are exchanged or the same', both(two_signs)), ('`<` in place of `<=`, or `>=` in place of `>`', both(signs_with_another_end)), ('another sign', at(is_child, word(3, lambda r, v: '<', lambda r, v: '>=', lambda r, v: '=', lambda r, v: '=<', lambda r, v: '< ='))), ('a line without a sign', at(is_child, word(3, lambda r, v: None))),
    ('the two children have different limits', both(other_limit)), ('the two children have one limit that is written in two ways', both(other_piece)), ('a limit with ten digits after the point, the last a zero', both(two_limits(ends_with_zeros(9)))), ('a limit with ten digits after the point', both(two_limits(lambda r, v: v.partition('.')[0] + '.' + v.partition('.')[2].ljust(9, '0') + str(r.randint(1, 9))))),
    ('a limit with no digit on one side of the point', both(two_limits(without_point_side))), ('a limit with a plus, two signs or two points', both(two_limits(lambda r, v: '+' + v.removeprefix('-'), lambda r, v: v.partition('.')[0] + '.1.5', lambda r, v: '--' + v.removeprefix('-')))), ('a limit with an exponent', both(two_limits(short_exponent))),
    ('a limit out of range', both(two_limits(out_of_range(9, W)))), ('a line without a limit', at(is_child, word(4, lambda r, v: None))),
    ('a leaf with seven digits after the point, the last a zero', at(is_leaf, word(7, ends_with_zeros(6)))), ('a leaf with seven digits after the point', at(is_leaf, word(7, lambda r, v: v.partition('.')[0] + '.' + v.partition('.')[2].ljust(6, '0') + str(r.randint(1, 9))))), ('a leaf with no digit on one side of the point', at(is_leaf, word(7, without_point_side))),
    ('a leaf with an exponent', at(is_leaf, word(7, short_exponent))), ('a leaf with a plus, two points or no number', at(is_leaf, word(7, lambda r, v: '+' + v.removeprefix('-'), lambda r, v: v.partition('.')[0] + '.1.0', lambda r, v: r.choice(['nan', 'inf', 'NA', '--1.0', '-', '1,5'])))),
    ('a leaf out of range in the text', at(is_leaf, word(7, out_of_range(6, L)))), ('a leaf without a star', at(is_leaf, star(False))), ('a split with a star', at(is_split, star(True))), ('a star in another form', at(is_leaf, lambda r, line, names: line[8].__setitem__(-1, r.choice(['**', '* *', 'x', '(*)'])))),
    ('no blank before the star', in_text(lambda r, rows: (lambda i: [*rows[:i], rows[i].replace(' *', '*'), *rows[i + 1:]])(r.choice([i for i, row in enumerate(rows) if row[-1] == '*'])))),
    ('the second child with all below comes first', second_side_first), ('the lines go across and not down', across),
    ('a line is missing', in_text(lambda r, rows: (lambda i: rows[:i] + rows[i + 1:])(r.randrange(len(rows))))), ('the last line is missing', last_line_is_missing), ('the last two lines are missing, both children of one node', last_two_are_missing), ('a node is missing with all below it', part_is_missing), ('a line stands twice', in_text(lambda r, rows: (lambda i: rows[:i] + [rows[i]] + rows[i:])(r.randrange(len(rows))))),
    ('one line below a leaf', children_of_a_leaf(1)), ('two lines below a leaf with a star', children_of_a_leaf(2)), ('an empty line', in_text(lambda r, rows: (lambda i: rows[:i] + [''] + rows[i:])(r.choice([0, len(rows), r.randint(0, len(rows))])))), ('a second tree behind the first', in_text(lambda r, rows: rows + r.choice([rows, ['1) root 1 1 1.0 (1) *']]))),
    ('the last newline is missing', in_text(lambda r, rows: '\n'.join(rows))), ('words behind the last newline', in_text(lambda r, rows: '\n'.join(rows) + '\n' + r.choice([' ', 'x', '1) root 1 1 1.0 (1) *', '#']))), ('no text', in_text(lambda r, rows: r.choice(['', '\n']))), ('a return before the newline', in_text(lambda r, rows: '\r\n'.join(rows) + '\r\n' if r.random() < 0.6 else '\n'.join(rows) + '\r\n')),
    ('a comment behind a line', on_a_row(lambda r, row: row + r.choice([' # a leaf', '#', ' #']))), ('a line that is a comment', in_text(lambda r, rows: (lambda i: rows[:i] + [r.choice(['# n= 1649', '#', '  # x'])] + rows[i:])(r.choice([0, 0, len(rows), r.randint(0, len(rows))])))),
    ('a number that is not used has an exponent', numbers('1e3', '2.5e-05', '1E3')), ('a number that is not used has two points', numbers('1.2.3', '1..2', '1.2.')), ('a number that is not used is a point alone', numbers('.')), ('a number that is not used is none', numbers('NA', 'nan', 'x', '1,5', '1/2', '--1', '+1', '0x1')), ('N or E is below 0', at(any_line, lambda r, line, names: line.__setitem__(r.choice([5, 6]), r.choice(['-1', '-0.5', '-0'])))),
    ('a number that is not used is missing', at(any_line, lambda r, line, names: line.__setitem__(r.choice([5, 6]), None))), ('the root without its number in brackets', inside_the_root([], ['12'], ['()'])), ('the number in the brackets has a wrong form', inside_the_root(['(-1)'], ['(1e3)'], ['(1.2.3)'], ['(x)'], ['( 1)'], ['(1))'])),
    ('a number in brackets in another line', at(is_child, lambda r, line, names: line[8].insert(0, '(12)')))]


def wrong_text(change):
    """A tree whose text is spoiled, in the forest of the first zone or, now and then, in another one."""
    def inside(r, q):
        names = q['names']
        lines = lines_of(r, as_table(r, some(r, 5, 3)), names)
        if change is across:
            lines = lines_of(r, [[1, 0, 1, 2], [2, 0, 3, 4], [3, r.randint(-9, 9), 5, 6], *[[i] for i in range(4)]], names)
        text = change(r, lines, names)
        zone = q['zones'][0] if q['zones'] else 7
        trees = r.choice([[text], [text], [[[1]], text], [text, '1) root 1 1 1.0 (1) *\n']])
        q['forests'] = [[zone, trees]] if r.random() < 0.8 else [[zone, [[[1]]]], [zone % 100 + 1, trees]]
    return inside


OFTEN = 'the last line is', 'the last two lines', '`<` in place', 'the same in floating'     # these are asked more often, as few other questions find such a fault


def text_plans():
    """As `plans`, for the texts. Each wrong form is put beside each fault of *Zone* and of *Scale*."""
    found = []
    for what, change in TEXTS:
        tag, spoil = f'a wrong text: {what}', wrong_text(change)
        for _, other, second in (fault for fault in FAULTS if fault[0] == 'Zone'):
            found.append(('Zone', (tag, f'Zone: {other}, and {tag}'), (spoil, second)))
        for _, other, second in (fault for fault in FAULTS if fault[0] == 'Scale'):
            found.append(('Tree', (tag, f'{tag}, and Scale: {other}'), (second, spoil)))
        found += [('Tree', (tag, f'{tag}, alone'), (spoil,))] * (20 if any(each in what for each in OFTEN) else 14)
    random.Random(1).shuffle(found)
    return found


TEXT_PLANS = text_plans()
TEXT_CASES = [
    'a text of the root alone', 'a text of three lines', 'a text of 15 lines or more', 'a text with a node number above 2^63', 'each split of a text has a leaf as its first child', 'each split of a text has a leaf as its second child', 'a text whose sides go down equally far, seven lines or more',
    'texts and lists of nodes in one forest', 'a text in a forest that is not the model', '20 texts or more', 'a limit below 0 in a text', 'a limit with nine digits after the point', 'a limit with more zeros at its end than needed', 'a limit of 10^9 or -10^9 in a text', 'a leaf below 0 in a text',
    'a leaf with six digits after the point', 'a leaf with more zeros at its end than needed', f'a leaf of 1000 or -1000 in a text', 'a number that is used begins with 00', 'a used number is -0.0', 'a number that is not used is below 0', 'a number that is not used has more than nine digits after the point',
    'a number that is not used has no point', 'a number that is not used begins with a point', 'a number that is not used ends with a point', 'a limit without a point', 'a leaf without a point', *[f'the name of feature {k} in a text' for k in range(26)], 'the pixel goes to a second child in a text', 'one change by chance, and the text is refused', 'one change by chance, and the text has another meaning or none of its own', *[f'a wrong text: {what}' for what, _ in TEXTS]]
TEXT_PAIRS = list(dict.fromkeys(tag for _, tags, _ in TEXT_PLANS for tag in tags[1:]))


def look_at_text(tags, r_lines, tree):
    count = len(r_lines)
    tags |= {name for name, holds in (('a text of the root alone', count == 1), ('a text of three lines', count == 3), ('a text of 15 lines or more', count >= 15), ('a text with a node number above 2^63', any(int(line[1]) > 2**63 for line in r_lines))) if holds}
    leaves = {int(line[1]) for line in r_lines if is_leaf(line)}
    splits = {int(line[1]) for line in r_lines if is_split(line)}
    if len(splits) > 1:
        tags |= {f'each split of a text has a leaf as its {side} child' for i, side in enumerate(('first', 'second')) if all(2 * k + i in leaves for k in splits)}
        if len({k.bit_length() for k in leaves}) == 1:
            tags.add('a text whose sides go down equally far, seven lines or more')
    for line in r_lines:
        value, limit = line[7], line[4]
        if limit is not None:
            tags.add(f'the name of feature {NAMES.index(line[2])} in a text' if line[2] in NAMES else 'the name of a feature')
            rest = limit.partition('.')[2]
            tags |= {name for name, holds in (('a limit below 0 in a text', Decimal(limit) < 0), ('a limit without a point', '.' not in limit), ('a limit with nine digits after the point', len(rest) == 9), ('a limit with more zeros at its end than needed', len(rest) > 1 and rest[-1] == '0'), ('a limit of 10^9 or -10^9 in a text', abs(Decimal(limit)) == BILLION)) if holds}
        if is_leaf(line):
            rest = value.partition('.')[2]
            tags |= {name for name, holds in (('a leaf below 0 in a text', Decimal(value) < 0), ('a leaf without a point', '.' not in value), ('a leaf with six digits after the point', len(rest) == 6), ('a leaf with more zeros at its end than needed', len(rest) > 1 and rest[-1] == '0'), ('a leaf of 1000 or -1000 in a text', abs(Decimal(value)) == 1_000)) if holds}
        elif value[0] == '-':
            tags.add('a number that is not used is below 0')
        for used in [limit] * (limit is not None) + [value] * is_leaf(line):
            tags |= {name for name, holds in (('a number that is used begins with 00', used.removeprefix('-').startswith('00')), ('a used number is -0.0', used[0] == '-' and Decimal(used) == 0)) if holds}
        for each in line[5:7]:
            tags |= {name for name, holds in (('a number that is not used has more than nine digits after the point', len(each.partition('.')[2]) > 9), ('a number that is not used has no point', '.' not in each), ('a number that is not used begins with a point', each[0] == '.'), ('a number that is not used ends with a point', each[-1] == '.')) if holds}


def shaped(r, turn, down=None):
    """A tree of a shape that chance gives seldom."""
    leaf = lambda: [r.choice([r.randint(-60 * 10**6, 60 * 10**6), r.choice([-L, L, 0])])]
    split = lambda first, second: [r.randrange(26), r.choice([r.randint(-10**10, 10**10), r.randint(-W, W), r.choice([-W, W, 0])]), first, second]
    how = turn % 5
    if how == 0:
        return leaf()
    if how == 1:                                         # seven or 15 nodes, all leaves as far down
        row = [leaf() for _ in range(r.choice([4, 8]))]
        while len(row) > 1:
            row = [split(*row[i:i + 2]) for i in range(0, len(row), 2)]
        return row[0]
    if how in (2, 3):                                    # one way down
        found = leaf()
        for _ in range(down or r.choice([2, 5, 65, 70])):
            found = split(leaf(), found) if how == 2 else split(found, leaf())
        return found
    return some(r, 6, 4)


def by_chance(r, text):
    """One change at any place of a text."""
    i = r.randrange(len(text))
    how = r.randrange(7)
    if how < 3:
        new = r.choice(' 0123456789.-)(*<=>#\nnroot')
        return text[:i] + (new if how else '') + text[i + (how != 1):]
    if how == 3:
        return text[:i] + text[i + 1:i + 2] + text[i] + text[i + 2:]
    rows = text.splitlines(True)
    j = r.randrange(len(rows))
    return ''.join(rows[:j] + rows[j + 1:] if how == 4 else rows[:j] + [rows[j]] + rows[j:] if how == 5 else rows[:j] + rows[j:j + 2][::-1] + rows[j + 2:])


def with_texts(r, q, turn, names):
    """The question with some of its trees as texts, the cases, and the same question with lists of nodes. The trees keep their meaning
    but for one change by chance: then the lists are those that `table_of` finds, or None for a text that is refused."""
    tags, forests, plain = set(), [], []
    model = q['zones'][0] if q['zones'] else None
    chance = turn % 3 == 0
    spoiled = False
    for zone, trees in q['forests']:
        texts, tables, count = [], [], 0
        extra = [as_table(r, shaped(r, turn // 3 + i)) for i in range(1)] if zone == model and turn % 2 else []
        for tree in trees + extra:
            if r.random() < 0.2:
                texts.append(tree)
                tables.append(tree)
                continue
            count += 1
            lines = lines_of(r, tree, names)
            text = text_of(lines)
            if chance and not spoiled and (zone == model or model is None):
                spoiled = True
                while True:
                    other = by_chance(r, text)
                    if other != text:
                        break
                tree, text = table_of(other, names), other
                tags.add('one change by chance, and the text ' + ('is refused' if tree is None else 'has another meaning or none of its own'))
            else:
                look_at_text(tags, lines, tree)
            texts.append(text)
            tables.append(tree)
        forests.append([zone, texts])
        plain.append([zone, tables])
        tags |= {name for name, holds in (('texts and lists of nodes in one forest', 0 < count < len(texts)), ('a text in a forest that is not the model', count and zone != model), ('20 texts or more', count >= 20)) if holds}
    return {**q, 'names': names, 'forests': forests}, tags, {**q, 'forests': plain}


def with_a_text(q):
    return any(type(tree) is str for _, trees in q['forests'] for tree in trees)


# ------------------------------------------------ all questions

KINDS = {'list': (PLANS, ALL_CASES, PAIRS), 'text': (TEXT_PLANS, TEXT_CASES, TEXT_PAIRS)}


def made(seed, count, kind='list', names=NAMES):
    plans = KINDS[kind][0]
    refused = accepted = 0
    for turn in range(count):
        r = random.Random(f'{seed} {turn}')
        spoiled = (turn + 1) * len(plans) // 2_000 > turn * len(plans) // 2_000
        q = make(r, turn if spoiled else accepted)
        if kind == 'text':
            q['names'] = names
        if spoiled:
            name, tags, changes = plans[refused % len(plans)]
            refused += 1
            for change in changes:
                change(r, q)
            yield {'question': 'forest', **q}, set(tags), {'refused': name}
            continue
        accepted += 1
        tags, plain = set(), q
        if kind == 'text':
            q, tags, plain = with_texts(random.Random(f'text {seed} {turn}'), q, accepted, names)
            if any(is_bad(tree) for _, trees in plain['forests'] for tree in trees):
                yield {'question': 'forest', **q}, tags, {'refused': 'Tree'}
                continue
        found, seen = expected(plain)
        with localcontext() as context:
            context.prec = 120
            others = set()
            look(others, plain, found, seen)
        if kind == 'list':
            tags = others
        elif found['answer'][1] == 0 and any(type(tree) is str and any(table[i][2] != i + 1 for i in path) for (zone, trees), (_, tables) in zip(q['forests'], plain['forests']) if zone == found['answer'][2] for tree, table, path in zip(trees, tables, seen['paths'])):
            tags.add('the pixel goes to a second child in a text')
        yield {'question': 'forest', **q}, tags, found


def is_bad(tree):
    """Whether a text was refused, or says a number out of range."""
    return tree is None or any(abs(node[0]) > L if len(node) == 1 else abs(node[1]) > W for node in tree)


def questions(seed, count, answer=None, kind='list', names=NAMES):
    if answer is None:
        from stored_forest import answer
    for q, tags, _ in made(seed, count, kind, names):
        yield q, answer(q), tags


def large(seed, names=NAMES):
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

    def equal(count):
        """A tree with `count` splits, filled line after line across."""
        return [[r.randrange(26), r.randint(-W, W), 2 * i + 1, 2 * i + 2] if i < count else [r.randint(-L, L)] for i in range(2 * count + 1)]

    for name, tree in (('a text of 1,601 lines, 800 steps down', long_way(800, 8)), ('10 texts of 1,601 lines', None), ('a text of 99,999 lines', equal(49_999)), ('a text of 100,001 lines', equal(50_000))):
        trees = [tree] if tree else [grown(800) for _ in range(10)]
        texts = [text_of(lines_of(r, each, names)) for each in trees]
        yield name, {'question': 'forest', **q, 'names': names, 'forests': [[8, texts]]}, {'refused': 'Tree'} if '100,001' in name else expected({**q, 'forests': [[8, trees]]})[0]


def main():
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    kind = arguments[2] if len(arguments) > 2 else 'list'
    _, cases, all_pairs = KINDS[kind]
    from stored_forest import answer
    reached = Counter()
    for q, tags, wanted in made(seed, count, kind):
        got = answer(q)
        if got != wanted:
            sys.exit(f'DIFFERS: {str(q)[:3000]}\nstored_forest.py {got}\nmade_up.py {wanted}')
        if write:
            print(json.dumps([q, got]))
        reached.update(tags)
    if write:
        return
    few = 0
    for name in cases + sorted(set(reached) - set(cases) - set(all_pairs)):
        low = name in cases and reached[name] * 2_000 < 20 * count
        few += low
        print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in cases else '  (not in the list)'))
    pairs = sum(name in reached for name in all_pairs)
    print(f'{pairs:6}  of {len(all_pairs)} pairs of two faults with neighbouring names')
    if few or pairs < len(all_pairs) and count >= 2_000:
        sys.exit(f'{few} cases occur too seldom, and {len(all_pairs) - pairs} pairs not at all')


if __name__ == '__main__':
    main()
