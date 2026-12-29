"""Made-up questions for the gaps of a raster, and what they reach.

    python made_up.py [SEED [COUNT]]
    python made_up.py SEED COUNT --write

Makes COUNT (default 2,000) questions and prints how often each case occurs. It ends with an error
when a case of the list occurs less than 20 times in 2,000 questions, or when an answer of
raster_gaps.py is not the one that is worked out here. With --write it prints instead one line of
JSON for each question, with its answer. A question depends only on the seed and its number.

For another program:

    made(seed, count)                 gives (question, cases, answer)
    questions(seed, count, answer)    gives (question, answer(question), cases)
    large(seed)                       gives (name, question, answer) for a few larger rasters

`made` and `large` use no other module: questions, cases and answers come from this file alone, in
another way than in raster_gaps.py. The nearest cell of a quarter is looked for column by column,
and the value of a gap is worked out with decimal numbers of many digits and then rounded.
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
V = 10**15
B = 10**9
TIES = ('mean', 'column', 'row')
QUARTERS = {(-1, -1): 'upper left', (-1, 1): 'lower left', (1, -1): 'upper right', (1, 1): 'lower right'}


# ------------------------------------------------ the answers, worked out in another way

def rounded(quarters, a, b):
    """nearest(value · a / b), and the distance of value · a / b + 1/2 from a whole number, 0 when it is one.

    The value is worked out with 45 digits. It is below 10^25, so 15 digits behind the point are right.
    When it is nearer than that to a half, `is_exact` says whether it is one. If not, 450 digits decide."""
    for digits in (45, 450):
        with localcontext() as context:
            context.prec = digits
            tops = [Decimal(v.numerator * a) / (v.denominator * b) for v, _ in quarters]
            weights = [1 / Decimal(n).sqrt() for _, n in quarters]
            x = sum(top * w for top, w in zip(tops, weights)) / sum(weights) + Decimal('0.5')
            whole = x.to_integral_value()
            away = x - whole
            if abs(away) > Decimal(10)**(30 - digits):
                return int(whole) - (away < 0), Fraction(away)
        if is_exact(quarters, a, b, int(whole)):
            return int(whole), Fraction(0)
    sys.exit(f'too near to a half: {quarters} {a} {b}')


def is_exact(quarters, a, b, k):
    """Whether Σ c/√n is 0 for c = 2av - (2k - 1)b. With n = s²·f and no square in f, c/√n is c/(s·f) · √f.
    Roots of different f have a sum of 0 only when the fractions in front of them are all 0."""
    parts = {}
    for v, n in quarters:
        square = 1
        rest, p = n, 2
        while p * p <= rest:
            while rest % (p * p) == 0:
                rest //= p * p
                square *= p
            p += 1
        parts[rest] = parts.get(rest, 0) + (2 * a * v - (2 * k - 1) * b) / (square * rest)
    return not any(parts.values())


def look_for(valid, i, j, dx, dy, reach, tie):
    """The cells of a quarter with the smallest n, by the column that is `away` from the gap, the
    value of the quarter with its n, or None, and the smallest n without a look at `reach`."""
    best, ties = None, []
    for away in range(0 if dx < 0 else 1, max(valid) + i + 2 if valid else 0):
        if best is not None and away * away > best:
            break
        ys = valid.get(i + dx * away, ())
        steps = [(j - y if dy < 0 else y - j) for y in ys if (y <= j if dy < 0 else y > j)]
        if steps:
            n = away**2 + min(steps)**2
            if best is None or n < best:
                best, ties = n, []
            if n == best:
                ties.append((i + dx * away, j + dy * min(steps)))
    if best is None or best > reach**2:
        return ties, None, best
    values = [valid[x][y] for x, y in ties]              # from the own column outwards
    value = Fraction(sum(values), len(values)) if tie == 'mean' else Fraction(values[0] if tie == 'column' else values[-1])
    return ties, (value, best), best


def expected(q):
    """The answer, and for each gap what is seen from it."""
    cells, tie, a, b = q['cells'], q['tie'], q['a'], q['b']
    H, W = len(cells), len(cells[0])
    reach = max(H, W) if q['reach'] == 'size' else q['reach']
    valid = {}                                           # column -> row -> value
    for y, row in enumerate(cells):
        for x, v in enumerate(row):
            if v is not M and v >= q['low']:
                valid.setdefault(x, {})[y] = v
    values, marks, seen = [], [], {}
    for j, row in enumerate(cells):
        values.append([])
        marks.append([])
        for i, v in enumerate(row):
            if j in valid.get(i, ()):
                values[-1].append((2 * a * v + b) // (2 * b))
                marks[-1].append(0)
                continue
            quarters = {name: look_for(valid, i, j, *place, reach, tie) for place, name in QUARTERS.items()}
            known = [value for _, value, _ in quarters.values() if value]
            k, away = rounded(known, a, b) if known else (M, M)
            values[-1].append(k)
            marks[-1].append(1 if known else 2)
            seen[i, j] = quarters, away
    return {'values': values, 'marks': marks}, seen


# ------------------------------------------------ the questions

def number(r, size):
    return r.choice([0, 1, -1, size, -size]) if r.random() < 0.2 else r.randint(-size, size)


def scale(r):
    return r.choice([(1, 1), (1, 1), (1, 1), (10, 1), (100, 1), (1_000, 1), (1, 2), (1, 7), (B, 1), (1, B), (B, B), (r.randint(1, B), r.randint(1, B))])


def empty(W, H):
    return [[M] * W for _ in range(H)]


def make_any(r):
    W, H = r.choice([(r.randint(1, 7), r.randint(1, 7))] * 4 + [(1, r.randint(1, 9)), (r.randint(1, 9), 1), (1, 1)])
    size = r.choice([3, 9, 50, 50, 10**6, V, V])
    share = r.choice([0, 0.1, 0.25, 0.5, 0.8, 1])
    low = r.choice([0, 0, -size, r.randint(-size, size), -V, V if size == V else 1, V if size == V else 0])
    cells = [[number(r, size) if r.random() < share else r.choice([M, M, max(low - 1, -V)]) for _ in range(W)] for _ in range(H)]
    for _ in range(r.choice([0, 1, 2])):
        cells[r.randrange(H)][r.randrange(W)] = low
    return cells, low


# places at one distance in the lower right quarter: (columns, rows) away
SAME = {2: [[(1, 2), (2, 1)], [(1, 3), (3, 1)], [(3, 4), (4, 3)]], 3: [[(1, 7), (5, 5), (7, 1)]], 4: [[(1, 8), (4, 7), (7, 4), (8, 1)]]}
WITH_ROW = {2: [[(1, 0), (0, 1)], [(0, 2), (2, 0)], *SAME[2]], 3: [[(5, 0), (3, 4), (4, 3)]], 4: [[(0, 5), (3, 4), (4, 3), (5, 0)]]}


def make_tie(r, turn):
    """`count` cells at one distance in a quarter, and perhaps a cell in another one."""
    count, dx, dy = 2 + turn % 3, *list(QUARTERS)[turn // 3 % 4]
    choices = WITH_ROW[count] if (dx, dy) == (-1, -1) else SAME[count] + ([[(3, 4), (4, 3), (0, 5)]] if count == 3 and dx < 0 else [[(5, 0), (3, 4), (4, 3)]] if count == 3 and dy < 0 else [])
    places = r.choice(choices)
    across, down = (max(p[i] for p in places) for i in (0, 1))
    more = r.choice([0, 0, 1, 2]), r.choice([0, 0, 1, 2])
    W, H = across + 1 + more[0], down + 1 + more[1]
    i, j = (across if dx < 0 else more[0]), (down if dy < 0 else more[1])
    cells = empty(W, H)
    size = r.choice([5, 50, V])
    for x, y in places:
        cells[j + dy * y][i + dx * x] = r.randint(-size, size)
    for _ in range(r.choice([0, 0, 1])):
        x, y = (r.randrange(i + 1, W) if dx < 0 and i + 1 < W else r.randrange(0, i) if dx > 0 and i else i), r.randrange(H)
        if (x, y) != (i, j):
            cells[y][x] = r.randint(-size, size)
    return cells, -size


def make_half(r, turn):
    """One gap whose value is an exact half: from one cell, from two whose distances have a whole ratio,
    or from two pairs that each have a sum of 0 beside the half."""
    form = turn % 4
    a, b = r.choice([(1, 2), (3, 2), (7, 2), (5, 10), (1, 1), (3, 1)])
    k = r.randint(-20, 20)
    half = Fraction(2 * k - 1, 2) * b / a                # where value · a / b + 1/2 is whole
    while form and half.denominator > 2 or not form and half.denominator > 1:
        k = r.randint(-60, 60)
        a, b = r.choice([(1, 2), (3, 2), (7, 2), (5, 10)] + ([(1, 1), (3, 1)] if form else []))
        half = Fraction(2 * k - 1, 2) * b / a
    if form == 0:
        cells = empty(r.randint(1, 4), r.randint(1, 4))
        cells[r.randrange(len(cells))][r.randrange(len(cells[0]))] = int(half)
        return cells, -V, {'a': a, 'b': b}
    c = r.choice([1, 3, 5, 9]) if half.denominator == 2 else r.choice([1, 2, 4, 6])              # 2 · (v - half)
    c = Fraction(c, 2) if half.denominator == 2 else Fraction(c)
    if form == 1:                                        # n = 1 and n = t²
        t = r.choice([2, 3, 4])
        row = [int(half + c), M, *[M] * (t - 1), int(half - t * c)] if (half - t * c).denominator == 1 else [int(half + c), M, int(half - c)]
        cells = [row] if r.random() < 0.5 else [[v] for v in row]
        return (cells if r.random() < 0.5 else cells[::-1]) if len(cells) > 1 else [row if r.random() < 0.5 else row[::-1]], -V, {'a': a, 'b': b}
    if form == 2:                                        # n = 2 and n = 8, or n = 2 twice
        t = 1 if half.denominator == 2 else r.choice([1, 2])
        cells = empty(2 + t, 2 + t)
        cells[0][0], cells[1 + t][1 + t] = int(half + c), int(half - t * c)
        return cells if r.random() < 0.5 else [row[::-1] for row in cells], -V, {'a': a, 'b': b}
    e = c + r.choice([0, 1, 2])
    cells = empty(3, 3)                                  # n = 1 at left and right, n = 2 at two lower corners
    cells[1][0], cells[1][2], cells[2][0], cells[2][2] = int(half + c), int(half - c), int(half + e), int(half - e)
    return cells, -V, {'a': a, 'b': b}


def make_near(r, turn):
    """One gap whose value is near a half, on a wanted side: c/√n + d/√m with odd c and d, and d/c near -√(m/n)."""
    n, m, place = r.choice([(1, 2, (1, 1)), (1, 5, (1, 2)), (1, 5, (2, 1)), (1, 10, (3, 1)), (1, 17, (4, 1))])
    up = -1 if turn % 2 else 1
    t, u = r.choice([(t, u) for t in range(1, 30, 2) for u in (1, 3) if (t * t > m * u * u) == (up > 0) and abs(t * t - m * u * u) < 50])
    p, q = {2: (3, 2), 5: (9, 4), 10: (19, 6), 17: (33, 8)}[m]                 # p² - m·q² = 1, so t² - m·u² stays as it is below
    most = 10**r.randint(5, 14)
    while t < most and t * p + m * u * q < V:             # t and u stay odd
        t, u = t * p + m * u * q, t * q + u * p
    c, d = -u, t                                         # c + d/√m has the sign `up`
    k = r.randint(-5, 5)
    cells = empty(place[0] + 2, place[1] + 1)
    cells[0][0] = (c + 2 * k - 1) // 2                   # the gap is at (1, 0)
    cells[place[1]][1 + place[0]] = (d + 2 * k - 1) // 2
    return (cells if r.random() < 0.5 else [row[::-1] for row in cells] if place[1] else cells), -V, {'a': 1, 'b': 1}


REACHES = [(2, (2, 0), (3, 0)), (2, (1, 1), (1, 2)), (5, (3, 4), (1, 5)), (5, (4, 3), (5, 1)), (3, (0, 3), (1, 3)), (1, (1, 0), (1, 1)), (4, (0, 4), (4, 1)), (5, (0, 5), (0, 6)), (3, (2, 2), (3, 1)), (10, (6, 8), (10, 1)), (1, (0, 1), (0, 2))]


def make_reach(r, turn):
    """A cell just in reach, one just out of it, or both in two quarters."""
    reach, within, beyond = REACHES[turn % len(REACHES)]
    form = r.choice(['within', 'beyond', 'both'])
    signs = list(QUARTERS)
    r.shuffle(signs)
    places = []
    for place, (dx, dy) in zip({'within': [within], 'beyond': [beyond], 'both': [within, beyond]}[form], signs):
        x, y = place
        if not x and dx > 0 or not y and dy > 0:         # the own column is left, the own row upper
            dx, dy = -1 if not x else dx, -1 if not y else dy
        places.append((dx * x, dy * y))
    left, up = -min(0, *(x for x, _ in places)), -min(0, *(y for _, y in places))
    cells = empty(left + max(0, *(x for x, _ in places)) + 1, up + max(0, *(y for _, y in places)) + 1)
    for x, y in places:
        cells[up + y][left + x] = r.randint(-50, 50)
    if cells[up][left] is not M:
        cells[up][left] = M
    return cells, -50, {'reach': reach}


def make_corner(r, turn):
    """`size` as reach, with a cell in a corner of a square and little else."""
    n = r.randint(4, 7) if turn % 2 else r.randint(2, 6)
    cells = empty(n, r.choice([n, n, n - 1]))
    y, x = r.choice([0, -1]), r.choice([0, -1])
    cells[y][x] = number(r, 50)
    if turn % 2:                                         # one more, near the corner on the other side
        row = cells[-1 - y]
        row[(-1 - x if r.random() < 0.5 else r.choice([1, -2]))] = number(r, 50)
    return cells, -50, {'reach': 'size'}


DECK = 'any any tie near half any reach tie half corner any reach tie near any tie half reach any corner corner tie tie'.split()


def make(r, turn):
    case, again = DECK[turn % len(DECK)], turn // len(DECK)
    again = again * DECK.count(case) + DECK[:turn % len(DECK)].count(case)
    made_ = {'any': make_any, 'tie': make_tie, 'near': make_near, 'half': make_half, 'reach': make_reach, 'corner': make_corner}[case]
    cells, low, *more = made_(r) if case == 'any' else made_(r, again)
    a, b = scale(r)
    q = {'cells': cells, 'low': low, 'reach': r.choice(['size', 'size', 1, 2, 3, 5, 10, 10_000]) if case == 'any' else r.choice(['size', 100, 10_000]),
         'tie': TIES[again // 12 % 3] if case == 'tie' else r.choice(TIES), 'a': a, 'b': b}
    return {**q, **(more[0] if more else {})}


# ------------------------------------------------ the cases

def look(tags, q, found, seen):
    cells, low = q['cells'], q['low']
    H, W = len(cells), len(cells[0])
    for name, v, low_end, high_end in (('a', q['a'], 1, B), ('b', q['b'], 1, B), ('low', low, -V, V), ('reach', q['reach'], 1, 10_000)):
        tags |= {f'{name} is {end:,}' for end in (low_end, high_end) if v == end}
    tags |= {f'`tie` is `{q["tie"]}`', '`reach` is `size`' if q['reach'] == 'size' else '`reach` is a number'}
    tags |= {name for name, holds in (('one row', H == 1), ('one column', W == 1), ('one cell', H == W == 1), ('no gap', not seen), ('no valid cell', len(seen) == H * W), ('more columns than rows', W > H), ('more rows than columns', H > W)) if holds}
    for y, row in enumerate(cells):
        for x, v in enumerate(row):
            if v is M:
                continue
            tags |= {name for name, holds in ((f'a cell is {-V:,}', v == -V), (f'a cell is {V:,}', v == V), ('a cell is at `low`', v == low), ('a cell is one below `low`', v == low - 1), ('a valid cell below 0', low <= v < 0),
                                              ('a valid cell is 0', low <= v == 0)) if holds}
            if (x, y) not in seen and 2 * (v * q['a']) % (2 * q['b']) == q['b']:
                tags.add('a valid cell on a half, ' + ('above 0' if v > 0 else 'below 0'))
    others = {tie: expected({**q, 'tie': tie})[0]['values'] for tie in TIES if tie != q['tie']} if any(len(its[0]) > 1 for quarters, _ in seen.values() for its in quarters.values()) else {}
    bare = None                                          # the same without a limit of the reach
    for (i, j), (quarters, away) in seen.items():
        value = found['values'][j][i]
        known = {name: its for name, its in quarters.items() if its[1]}
        tags.add(f'a gap with {len(known)} quarters')
        if cells[j][i] is not M:
            tags.add('a gap with a number below `low`' + ('' if not known else ', filled'))
        for name, holds in (('in the first row', j == 0), ('in the last row', j == H - 1), ('in the first column', i == 0), ('in the last column', i == W - 1)):
            if holds and known:
                tags.add(f'a filled gap {name}')
        if i == W - 1 > 0 and any((x == i) for its in known.values() for x, _ in its[0]):
            tags.add('a filled gap in the last column, with a cell of its own column')
        reach = max(H, W) if q['reach'] == 'size' else q['reach']
        for name, (ties, its, n) in quarters.items():
            if n is None:
                tags.add(f'{name} is empty, as it has no valid cell')
                continue
            if not its:
                tags.add(f'{name} is empty by `reach`')
            word = '`size`' if q['reach'] == 'size' else 'a number'
            if n == reach**2:
                tags.add(f'n is at the reach, {word}')
                if ties[0][0] != i and ties[0][1] != j:
                    tags.add('n is at the reach, and neither in the own row nor column')
            if reach**2 < n <= reach**2 + 2:
                tags.add('n is one or two beyond the square of the reach')
            if not its and known:
                tags.add(f'a quarter is lost by the reach and another is not, {word}')
            if its and len(ties) > 1:
                tags.add(f'a tie of {len(ties)}, {name}')
                tags.add(f'a tie of {len(ties)}, `{q["tie"]}`')
                if all(other[j][i] != value for other in others.values()):
                    tags.add(f'a tie of {len(ties)}, where `{q["tie"]}` gives another answer than both others')
            if its and ties[0][0] == i:
                tags.add('the nearest cell is in the own column, ' + ('above' if ties[0][1] < j else 'below'))
            if its and ties[-1][1] == j:
                tags.add('the nearest cell is in the own row, at the ' + ('left' if ties[-1][0] < i else 'right'))
        if not known:
            continue
        tags.add('the answer is ' + ('below 0' if value < 0 else '0' if value == 0 else 'above 0'))
        sizes = {its[1][1] for its in known.values()}
        if len(known) > 1:
            tags.add('all quarters have one distance' if len(sizes) == 1 else 'the distances of the quarters differ')
        x = value - Fraction(1, 2)                       # the half that `value` comes from when it is one
        if away == 0:
            side = 'above 0' if x > 0 else 'below 0'
            tags.add(f'an exact half {side}')
            its = [v * q['a'] / q['b'] for v, _ in (each[1] for each in known.values())]
            if all(v == x for v in its):
                tags.add('an exact half, and each quarter has it')
            elif all(isqrt(n * max(sizes))**2 == n * max(sizes) for n in sizes):
                tags.add('an exact half of several values, and the distances have a ratio without a root' if len(sizes) > 1 else 'an exact half of several values at one distance')
            else:
                tags.add('an exact half of several values, and the distances have a ratio with a root')
        elif abs(away) < Fraction(1, 10**4):
            side = 'above' if away > 0 else 'below'
            tags.add(f'nearer than 10^-4 to a half, {side} it')
            tags |= {f'nearer than 10^-{n} to a half, {side} it' for n in (12,) if abs(away) < Fraction(1, 10**n)}


BOTH = ('above', 'below')
CASES = [
    'a is 1', f'a is {B:,}', 'b is 1', f'b is {B:,}', f'low is {-V:,}', f'low is {V:,}', 'reach is 1', 'reach is 10,000', *[f'`tie` is `{tie}`' for tie in TIES], '`reach` is `size`', '`reach` is a number',
    'one row', 'one column', 'one cell', 'no gap', 'no valid cell', 'more columns than rows', 'more rows than columns', f'a cell is {-V:,}', f'a cell is {V:,}', 'a cell is at `low`', 'a cell is one below `low`',
    'a valid cell below 0', 'a valid cell is 0', 'a valid cell on a half, above 0', 'a valid cell on a half, below 0', *[f'a gap with {n} quarters' for n in range(5)], 'a gap with a number below `low`', 'a gap with a number below `low`, filled',
    *[f'a filled gap in the {end} {line}' for end in ('first', 'last') for line in ('row', 'column')], 'a filled gap in the last column, with a cell of its own column',
    *[f'{name} is empty{why}' for name in QUARTERS.values() for why in (', as it has no valid cell', ' by `reach`')], 'n is at the reach, `size`', 'n is at the reach, a number', 'n is at the reach, and neither in the own row nor column',
    'n is one or two beyond the square of the reach', 'a quarter is lost by the reach and another is not, `size`', 'a quarter is lost by the reach and another is not, a number',
    *[f'a tie of {n}, {name}' for n in (2, 3, 4) for name in QUARTERS.values()], *[f'a tie of {n}, `{tie}`' for n in (2, 3, 4) for tie in TIES], *[f'a tie of {n}, where `{tie}` gives another answer than both others' for n in (2, 3, 4) for tie in TIES],
    'the nearest cell is in the own column, above', 'the nearest cell is in the own column, below', 'the nearest cell is in the own row, at the left', 'the nearest cell is in the own row, at the right',
    'the answer is below 0', 'the answer is 0', 'the answer is above 0', 'all quarters have one distance', 'the distances of the quarters differ', *[f'an exact half {side} 0' for side in BOTH], 'an exact half, and each quarter has it',
    'an exact half of several values, and the distances have a ratio without a root', 'an exact half of several values at one distance', 'an exact half of several values, and the distances have a ratio with a root',
    *[f'nearer than 10^-{n} to a half, {side} it' for n in (4, 12) for side in BOTH]]


# ------------------------------------------------ faults

def put(**arguments):
    return lambda r, q: q.update(arguments)


def one_cell(v):
    def change(r, q):
        q['cells'] = [list(row) for row in q['cells']] if q['cells'] and q['cells'][0] else [[M]]
        row = r.choice(q['cells'])
        row[r.randrange(len(row))] = v
    return change


def as_a_gap(r, q):
    """-10^15 - 1 where it would be a gap, or a gap that no answer depends on."""
    q['low'] = 0
    one_cell(-V - 1)(r, q)


SIZES = [('no row', lambda r: []), ('rows without a cell', lambda r: [[]] * r.choice([1, 2, 5])), ('4,001 rows', lambda r: [[r.choice([M, 5])]] * 4_001), ('4,001 columns', lambda r: [[r.choice([M, 5])] * 4_001])]
FAULTS = [
    *[('Size', what, lambda r, q, change=change: q.update(cells=change(r))) for what, change in SIZES],
    *[('Reach', f'reach {v:,}', put(reach=v)) for v in (0, -1, 10_001)], *[('Low', f'low {v:,}', put(low=v)) for v in (-V - 1, V + 1)],
    ('Value', f'a cell {-V - 1:,}, below `low`', as_a_gap), ('Value', f'a cell {-V - 1:,}', one_cell(-V - 1)), ('Value', f'a cell {V + 1:,}', one_cell(V + 1)),
    *[('Scale', f'{name} {v:,}', put(**{name: v})) for name in 'ab' for v in (0, B + 1)]]
ORDER = ('Size', 'Reach', 'Low', 'Value', 'Scale')


def plans():
    """What is built in to be refused, in 2,000 questions: (name, cases, changes)."""
    found = []
    for name, what, change in FAULTS:
        found += [(name, (f'refused, {name}: {what}',), (change,))] * 21
    for one, two in combinations(ORDER, 2):
        first, second = ([fault for fault in FAULTS if fault[0] == name] for name in (one, two))
        if one == 'Size' and two == 'Value':             # a cell out of range beside a size out of range
            first = [('Size', '4,001 rows with a cell out of range', lambda r, q: q.update(cells=[[V + 1]] * 4_001)), ('Size', '4,001 columns with a cell out of range', lambda r, q: q.update(cells=[[-V - 1] * 4_001]))]
            second = [(two, '', lambda r, q: None)]
        for i in range(21):
            changes = first[i % len(first)][2], second[i % len(second)][2]
            found.append((one, (f'refused, {one} before {two}',), changes))
    random.Random(1).shuffle(found)
    return found


PLANS = plans()
REFUSED = list(dict.fromkeys(tag for _, tags, _ in PLANS for tag in tags))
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
            for change in reversed(changes):             # the first of two is put in last
                change(r, q)
            yield {'question': 'gaps', **q}, set(tags), {'refused': name}
            continue
        accepted += 1
        tags = set()
        found, seen = expected(q)
        look(tags, q, found, seen)
        yield {'question': 'gaps', **q}, tags, found


def questions(seed, count, answer=None):
    if answer is None:
        from raster_gaps import answer
    for q, tags, _ in made(seed, count):
        yield q, answer(q), tags


def large(seed):
    r = random.Random(f'large {seed}')

    def raster(W, H, share, size=V):
        return [[r.randint(-size, size) if r.random() < share else M for _ in range(W)] for _ in range(H)]

    one = [[r.randint(0, 9) if i % 40 else M for i in range(4_000)]]
    for name, cells, more in (
            ('40 by 40, half of it gaps', raster(40, 40, 0.5), {}), ('60 by 50, few valid cells', raster(60, 50, 0.01), {'a': B, 'b': 7}), ('70 by 40, small numbers', raster(70, 40, 0.1, 5), {'reach': 6, 'tie': 'column'}),
            ('4,000 columns', one, {'tie': 'row'}), ('4,000 rows', [[v] for v in one[0]], {'reach': 1}), ('200 by 200 without a valid cell', empty(200, 200), {})):
        q = {'cells': cells, 'low': -V, 'reach': 'size', 'tie': 'mean', 'a': 1, 'b': 1, **more}
        yield name, {'question': 'gaps', **q}, expected(q)[0]


def main():
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    from raster_gaps import answer
    reached = Counter()
    for q, tags, wanted in made(seed, count):
        got = answer(q)
        if got != wanted:
            sys.exit(f'DIFFERS: {q}\nraster_gaps.py {got}\nmade_up.py {wanted}')
        if write:
            print(json.dumps([q, got]))
        reached.update(tags)
    if write:
        return
    few = 0
    for name in ALL_CASES + sorted(set(reached) - set(ALL_CASES)):
        low = name in ALL_CASES and reached[name] * 2_000 < 20 * count
        few += low
        print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in ALL_CASES else '  (not in the list)'))
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
