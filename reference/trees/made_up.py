"""Made-up inputs for trees.py.

    python made_up.py [FIRST [COUNT]]

Makes the cases of the seeds FIRST (default 0) to FIRST + COUNT - 1 (default 12,000) and prints
how often each branch, limit, argument, shape and refusal is reached. A name with count 0 was
not reached.

    case(seed)        the name of a function of trees.py and the list of its arguments
    answer(name, args)  its result, or ['refused', reason]

A case depends on its seed only. Its arguments are lists, whole numbers and words, so that they
can be written as JSON for another program. Numbers that are not whole are words, such as '27/2'.
"""
import random
import sys
from fractions import Fraction

import trees
from trees import M, N, note

STEPS = {10: '1000/11131949', 25: '2500/11131949', 30: '3000/11131949'}      # metres / 111,319.49
UNKNOWN = ['none', 'open']


# ---------------------------------------------------------------- shapes and grids

def size(r, most=11):
    kind = r.random()
    if kind < 0.05:
        return 1, 1
    if kind < 0.12:
        return 1, r.randint(2, most)
    if kind < 0.19:
        return r.randint(2, most), 1
    return r.randint(2, most), r.randint(2, most)


def grid(r, rows):
    """w, h and a of so many rows."""
    kind = r.choice(['degrees', 'degrees', 'squares', 'squares', 'uneven', 'small', 'large'])
    note('made up: grid, ' + kind)
    if kind == 'degrees':
        latitude = r.choice(['0', '13.5', '24', '27.05', '28.6', '35', '-20', '60'])
        step = STEPS[r.choice([10, 25, 30, 30])]
        sides = trees.sides_of_rows(latitude, step, step, rows)
        w, h = sides['w'], sides['h']
    elif kind == 'squares':
        w = h = [r.choice([10_000, 25_000, 30_000, 30_000])] * rows
    elif kind == 'uneven':
        w = [r.choice([20_000, 30_000, 40_000, 60_000]) for _ in range(rows)]
        h = [r.choice([20_000, 30_000, 40_000, 60_000]) for _ in range(rows)]
    elif kind == 'small':
        w, h = [r.randint(1_000, 1_010) for _ in range(rows)], [r.choice([1_000, 1_003]) for _ in range(rows)]
    else:
        w, h = [1_000_000 - r.randint(0, 2) for _ in range(rows)], [1_000_000] * rows
    a = [y * x // 100 for y, x in zip(w, h)]
    if r.random() < 0.15:
        a = [r.choice([1, 10 ** 11, r.randint(1, 10 ** 11)]) for _ in a]
        note('made up: areas from 1 to 10^11')
    return w, h, a


def tree_map(r):
    kind = r.choice(['mixed', 'mixed', 'mixed', 'nearly full', 'block', 'holes', 'corner', 'one value', 'far apart'])
    h, w = size(r)
    if kind == 'mixed':
        share = r.choice([0.2, 0.4, 0.6, 0.8])
        rows = [[int(r.random() < share) for _ in range(w)] for _ in range(h)]
    elif kind == 'nearly full':
        rows = [[int(r.random() < 0.97) for _ in range(w)] for _ in range(h)]
    elif kind == 'one value':
        v = r.choice([0, 1, M])
        rows = [[v] * w for _ in range(h)]
        note(f'made up: map of {v} only')
    else:
        h, w = r.randint(8, 13), r.randint(8, 13)
        rows = [[0] * w for _ in range(h)]
        if kind == 'corner':                               # two blocks with one corner in common
            y, x, turn = r.randint(2, h - 2), r.randint(2, w - 2), r.random() < 0.5
            for i in range(1, h - 1):
                for j in range(1, w - 1):
                    if (i < y and (j >= x if turn else j < x)) or (i >= y and (j < x if turn else j >= x)):
                        rows[i][j] = 1
            if r.random() < 0.3:                           # what lies between the blocks is missing
                rows[y - 1][x - 1 if turn else x] = M
        elif kind == 'far apart':
            for i in range(0, h, 2):
                for j in range(0, w, r.choice([2, 3])):
                    rows[i][j] = 1
        else:                                              # a block, inside or up to the border
            top, left = r.choice([0, 1]), r.choice([0, 1])
            for i in range(top, h - r.choice([0, 1])):
                for j in range(left, w - 1):
                    rows[i][j] = 1
            if kind == 'holes':
                for _ in range(r.randint(1, 2)):
                    rows[r.randint(3, h - 4)][r.randint(3, w - 4)] = 0
    for _ in range(r.choice([0, 0, 1, 2, 5])):
        rows[r.randrange(len(rows))][r.randrange(len(rows[0]))] = M
    note('made up: trees, ' + kind)
    if len(rows) == 1 or len(rows[0]) == 1:
        note('made up: one row or one column')
    return rows


def any_map(r, h, w, values):
    return [[r.choice(values) for _ in range(w)] for _ in range(h)]


def near_a_step(r, w, h, half):
    """A length at which one more place is reached, or 1 mm beside it.

    `half` is for the ring, where a pixel begins half a pixel before its centre.
    """
    y = r.randrange(len(w))
    i, j = r.choice([(0, 1), (1, 0), (0, 2), (2, 0), (1, 1), (2, 1), (3, 1)])
    x2, y2 = (2 * j - half) * w[y] if j else 0, (2 * i - half) * h[y] if i else 0
    root = trees.isqrt((x2 ** 2 + y2 ** 2) // 4)
    return min(1_000_000, max(1, root + r.choice([-1, 0, 0, 1])))


# ---------------------------------------------------------------- one maker for each function

def sides_of_rows(r):
    if r.random() < 0.3:
        return r.choice([
            ['61', '1/3600', '1/3600', 2], ['-59.999', '1/100', '1/100', 2], ['60', '1/3600', '1/3600', 1],
            [str(60 + Fraction(1, 7200)), '1/3600', '1/3600', 1], [str(60 + Fraction(1, 7199)), '1/3600', '1/3600', 1],
            [str(-60 + Fraction(1, 7200)), '1/3600', '1/3600', 1], [str(-60 + Fraction(1, 7201)), '1/3600', '1/3600', 1],
            ['1/7200', '60001/222638982', '1/3600', 1], ['60001/442297104', '1/3600', '60001/221148552', 1],
            ['10', '0', '1/3600', 1], ['10', '1/3600', '-1/3600', 1], ['10', '1/200000', '1/3600', 1],
            ['10', '1/3600', '1/100', 1], ['10', '1/3600', '1/3600', 0]])
    latitude = r.choice([Fraction(r.randint(-60_000_000, 60_000_000), 10 ** 6), Fraction(r.randint(6, 38)), Fraction(0)])
    dx, dy = (r.choice([*STEPS.values(), '1/3600', '1/12000', '1/400']) for _ in range(2))
    return [str(latitude), dx, dy, r.randint(1, 4)]


def trees_of_classes(r):
    return [any_map(r, *size(r, 6), [*range(14), M])]


def class_maps(r, count, most):
    values = r.choice([[6, 13, 8, M], [6, 13, 8, 10, 0], [6, 7], [*range(14), M], [6, 13, 8, 10, 10, 8]])
    h, w = size(r, most)
    return [any_map(r, h, w, values) for _ in range(count)]


def trees_of_years(r):
    return class_maps(r, 3, 6) + [r.choice(['tree', 'class'])]


def trees_on_25m(r):
    return class_maps(r, 1, 12) + [r.choice(['tree', 'class'])]


def trees_of_years_on_25m(r):
    return class_maps(r, 3, 9) + [r.choice(['tree', 'class'])]


def trees_of_glc(r):
    near = [v + d for v in trees.GLC for d in (-1, 0, 1)]
    return [any_map(r, *size(r, 6), r.choice([sorted(trees.GLC), near, [0, 51, 185, 250, M, N, -51, 10 ** 12]]))]


def patches(r):
    rows = tree_map(r)
    w, h, a = grid(r, len(rows))
    join, gaps, outside = r.choice([4, 8]), r.choice(UNKNOWN), r.choice(UNKNOWN)
    least = r.choice([10 ** 8, 10 ** 8, 1, 10 ** 16, sum(a)])
    ones = [(y, x) for y, row in enumerate(rows) for x, v in enumerate(row) if v == 1]
    if ones and r.random() < 0.6:                          # the area of one of its patches, or 1 beside it
        patch = trees.patch_of(rows, r.choice(ones), trees.SIDES + (trees.CORNERS if join == 8 else []))
        least = sum(a[y] for y, _ in patch) + r.choice([-1, 0, 0, 1])
    least = min(10 ** 16, max(1, least))
    width = r.choice([50_000, 50_000, 2 * w[0], 1, near_a_step(r, w, h, 1), near_a_step(r, w, h, 1)])
    if w[0] < 2_000:
        width = r.choice([1_500, 2_500, 5_000, near_a_step(r, w, h, 1)])
    elif w[0] > 900_000 and r.random() < 0.7:
        width = r.choice([1_000_000, 500_000, 500_001])
    return [rows, w, h, a, join, least, width, gaps, outside]


def change_of_patches(r):
    h, w = size(r, 6)
    return [any_map(r, h, w, [0, 1, 2, M]) for _ in range(2)]


def context(r):
    values = r.choice([[12, 12, 12, 6, 7], [12] * 12 + [6, 13, 7], [12] * 8 + [6, 7, M], [12] * 8 + [13, 5, 0],
                       [*range(14), M], [6, 13, 7], [12, 6, M, M]])
    h, w = size(r, 9)
    rows = any_map(r, h, w, values)
    w, h, _ = grid(r, len(rows))
    circle = r.choice([100_000, 100_000, 1, near_a_step(r, w, h, 0), near_a_step(r, w, h, 0), near_a_step(r, w, h, 0)])
    if w[0] < 2_000:
        circle = r.choice([1_002, 3_333, 4_000, near_a_step(r, w, h, 0)])
    elif w[0] > 900_000 and r.random() < 0.7:
        circle = r.choice([1_000_000, 999_999])
    elif r.random() < 0.4:                                 # a small circle, where few votes decide
        circle = max(w[0], h[0])
    return [rows, w, h, circle, r.choice(UNKNOWN), r.choice(UNKNOWN)]


def context_of_years(r):
    h, w = size(r, 6)
    values = r.choice([[0, 1, 2, M], [0, 1, 2]])
    return [any_map(r, h, w, values) for _ in range(3)] + [r.choice(['smallest', 'middle'])]


def canopy(r):
    kind = r.choice(['density', 'height'])
    h, w = size(r, 6)
    return [any_map(r, h, w, [0, 1, 2, M] + ([3] if kind == 'height' else [])), any_map(r, h, w, [0, 1, 1, M]),
            kind, r.choice(['drop', 'name']), r.choice(UNKNOWN)]


def overall_change(r):
    h, w = size(r, 8)
    changes = r.choice([[0, 1, 2, 3, 4, 5, M], [0, 1, 1, 1, 3], [1]])
    return [any_map(r, h, w, changes), any_map(r, h, w, changes), any_map(r, h, w, [*range(-2, 6), M, M, M]),
            r.choice(['drop', 'name']), r.choice(['order', 'open']), r.choice(UNKNOWN)]


MAKERS = [sides_of_rows, trees_of_classes, trees_of_years, trees_on_25m, trees_of_glc, patches, change_of_patches,
          context, context_of_years, canopy, overall_change, trees_of_years_on_25m]

# For each function, what its arguments are, so that one of them can be spoiled.
KINDS = {
    'trees_of_classes': ['map'], 'trees_of_years': ['map', 'map', 'map', 'word'], 'trees_on_25m': ['map', 'word'],
    'trees_of_years_on_25m': ['map', 'map', 'map', 'word'],
    'trees_of_glc': ['any map'], 'change_of_patches': ['map', 'map'],
    'patches': ['map', 'side', 'side', 'area', 'join', 'least', 'length', 'word', 'word'],
    'context': ['map', 'side', 'side', 'length', 'word', 'word'], 'context_of_years': ['map', 'map', 'map', 'word'],
    'canopy': ['map', 'map', 'word', 'word', 'word'],
    'overall_change': ['map', 'map', 'map', 'word', 'word', 'word']}
LIMITS = {'side': (1_000, 1_000_000), 'area': (1, 10 ** 11), 'least': (1, 10 ** 16), 'length': (1, 1_000_000)}


def spoil(r, name, args):
    """Changes one argument so that the whole input has to be refused."""
    place = r.randrange(len(args))
    kind = KINDS[name][place]
    if kind in ('map', 'any map'):
        ways = ['no row', 'no column', 'ragged', 'fraction'] + ['value'] * 3 * (kind == 'map')
        maps = [k for k in KINDS[name] if 'map' in k]
        ways += ['other size'] * 2 * (len(maps) > 1)
        how, rows = r.choice(ways), args[place]
        if how == 'no row':
            args[place] = []
        elif how == 'no column':
            args[place] = [[] for _ in rows]
        elif how == 'ragged':
            args[place] = rows + [rows[0] + rows[0][:1]]
        elif how == 'other size':
            args[place] = rows + rows[:1]
        else:
            y, x = r.randrange(len(rows)), r.randrange(len(rows[0]))
            rows[y][x] = 0.5 if how == 'fraction' else r.choice([14, -3, 99, N, M - 1, M + 1])
    elif kind in LIMITS:
        low, high = LIMITS[kind]
        bad = r.choice([low - 1, high + 1])
        if not isinstance(args[place], list):
            args[place] = bad
        elif r.random() < 0.3:
            args[place] = r.choice([args[place][:-1], args[place] + args[place][:1]])
        else:
            args[place][r.randrange(len(args[place]))] = bad
    else:
        args[place] = r.choice([0, 6]) if kind == 'join' else r.choice(['', 'nothing'])
    return args


def case(seed):
    r = random.Random(f'trees {seed}')
    make = MAKERS[seed % len(MAKERS)]
    args = make(r)
    if make is not sides_of_rows and r.random() < 0.12:
        args = spoil(r, make.__name__, args)
    return make.__name__, args


def answer(name, args):
    try:
        return getattr(trees, name)(*args)
    except trees.Refused as why:
        return ['refused', str(why)]


def refused(result):
    return isinstance(result, list) and result[0] == 'refused'


# ---------------------------------------------------------------- what is reached

def matters(name, args, result):
    """Counts the cases where one step of a limit changes the result, or one other argument does."""
    before = trees.seen.copy()
    places = {'patches': {'join': 4, 'least': 5, 'width': 6, 'gaps': 7, 'outside': 8},
              'context': {'circle': 3, 'gaps': 4, 'outside': 5}, 'trees_of_years': {'vote': 3},
              'trees_on_25m': {'vote': 1}, 'context_of_years': {'tie': 3}, 'canopy': {'blank': 3, 'gaps': 4},
              'overall_change': {'blank': 3, 'clash': 4, 'gaps': 5},
              'trees_of_years_on_25m': {'vote': 3}}.get(name, {})
    other = {'none': 'open', 'open': 'none', 'tree': 'class', 'class': 'tree', 'smallest': 'middle', 'middle': 'smallest',
             'drop': 'name', 'name': 'drop', 'order': 'open', 4: 8, 8: 4}
    found = []
    for argument, place in places.items():
        old = args[place]
        if argument in ('least', 'width', 'circle'):
            changed = {'one more': old + 1, 'one less': old - 1}
        elif argument == 'clash':
            changed = {'the other word': 'order' if old == 'open' else 'open'}
        else:
            changed = {'the other one': other[old]}
        for how, value in changed.items():
            new = answer(name, args[:place] + [value] + args[place + 1:])
            if new != result and not refused(new):
                found.append(f'matters: {name}, {argument}, {how}')
    if name == 'trees_of_years_on_25m':
        # What two other orders of the steps give: 25 m before the years, and trees asked for between the steps.
        *years, vote = args
        single = [trees.trees_on_25m(rows, vote) for rows in years]
        as_classes = [[[M if t == M else 6 if t else 7 for t in row] for row in rows] for rows in single]
        if trees.trees_of_years(*as_classes, 'tree') != result:
            found.append(f'matters: years before 25 m, {vote}')
        between = [[M if t == M else 6 if t else 7 for t in row] for row in trees.trees_of_years(*years, vote)]
        if trees.trees_on_25m(between, vote) != result:
            found.append(f'matters: trees asked for last, {vote}')
    trees.seen.clear()
    trees.seen.update(before)
    for f in found:
        note(f)


def expected_names():
    """Every name that a run should reach."""
    words = '''argument: blank = drop|argument: blank = name|argument: clash = open|argument: clash = order
argument: gaps = none|argument: gaps = open|argument: join = 4|argument: join = 8|argument: kind = density
argument: kind = height|argument: outside = none|argument: outside = open|argument: tie = middle
argument: tie = smallest|argument: vote = class|argument: vote = tree
25 m: all 25 quarters|25 m: nothing known|25 m: some without weight|25 m: tie|25 m: tie that decides
25 m: trees half a quarter beside the half|25 m: trees have exactly half
among: just enough shrubs|among: one shrub too few|among: no|among: no, with something unknown|among: not known
among: pixel missing
among: the last missing pixel decides
among: yes|among: yes, with something unknown
contexts: 1 missing, no two agree|contexts: 2 missing, no two agree|contexts: 3 missing, no two agree
contexts: two or three agree|contexts: two or three agree, one missing
glc: 0|glc: forest|glc: mangrove|glc: no class|glc: other class
grid: north of the equator|grid: south of the equator
made up: areas from 1 to 10^11|made up: map of 0 only|made up: map of 1 only
made up: map of -1000000 only|made up: one row or one column
patch: area 1 above the least|patch: area 1 below the least|patch: area equal to the least|patch: large
patch: large, beside something unknown|patch: map without trees|patch: size not known|patch: small
ring: inside|ring: no trees|ring: not known|ring: size missing|ring: small patch|ring: yes
ring: yes, beside something unknown
shrub: near such a tree|shrub: near such a tree, and something unknown|shrub: not known|shrub: not near such a tree
years: 2 say 0|years: 2 say 1|years: 3 say 0|years: 3 say 1|years: 1 missing, no two agree
years: 2 missing, no two agree|years: 3 missing, no two agree|years: all differ, middle known
years: all differ, middle missing|years: most often a class|years: most often missing
refused: no pixel|refused: too many pixels|refused: rows of different lengths|refused: maps of different sizes
refused: not a whole number|refused: value out of its range|refused: number of widths|refused: number of heights
refused: number of areas|refused: widths out of range|refused: heights out of range|refused: areas out of range
refused: least out of range|refused: width out of range|refused: circle out of range|refused: join is none of its words
refused: gaps is none of its words|refused: outside is none of its words|refused: vote is none of its words
refused: tie is none of its words|refused: kind is none of its words|refused: blank is none of its words
refused: clash is none of its words|grid: a side with exactly half a mm|refused: centre of a row beyond 60 degrees
refused: step of the grid not above 0
refused: pixel side out of range
matters: patches, join, the other one|matters: patches, least, one more|matters: patches, least, one less
matters: patches, width, one more|matters: patches, width, one less|matters: patches, gaps, the other one
matters: patches, outside, the other one|matters: context, circle, one more|matters: context, circle, one less
matters: context, gaps, the other one|matters: context, outside, the other one
matters: trees_of_years, vote, the other one|matters: trees_on_25m, vote, the other one
matters: context_of_years, tie, the other one|matters: canopy, blank, the other one
matters: canopy, gaps, the other one|matters: overall_change, gaps, the other one
matters: trees_of_years_on_25m, vote, the other one|matters: years before 25 m, tree
matters: years before 25 m, class|matters: trees asked for last, class
matters: overall_change, blank, the other one|matters: overall_change, clash, the other word'''
    names = {n for line in words.split('\n') for n in line.split('|')}
    names |= {f'change: {c}' for c in [*range(9), M]}
    names |= {f'contexts: tie, {t}, middle {c}' for t in ('smallest', 'middle') for c in range(3)}
    names |= {f'canopy: trees {t}, class {c}' for t in (0, 1, M) for c in ('known', 'missing')}
    names |= {'made up: grid, ' + g for g in ('degrees', 'squares', 'uneven', 'small', 'large')}
    names |= {'made up: trees, ' + k for k in (
        'mixed', 'nearly full', 'block', 'holes', 'corner', 'one value', 'far apart')}
    # Which lines of the overall change meet: 2 with 4 and 5 with 6 exclude each other, 7 after 3
    # needs 2 or 4, and 6 replaces the 0 of line 2 only.
    names |= {'overall: lines ' + k for k in (
        '1 12 13 14 123 134 125 126 1235 17 127 147 1237 1347 1257 1267 12357 '
        '18 128 138 148 1258 1268 178 1278 12578 12678').split()}
    return names


def by_hand():
    """Inputs that are too large or too slow for the random cases."""
    row = [0] * 10_000
    yield 'trees_of_glc', [[row] * 100_001]
    yield 'patches', [[[1]], [1_000], [1_000], [1], 8, 1, 1_000_000, 'open', 'open']
    yield 'context', [[[6]], [1_000], [1_000], 1_000_000, 'open', 'none']


def main(first=0, count=12_000):
    trees.seen.clear()
    for seed in range(first, first + count):
        name, args = case(seed)
        result = answer(name, args)
        if refused(result):
            note(f'cases: {name}, refused')
        else:
            note(f'cases: {name}, answered')
            matters(name, args, result)
    for name, args in by_hand():
        answer(name, args)
    for name in sorted(expected_names() | set(trees.seen)):
        print(f'{trees.seen[name]:9,}  {name}' + ('' if name in expected_names() or name.startswith('cases: ')
                                                  else '   (not in the list of names)'))
    missed = [name for name in expected_names() if not trees.seen[name]]
    print(f'{count:,} cases, {len(expected_names())} names, {len(missed)} not reached')


if __name__ == '__main__':
    main(*map(int, sys.argv[1:]))
