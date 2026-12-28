"""Areas of classes in a watershed, step by step in the words of
experiments/coverage/class_areas/rule.md. Whole numbers only.

class_areas(W, rows, columns, a, ids, maps, fill, figures) is the rule.

a        the area of a pixel, one for each row
ids      a list of rows, each a list of pixels
maps     a list of maps, each like ids
fill     a class or M for each map
figures  a list of (terms, below); below is a selection or None
term     (weight, selection)
selection  (word, tests), the word is 'all' or 'any'
test     (number of the map, ranges)
range    (lo, hi)

The result is a list with (whole, results of the figures) for watershed 1 to W. The results of
a figure are (area, open, under, share).

The tables of section 4 are built by the functions at the end. Each gives a dictionary with
`fill` and `figures` as above, and `names`, a name for each figure, which is not an input.

`mark` is called with the name of each branch that is taken; it does nothing unless a caller
replaces it."""

M = -1_000_000
LOWEST, HIGHEST = -32_768, 32_767
MILLION = 1_000_000


class Refused(ValueError):
    """The whole input has no figures."""


def mark(branch):
    pass


# ---- section 1 ----------------------------------------------------------------------------

def R(a, b):
    """The largest whole number that is at most a / b + 1/2."""
    return (2 * a + b) // (2 * b)


# ---- section 2: refusals ------------------------------------------------------------------

def need(ok, why):
    if not ok:
        mark('refused: ' + why)
        raise Refused(why)


def within(v, lo, hi):
    return type(v) is int and lo <= v <= hi


def is_class(v):
    return within(v, LOWEST, HIGHEST)


def check_selection(selection, K):
    word, tests = selection
    need(word in ('all', 'any'), 'word')
    need(len(tests) <= 20, 'number of tests')
    for number, ranges in tests:
        need(within(number, 0, K - 1), 'map that is not there')
        need(1 <= len(ranges) <= 64, 'number of ranges')
        for lo, hi in ranges:
            need(is_class(lo) and is_class(hi), 'end of a range')
            need(lo <= hi, 'lo above hi')


def check(W, rows, columns, a, ids, maps, fill, figures):
    need(within(W, 1, 1_000_000), 'W')
    need(within(rows, 1, 1_000_000), 'number of rows')
    need(within(columns, 1, 1_000_000), 'number of columns')
    need(rows * columns <= 1_000_000_000, 'number of pixels')
    need(len(a) == rows, 'length of a')
    need(all(within(v, 1, 100_000_000_000) for v in a), 'area of a pixel')
    need(columns * sum(a) <= 10**16, 'area of the grid')
    need(len(ids) == rows and all(len(row) == columns for row in ids), 'length of id')
    need(all(within(v, 0, W) for row in ids for v in row), 'id')
    K = len(maps)
    need(1 <= K <= 20, 'number of maps')
    for one in maps:
        need(len(one) == rows and all(len(row) == columns for row in one), 'length of a map')
        need(all(is_class(v) or type(v) is int and v == M for row in one for v in row),
             'class')
    need(len(fill) == K, 'length of fill')
    need(all(is_class(v) or type(v) is int and v == M for v in fill), 'fill')
    need(1 <= len(figures) <= 200, 'number of figures')
    for terms, below in figures:
        need(1 <= len(terms) <= 20, 'number of terms')
        for weight, selection in terms:
            need(within(weight, 1, 10), 'weight')
            check_selection(selection, K)
        if below is not None:
            check_selection(below, K)


# ---- section 3 ----------------------------------------------------------------------------

def filled(c, f):
    """Step 1."""
    if c == M and f != M:
        mark('1 filled')
        return f
    if c == M:
        mark('1 missing, no fill')
    elif c == f:
        mark('1 the class of fill in the data')
    return c


def test_on(test, classes):
    """Step 2: 'open', 'yes' or 'no'."""
    number, ranges = test
    c = classes[number]
    if c == M:
        mark('2 open')
        return 'open'
    if any(lo <= c <= hi for lo, hi in ranges):
        mark('2 yes')
        return 'yes'
    mark('2 no')
    return 'no'


def select(selection, classes):
    """Step 3: 'open', 'yes' or 'no'."""
    word, tests = selection
    found = [test_on(t, classes) for t in tests]
    if word == 'all':
        if 'no' in found:
            answer = 'no'
        elif all(x == 'yes' for x in found):
            answer = 'yes'
        else:
            answer = 'open'
    else:
        if all(x == 'no' for x in found):
            answer = 'no'
        elif 'yes' in found:
            answer = 'yes'
        else:
            answer = 'open'
    mark(f'3 {word} {answer}' + (', no test' if not tests else
                                 ', beside an open test' if answer != 'open' and 'open' in found
                                 else ''))
    return answer


def figure_of(terms, below, land):
    """Step 4 for one figure. `land` has (classes, area) for the pixels of one watershed."""
    area = open_ = under = s = 0
    for classes, size in land:
        answers = [select(selection, classes) for _, selection in terms]
        b = None if below is None else select(below, classes)
        weights = sum(w for (w, _), x in zip(terms, answers) if x == 'yes')
        if answers.count('yes') > 1:
            mark('4 several terms yes on a pixel')
        area += weights * size
        if 'open' in answers or b == 'open':
            open_ += size
            mark('4 open: only below' if 'open' not in answers else
                 '4 open: a term, below is ' + str(b))
            if weights:
                mark('4 open pixel that counts in area')
        if b == 'yes':
            under += size
            s += weights * size
    if below is None:
        mark('4 no below')
        return area, open_, M, M
    if under == 0:
        mark('4 under 0, area ' + ('above 0' if area else '0'))
        return area, open_, under, M
    mark('4 share, s ' + ('= area' if s == area else 'less than area'))
    rest = 2 * (MILLION * s % under)
    mark('4 share ' + ('exact' if rest == 0 else 'a half' if rest == under else
                       'rounded down' if rest < under else 'rounded up'))
    if rest != under and abs(rest - under) * MILLION < under:
        mark('4 share very near a half')
    return area, open_, under, R(MILLION * s, under)


def class_areas(W, rows, columns, a, ids, maps, fill, figures):
    check(W, rows, columns, a, ids, maps, fill, figures)
    # Pixels of a watershed with the same classes have the same answers, so their areas are
    # added first.
    land = {}
    for r in range(rows):
        map_rows = [one[r] for one in maps]
        for w, classes in zip(ids[r], zip(*map_rows)):
            if w == 0:
                mark('pixel in no watershed')
                continue
            here = land.setdefault(w, {})
            here[classes] = here.get(classes, 0) + a[r]
    results = []
    for w in range(1, W + 1):
        if w not in land:
            mark('4 no pixels')
            results.append((M, [(M, M, M, M)] * len(figures)))
            continue
        here = [(tuple(filled(c, f) for c, f in zip(classes, fill)), size)
                for classes, size in land[w].items()]
        whole = sum(size for _, size in here)
        results.append((whole, [figure_of(terms, below, here) for terms, below in figures]))
    return results


# ---- section 4: the tables ----------------------------------------------------------------

WHOLE = ('all', [])
ANY_CLASS = (LOWEST, HIGHEST)


def ranges(*classes):
    """A single class is a number, a range is a pair."""
    return [c if isinstance(c, tuple) else (c, c) for c in classes]


def every(tests):
    """`all`, with {map: classes}."""
    return 'all', [(j, ranges(*c)) for j, c in tests.items()]


def some(tests):
    """`any`, with {map: classes}."""
    return 'any', [(j, ranges(*c)) for j, c in tests.items()]


def table(fill, *named):
    """Each of `named` is (name, selection or list of terms) or the same with `below`."""
    figures, names = [], []
    for name, terms, *below in named:
        names.append(name)
        figures.append((terms if isinstance(terms, list) else [(1, terms)],
                        below[0] if below else None))
    return {'names': names, 'fill': fill, 'figures': figures}


def streams():
    """Entry 31."""
    return table([0], *[(f'order {k}', every({0: [k]}), WHOLE) for k in range(1, 12)])


def crops(last, wanted):
    """Entries 117 and 118. Map 0 is 2017. `last` is the last year, `wanted` a list of years."""
    if not 2017 <= last <= 2036 or not all(2017 <= y <= last for y in wanted):
        raise ValueError('years from 2017 to the last one, at most 20')
    n = last - 2016
    ever = some({j: [(8, 11)] for j in range(n)})
    named = [('ever', ever)]
    for y in wanted:
        j = y - 2017
        named += [(f'{c} in {y}', every({j: [c]})) for c in (8, 9, 10, 11)]
        named += [(f'8 or 9 in {y}', every({j: [8, 9]}))]
    for y in wanted:
        j = y - 2017
        named += [(f'intensity of {y}', [(1, every({j: [8, 9]})), (2, every({j: [10]})),
                                         (3, every({j: [11]}))], ever)]
    return table([M] * n, *named)


def gain_of_forest():
    """Entry 201. Maps: forest at the start, jurisdiction, gain."""
    land = {0: [0], 1: [(1, HIGHEST)]}
    eligible = every({**land, 2: [ANY_CLASS]})
    gained = 'all', eligible[1] + [(2, ranges(1))]
    return table([M, 0, M], ('eligible', eligible), ('gained', gained, eligible))


def edge_of_forest():
    """Entry 208. Maps: change of patches, overall change, trees in most years, fringe."""
    fringe = every({3: [1]})
    loss, degradation = {0: [6, 7], 2: [1]}, {1: [-1], 2: [1]}
    return table([M, M, 0, 0], ('fringe', fringe, WHOLE),
                 ('loss', every(loss)), ('degradation', every(degradation)),
                 ('loss in the fringe', every({**loss, 3: [1]}), fringe),
                 ('degradation in the fringe', every({**degradation, 3: [1]}), fringe))


def trees_among_shrubs():
    """Entry 211. Maps: context at the start and the end, land cover at the start and the end."""
    trees = every({0: [1]})
    loss = every({0: [1], 1: [0]})
    became = (('barren', [7]), ('built', [1]), ('water 2', [2]), ('water 3', [3]),
              ('water 4', [4]), ('crops', [5, (8, 11)]), ('shrubs', [12]), ('trees', [6]),
              ('other', [0, 13]))
    return table([0] * 4, ('shrubland', every({2: [12]})),
                 ('isolated shrub', every({2: [12], 0: [0]})),
                 ('trees and shrubs', every({0: [1, 2]})), ('trees among shrubs', trees),
                 ('loss', loss, trees),
                 *[('became ' + name, every({0: [1], 1: [0], 3: classes}), loss)
                   for name, classes in became])


def tree_classes(which):
    """Entry 214. `which` is 'density', 'height' or 'change'."""
    parts = {'density': (('low', [0]), ('high', [1]), ('missing data', [2])),
             'height': (('short', [0]), ('medium', [1]), ('tall', [2]), ('missing data', [3])),
             'change': (('-2', [-2]), ('-1', [-1]), ('0', [0]), ('1', [1]), ('2', [2]),
                        ('3 or 4', [3, 4]), ('missing data', [5]))}[which]
    return table([-9999], *[(name, every({0: classes})) for name, classes in parts])


def soil_health():
    """Entry 241."""
    return table([M], ('crops', every({0: [(8, 11)]})),
                 ('trees and shrubs', every({0: [6, 12, 13]})))


def any_classes(classes):
    """Entry 337. `classes` are numbers or pairs (lo, hi)."""
    return table([M], ('classes', every({0: classes}), WHOLE))


def any_classes_any_year(classes, years):
    """Entry 338. The same classes in each of `years` maps."""
    return table([M] * years, ('classes', some({j: classes for j in range(years)})))
