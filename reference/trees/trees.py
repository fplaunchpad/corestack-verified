"""Trees, patches, trees among shrubs, canopy and change: a plain program for
experiments/coverage/trees/rule.md.

A map is a list of rows, a row a list of whole numbers; row 0 is the northern one. Every
number is a whole number or a fraction. Lengths are in mm, areas in square cm. Distances
are compared by their squares, so no root is taken. `Refused` is raised where the rule
gives no result at all. No function changes its inputs.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt

M = -1_000_000            # missing
N = -9_999                # known to be no forest, part D only
TREES = (6, 13)
SHRUB = 12
OTHER_LAND = 7            # stands for land without trees or shrubs
MOST_PIXELS = 1_000_000_000

seen = Counter()          # how often each branch was reached, for made_up.py


def note(name):
    seen[name] += 1


class Refused(Exception):
    pass


def refuse_if(bad, why):
    if bad:
        note('refused: ' + why)
        raise Refused(why)


def whole(v):
    return type(v) is int


# ---------------------------------------------------------------- what is refused

def check_maps(*maps_and_values):
    """Each argument is a pair: a map, and the values it may hold beside `M` (None for all)."""
    maps = [rows for rows, _ in maps_and_values]
    for rows in maps:
        refuse_if(not rows or not rows[0], 'no pixel')
        refuse_if(len(rows) * len(rows[0]) > MOST_PIXELS, 'too many pixels')
        refuse_if(any(len(row) != len(rows[0]) for row in rows), 'rows of different lengths')
    refuse_if(any((len(rows), len(rows[0])) != (len(maps[0]), len(maps[0][0])) for rows in maps),
              'maps of different sizes')
    for rows, values in maps_and_values:
        refuse_if(any(not whole(v) for row in rows for v in row), 'not a whole number')
        refuse_if(values is not None and any(v != M and v not in values for row in rows for v in row),
                  'value out of its range')


def check_per_row(numbers, rows, least, most, name):
    refuse_if(len(numbers) != len(rows), f'number of {name}')
    refuse_if(any(not whole(v) or not least <= v <= most for v in numbers), f'{name} out of range')


def check_number(v, least, most, name):
    refuse_if(not whole(v) or not least <= v <= most, f'{name} out of range')


def check_word(word, words, name):
    refuse_if(word not in words, f'{name} is none of its words')
    note(f'argument: {name} = {word}')


def each(f, *maps):
    """The map that has f of the values of `maps` at each pixel."""
    return [[f(*values) for values in zip(*rows)] for rows in zip(*maps)]


# ---------------------------------------------------------------- section 2: grid and distances

# The ellipsoid WGS84: half of its long axis in mm, and the square of its eccentricity.
AXIS = 6_378_137_000
FLATTENING = 1 / Fraction('298.257223563')
E2 = FLATTENING * (2 - FLATTENING)
# pi lies between these two.
PI_LOW = Fraction('3.14159265358979323846264338327950288419716939937510')
PI_HIGH = PI_LOW + Fraction(1, 10 ** 50)
FINE = 10 ** 45


def sine_between(x):
    """Two fractions with sin x between them, for x from 0 to 1.6.

    The terms of the series get smaller and change their sign, so the sine lies between any
    two sums that follow each other. The last term used is below 1.6^41 / 41!, about 10^-41.
    """
    term = total = before = x
    for k in range(2, 42, 2):
        before = total
        term = -term * x * x / (k * (k + 1))
        total += term
    return min(before, total), max(before, total)


def nearest_to_root(low, high):
    """The whole number nearest to the root of a number between `low` and `high`.

    floor(2 k) is the root, rounded down, of floor(4 k^2). If both ends give one answer, it is
    the exact one. Otherwise the program stops and does not guess.
    """
    ends = {(isqrt(int(4 * q)) + 1) // 2 for q in (low, high)}
    assert len(ends) == 1, 'too close to a half'
    return ends.pop()


def half_up(x):
    down = x.numerator // x.denominator
    if x - down == Fraction(1, 2):
        note('grid: a side with exactly half a mm')
    return down + (x - down >= Fraction(1, 2))


def mm_in_a_degree(latitude):
    """kx to the east and ky to the north, whole numbers. `latitude` is from -60 to 60."""
    angle = abs(Fraction(latitude)) / 180
    low = sine_between(Fraction(int(angle * PI_LOW * FINE), FINE))[0] ** 2
    high = sine_between(Fraction(int(angle * PI_HIGH * FINE) + 1, FINE))[1] ** 2

    # Squares of kx and ky. The first falls and the second grows with the square s of the sine.
    def kx2(s, pi):
        return (pi / 180 * AXIS) ** 2 * (1 - s) / (1 - E2 * s)

    def ky2(s, pi):
        return (pi / 180 * AXIS * (1 - E2)) ** 2 / (1 - E2 * s) ** 3

    return (nearest_to_root(kx2(high, PI_LOW), kx2(low, PI_HIGH)),
            nearest_to_root(ky2(low, PI_LOW), ky2(high, PI_HIGH)))


def sides(latitude, dx, dy):
    """Width and height in mm of a pixel of dx by dy degrees with its centre at `latitude`.

    A number is anything that `Fraction` takes, such as 13, '13.5' or '3000/11131949'.
    """
    latitude, dx, dy = Fraction(latitude), Fraction(dx), Fraction(dy)
    refuse_if(abs(latitude) > 60, 'centre of a row beyond 60 degrees')
    refuse_if(dx <= 0 or dy <= 0, 'step of the grid not above 0')
    kx, ky = mm_in_a_degree(latitude)
    w, h = half_up(kx * dx), half_up(ky * dy)
    for side in (w, h):
        refuse_if(not 1_000 <= side <= 1_000_000, 'pixel side out of range')
    return w, h


def sides_of_rows(north, dx, dy, rows):
    """The lists w and h of a grid in degrees. `north` is the latitude of its northern side."""
    refuse_if(rows < 1, 'no pixel')
    pairs = [sides(Fraction(north) - (r + Fraction(1, 2)) * Fraction(dy), dx, dy) for r in range(rows)]
    note('grid: south of the equator' if Fraction(north) <= 0 else 'grid: north of the equator')
    return {'w': [w for w, _ in pairs], 'h': [h for _, h in pairs]}


def all_four(near):
    """The steps (rows, columns) in all directions for which near(i, j) holds, i and j 0 or more."""
    steps, i = set(), 0
    while near(i, 0):
        j = 0
        while near(i, j):
            steps |= {(i, j), (i, -j), (-i, j), (-i, -j)}
            j += 1
        i += 1
    return sorted(steps)


@lru_cache(maxsize=64)
def steps_of_circle(w, h, circle):
    """Centre to centre, at most `circle`."""
    return all_four(lambda i, j: (j * w) ** 2 + (i * h) ** 2 <= circle ** 2)


@lru_cache(maxsize=64)
def steps_of_ring(w, h, width):
    """Centre to the nearest point of the other pixel, less than `width`. All lengths doubled."""
    def near(i, j):
        x = (2 * j - 1) * w if j else 0
        y = (2 * i - 1) * h if i else 0
        return x ** 2 + y ** 2 < (2 * width) ** 2
    return all_four(near)


def value_at(rows, y, x, beyond):
    """The value of a pixel, or `beyond` for a place that is not on the grid."""
    return rows[y][x] if 0 <= y < len(rows) and 0 <= x < len(rows[0]) else beyond


# ---------------------------------------------------------------- section 3: trees

CLASSES = range(0, 14)
GLC = {10, 11, 12, 20, 51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 120, 121, 122, 130, 140, 150, 152, 153,
       181, 182, 183, 184, 185, 186, 187, 190, 200, 201, 202, 210, 220}
GLC_FOREST = {51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185}


def read_class(c):
    return M if c == 0 else c


def has_trees(c):
    return M if c == M else int(c in TREES)


def trees_of_classes(classes):
    check_maps((classes, CLASSES))
    return each(lambda c: has_trees(read_class(c)), classes)


def before_the_vote(rows, vote):
    """What the steps of part A work on: classes or M, or with `tree` the answers 1, 0 or M."""
    rows = each(read_class, rows)
    return each(has_trees, rows) if vote == 'tree' else rows


def after_the_vote(rows, vote):
    return each(has_trees, rows) if vote == 'class' else rows


def years_step(three_maps, vote):
    def by_tree(*answers):
        for answer in (1, 0):
            if answers.count(answer) >= 2:
                note(f'years: {answers.count(answer)} say {answer}')
                return answer
        note(f'years: {answers.count(M)} missing, no two agree')
        return M

    def by_class(*three):
        for c in three:
            if three.count(c) >= 2:
                note('years: most often missing' if c == M else 'years: most often a class')
                return c
        note('years: all differ, middle ' + ('missing' if three[1] == M else 'known'))
        return three[1]

    return each(by_tree if vote == 'tree' else by_class, *three_maps)


def shared(old, new):
    """How many halves of an old pixel lie in a new one, along one side."""
    return max(0, min(2 * old + 2, 5 * new + 5) - max(2 * old, 5 * new))


def step_25m(rows, vote):
    """`rows` holds what `before_the_vote` or `years_step` gives."""
    height, width = len(rows), len(rows[0])

    def new_pixel(ny, nx):
        weight = Counter()
        for y in range(5 * ny // 2, min(height, 5 * ny // 2 + 3)):
            for x in range(5 * nx // 2, min(width, 5 * nx // 2 + 3)):
                if rows[y][x] != M:
                    weight[rows[y][x]] += shared(y, ny) * shared(x, nx)
        known = sum(weight.values())
        if known == 0:
            note('25 m: nothing known')
            return M
        note('25 m: all 25 quarters' if known == 25 else '25 m: some without weight')
        if vote == 'tree':
            if 2 * weight[1] == known:
                note('25 m: trees have exactly half')
            if abs(2 * weight[1] - known) == 1:
                note('25 m: trees half a quarter beside the half')
            return int(2 * weight[1] > known)
        first = [c for c in sorted(weight) if weight[c] == max(weight.values())]
        if len(first) > 1:
            note('25 m: tie' + (' that decides' if len({c in TREES for c in first}) > 1 else ''))
        return first[0]

    return [[new_pixel(ny, nx) for nx in range(-(-2 * width // 5))] for ny in range(-(-2 * height // 5))]


def trees_of_years(first, middle, last, vote):
    """Most of three years, from three maps of classes, without a change of grid."""
    check_maps((first, CLASSES), (middle, CLASSES), (last, CLASSES))
    check_word(vote, ('tree', 'class'), 'vote')
    three = [before_the_vote(rows, vote) for rows in (first, middle, last)]
    return after_the_vote(years_step(three, vote), vote)


def trees_on_25m(classes, vote):
    """From one map of classes with pixels of 10 m to a map of trees with pixels of 25 m."""
    check_maps((classes, CLASSES))
    check_word(vote, ('tree', 'class'), 'vote')
    return after_the_vote(step_25m(before_the_vote(classes, vote), vote), vote)


def trees_of_years_on_25m(first, middle, last, vote):
    """Both steps: the years on the grid of 10 m, and their result to 25 m."""
    check_maps((first, CLASSES), (middle, CLASSES), (last, CLASSES))
    check_word(vote, ('tree', 'class'), 'vote')
    three = [before_the_vote(rows, vote) for rows in (first, middle, last)]
    return after_the_vote(step_25m(years_step(three, vote), vote), vote)


def trees_of_glc(codes):
    """From the classes of GLC-FCS30D. No whole number is refused."""
    check_maps((codes, None))

    def one(c):
        kind = 'forest' if c in GLC_FOREST else 'other class' if c in GLC else 'no class'
        note('glc: ' + ('0' if c == 0 else 'mangrove' if c == 185 else kind))
        return {'forest': 1, 'other class': 0, 'no class': M}[kind]

    return each(one, codes)


# ---------------------------------------------------------------- section 4: patches

UNKNOWN = ('none', 'open')
SIDES = [(-1, 0), (1, 0), (0, -1), (0, 1)]
CORNERS = [(-1, -1), (-1, 1), (1, -1), (1, 1)]


def gaps_as_0(rows):
    return each(lambda v: 0 if v == M else v, rows)


def patch_of(trees, start, neighbours):
    """The set of pixels that one reaches from `start` over tree pixels."""
    patch, to_do = {start}, [start]
    while to_do:
        y, x = to_do.pop()
        for dy, dx in neighbours:
            place = (y + dy, x + dx)
            if place not in patch and value_at(trees, *place, 0) == 1:
                patch.add(place)
                to_do.append(place)
    return patch


def sizes(trees, a, neighbours, least, beyond):
    size = each(lambda t: M if t == M else 2, trees)
    done = set()
    for y in range(len(trees)):
        for x in range(len(trees[0])):
            if trees[y][x] != 1 or (y, x) in done:
                continue
            patch = patch_of(trees, (y, x), neighbours)
            done |= patch
            area = sum(a[py] for py, _ in patch)
            around = {value_at(trees, py + dy, px + dx, beyond) for py, px in patch for dy, dx in neighbours}
            if abs(area - least) <= 1:
                note('patch: area ' + {-1: '1 below', 0: 'equal to', 1: '1 above'}[area - least] + ' the least')
            if area >= least:
                answer = 1
                note('patch: large' + (', beside something unknown' if M in around else ''))
            elif M in around:
                answer = M
                note('patch: size not known')
            else:
                answer = 0
                note('patch: small')
            for py, px in patch:
                size[py][px] = answer
    return size


def ring_of(trees, size, w, h, width, beyond):
    def one(y, x):
        if size[y][x] != 1:
            note({M: 'ring: size missing', 0: 'ring: small patch', 2: 'ring: no trees'}[size[y][x]])
            return M if size[y][x] == M else 0
        near = {value_at(trees, y + dy, x + dx, beyond) for dy, dx in steps_of_ring(w[y], h[y], width)}
        if 0 in near:
            note('ring: yes' + (', beside something unknown' if M in near else ''))
            return 1
        note('ring: not known' if M in near else 'ring: inside')
        return M if M in near else 0

    return [[one(y, x) for x in range(len(trees[0]))] for y in range(len(trees))]


def patches(trees, w, h, a, join, least, width, gaps, outside):
    """The size of the patch and the ring, for each pixel of a map of trees (1, 0, M)."""
    check_maps((trees, (0, 1)))
    check_per_row(w, trees, 1_000, 1_000_000, 'widths')
    check_per_row(h, trees, 1_000, 1_000_000, 'heights')
    check_per_row(a, trees, 1, 10 ** 11, 'areas')
    check_word(join, (4, 8), 'join')
    check_number(least, 1, 10 ** 16, 'least')
    check_number(width, 1, 1_000_000, 'width')
    check_word(gaps, UNKNOWN, 'gaps')
    check_word(outside, UNKNOWN, 'outside')
    if gaps == 'none':
        trees = gaps_as_0(trees)
    beyond = M if outside == 'open' else 0
    if not any(1 in row for row in trees):
        note('patch: map without trees')
    size = sizes(trees, a, SIDES + (CORNERS if join == 8 else []), least, beyond)
    return {'size': size, 'ring': ring_of(trees, size, w, h, width, beyond)}


CHANGE = {(0, 0): 0, (0, 1): 2, (0, 2): 6,
          (1, 0): 3, (1, 1): 1, (1, 2): 7,
          (2, 0): 4, (2, 1): 5, (2, 2): 8}


def change_of_patches(size1, size2):
    check_maps((size1, (0, 1, 2)), (size2, (0, 1, 2)))

    def one(before, after):
        answer = M if M in (before, after) else CHANGE[before, after]
        note(f'change: {answer}')
        return answer

    return each(one, size1, size2)


# ---------------------------------------------------------------- section 5: trees among shrubs

def context(classes, w, h, circle, gaps, outside):
    """One year: 1 tree among shrubs, 2 shrub near such a tree, 0 neither, M."""
    check_maps((classes, CLASSES))
    check_per_row(w, classes, 1_000, 1_000_000, 'widths')
    check_per_row(h, classes, 1_000, 1_000_000, 'heights')
    check_number(circle, 1, 1_000_000, 'circle')
    check_word(gaps, UNKNOWN, 'gaps')
    check_word(outside, UNKNOWN, 'outside')
    land = each(read_class, classes)
    if gaps == 'none':
        land = each(lambda c: OTHER_LAND if c == M else c, land)
    beyond_land = M if outside == 'open' else OTHER_LAND
    beyond_among = M if outside == 'open' else 0

    def in_circle(rows, y, x, beyond):
        return [value_at(rows, y + dy, x + dx, beyond) for dy, dx in steps_of_circle(w[y], h[y], circle)]

    def among_shrubs(y, x):
        if land[y][x] == M:
            note('among: pixel missing')
            return M
        if land[y][x] not in TREES:
            return 0
        around = in_circle(land, y, x, beyond_land)
        n, s, u = len(around), around.count(SHRUB), around.count(M)
        # n is odd: with each place but the middle, the circle holds the one opposite to it.
        assert n % 2 == 1
        if 2 * s - n == 1:
            note('among: just enough shrubs')
        if 2 * s - n == -1:
            note('among: one shrub too few')
        if u and 2 * (s + u) - n == 1:
            note('among: the last missing pixel decides')
        if 2 * s > n:
            note('among: yes' + (', with something unknown' if u else ''))
            return 1
        if 2 * (s + u) <= n:
            note('among: no' + (', with something unknown' if u else ''))
            return 0
        note('among: not known')
        return M

    places = [[(y, x) for x in range(len(land[0]))] for y in range(len(land))]
    among = each(lambda place: among_shrubs(*place), places)

    def one(place):
        y, x = place
        if land[y][x] != SHRUB:
            return among[y][x]
        around = in_circle(among, y, x, beyond_among)
        if 1 in around:
            note('shrub: near such a tree' + (', and something unknown' if M in around else ''))
            return 2
        note('shrub: not known' if M in around else 'shrub: not near such a tree')
        return M if M in around else 0

    return each(one, places)


def context_of_years(first, middle, last, tie):
    check_maps(*((rows, (0, 1, 2)) for rows in (first, middle, last)))
    check_word(tie, ('smallest', 'middle'), 'tie')

    def one(*three):
        for c in (0, 1, 2):
            if three.count(c) >= 2:
                note('contexts: two or three agree' + (', one missing' if M in three else ''))
                return c
        if M in three:
            note(f'contexts: {three.count(M)} missing, no two agree')
            return M
        note(f'contexts: tie, {tie}, middle {three[1]}')
        return 0 if tie == 'smallest' else three[1]

    return each(one, first, middle, last)


# ---------------------------------------------------------------- section 6: canopy, overall change

NO_DATA = {'density': 2, 'height': 3}


def canopy(classes, trees, kind, blank, gaps):
    """`kind` is density or height. `gaps` is for the trees only."""
    check_word(kind, ('density', 'height'), 'kind')
    check_maps((classes, range(NO_DATA[kind] + 1)), (trees, (0, 1)))
    check_word(blank, ('drop', 'name'), 'blank')
    check_word(gaps, UNKNOWN, 'gaps')
    if gaps == 'none':
        trees = gaps_as_0(trees)

    def one(v, tree):
        note(f'canopy: trees {tree}, class {"missing" if v == M else "known"}')
        if tree == M:
            return M
        if tree == 0:
            return N
        if v != M:
            return v
        return N if blank == 'drop' else NO_DATA[kind]

    return each(one, classes, trees)


def overall_change(loss, gain, health, blank, clash, gaps):
    """`gaps` is for `loss` and `gain`, not for `health`."""
    check_maps((loss, range(6)), (gain, range(6)), (health, range(-2, 6)))
    check_word(blank, ('drop', 'name'), 'blank')
    check_word(clash, ('order', 'open'), 'clash')
    check_word(gaps, UNKNOWN, 'gaps')
    if gaps == 'none':
        loss, gain = gaps_as_0(loss), gaps_as_0(gain)

    def one(lost, gained, healthy):
        lines, result = '1', N
        if gained == 1:
            lines, result = lines + '2', 0
        if 2 <= lost <= 5:
            lines, result = lines + '3', -2
        if 2 <= gained <= 5:
            lines, result = lines + '4', 2
        if gained == 1 and healthy in (-1, 1, 3, 4, 5):
            lines, result = lines + '5', healthy
        if gained == 1 and healthy == M and blank == 'name' and result == 0:
            lines, result = lines + '6', 5
        just_one_stays = (lost == 1) != (gained == 1)
        both_change = 2 <= lost <= 5 and 2 <= gained <= 5
        if clash == 'open' and (just_one_stays or both_change):
            lines, result = lines + '7', M
        if M in (lost, gained):
            lines, result = lines + '8', M
        note('overall: lines ' + lines)
        return result

    return each(one, loss, gain, health)
