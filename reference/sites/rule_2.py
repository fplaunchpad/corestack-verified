"""What the soil has, and what a site is like: a plain program for
experiments/coverage/sites/rule_2.md, with a function for each section.

Whole numbers are int, quotients are Fraction, and nothing is ever a float. A missing value is
None, and a flat pixel is 'flat'. Reasons to refuse are raised as in rule_1.py.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache

from rule_1 import caller_error_unless, nearest, note, one_of, refuse_unless, whole

FLAT = 'flat'

# ---------------------------------------------------------------- section 2

SECTORS = ('north', 'north-east', 'east', 'south-east', 'south', 'south-west', 'west', 'north-west')


def sector_of(X, Y):
    a, b = abs(X), abs(Y)
    if a < b and (a + b)**2 < 2 * b**2:
        name = 'north' if Y > 0 else 'south'
    elif b < a and (a + b)**2 < 2 * a**2:
        name = 'east' if X > 0 else 'west'
    else:
        name = ('north' if Y > 0 else 'south') + '-' + ('east' if X > 0 else 'west')
    return SECTORS.index(name)


def arctan_bounds(t, narrow):
    """Two fractions around the angle, in radians, whose tangent is t, for 0 <= t <= 1/2.
    The sums of t - t^3/3 + t^5/5 - ... lie above and below it in turn."""
    total, before, power, k = t, Fraction(0), t, 0
    while abs(total - before) > narrow:
        k += 1
        power *= -t * t
        total, before = total + power / (2 * k + 1), total
    return min(total, before), max(total, before)


@lru_cache(None)
def pi_bounds():
    """pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    low5, high5 = arctan_bounds(Fraction(1, 5), Fraction(1, 10**20))
    low239, high239 = arctan_bounds(Fraction(1, 239), Fraction(1, 10**20))
    return 16 * low5 - 4 * high239, 16 * high5 - 4 * low239


def degrees_bounds(t):
    """Two fractions around the angle, in degrees, whose tangent is t, for 0 <= t <= 1/2."""
    low, high = arctan_bounds(t, Fraction(1, 10**16))
    low_pi, high_pi = pi_bounds()
    return 180 * low / high_pi, 180 * high / low_pi


def aspect_bounds(X, Y):
    """Two fractions around the angle from north, clockwise, to (X, Y), in degrees."""
    a, b = abs(X), abs(Y)
    # First the angle from the line north-south, from 0 to 90 degrees. Its tangent is a / b.
    if 2 * a <= b:
        low, high = degrees_bounds(Fraction(a) / b)
    elif 2 * b <= a:
        low, high = degrees_bounds(Fraction(b) / a)
        low, high = 90 - high, 90 - low
    else:                                 # tan(v - 45) = (tan v - 1) / (tan v + 1)
        low, high = degrees_bounds(Fraction(abs(a - b)) / (a + b))
        low, high = (45 + low, 45 + high) if a > b else (45 - high, 45 - low)
    if X >= 0 and Y >= 0:
        return low, high
    if X >= 0:
        return 180 - high, 180 - low
    if Y < 0:
        return 180 + low, 180 + high
    return 360 - high, 360 - low


def direction_of(X, Y):
    """'flat', or (sector, aspect in thousandths of a degree, sure). When the bounds do not give one
    number, `sure` is 0 and the aspect is the number below the half step."""
    if X == 0 and Y == 0:
        note('aspect: flat')
        return FLAT
    low, high = aspect_bounds(X, Y)
    assert 0 <= high - low <= Fraction(1, 10**9)
    first, second = nearest(1000 * low), nearest(1000 * high)
    note('aspect: 360,000 is given as 0', first == 360_000)
    sector = sector_of(X, Y)
    note(f'aspect: {SECTORS[sector]}')
    return sector, first % 360_000, int(first == second)


def downhill(before, own, after, distance):
    """How much the land falls towards `after`, for each length, or missing."""
    if before is not None and after is not None:
        return Fraction(before - after, 2 * distance)
    if after is not None:
        note('aspect: only the neighbour to the east or south')
        return Fraction(own - after, distance)
    if before is not None:
        note('aspect: only the neighbour to the west or north')
        return Fraction(before - own, distance)
    return None


def directions(H, W, heights, east, south):
    """`heights` is a list of rows from the north."""
    refuse_unless(whole(H, 1, 40_000) and whole(W, 1, 40_000), 'Size')
    refuse_unless(len(east) == H and len(south) == H, 'Lists')
    refuse_unless(all(whole(v, 1000, 1_000_000) for v in [*east, *south]), 'Ground')
    refuse_unless(len(heights) == H and all(len(row) == W for row in heights), 'Map')
    refuse_unless(all(v is None or whole(v, -100_000, 1_000_000) for row in heights for v in row), 'Height')

    def at(r, c):
        return heights[r][c] if 0 <= r < H and 0 <= c < W else None
    answer = []
    for r in range(H):
        answer.append([])
        for c in range(W):
            own = at(r, c)
            if own is None:
                note('aspect: own height missing')
                answer[-1].append(None)
                continue
            X = downhill(at(r, c - 1), own, at(r, c + 1), east[r])
            to_south = downhill(at(r - 1, c), own, at(r + 1, c), south[r])
            if X is None or to_south is None:
                note('aspect: no neighbour in the row', X is None)
                note('aspect: no neighbour in the column', to_south is None)
                answer[-1].append(None)
            else:
                answer[-1].append(direction_of(X, -to_south))
    return answer


# ---------------------------------------------------------------- section 3

MOST_VALUE = 10**13
MOST_CODE = 1_000_000


def refuse_large(lists):
    refuse_unless(all(len(pixels) <= 10**9 for pixels in lists), 'Size')


def refuse_pixels(maps):
    """Weight and Value, after Size. `maps` is [(values, weights, largest value), ...]. Each reason is
    looked at for all maps before the next one."""
    refuse_large([values for values, _, _ in maps])
    for values, weights, _ in maps:
        caller_error_unless(len(values) == len(weights), 'not one weight for each value')
    refuse_unless(all(whole(w, 1, 10**12) for _, weights, _ in maps for w in weights), 'Weight')
    refuse_unless(all(v is None or whole(v, -most, most) for values, _, most in maps for v in values), 'Value')


def known_pixels(values, weights, zero):
    """[(value, weight), ...] of the pixels that are not missing."""
    one_of(zero, 'value', 'missing')
    return [(v, w) for v, w in zip(values, weights) if v is not None and not (v == 0 and zero == 'missing')]


def percentile(known, p):
    """In ten-thousandths of the unit."""
    v = sorted(value for value, _ in known)
    if not v:
        return None
    q, r = divmod((len(v) - 1) * p, 100)
    note('percentile: a value itself', r == 0)
    note('percentile: between two values', r != 0)
    return nearest(Fraction(v[q] if r == 0 else v[q] + (v[q + 1] - v[q]) * Fraction(r, 100)) / 100)


def figures(values, weights, zero, percents):
    refuse_pixels([(values, weights, MOST_VALUE)])
    refuse_unless(all(whole(p, 0, 100) for p in percents), 'Percent')
    known = known_pixels(values, weights, zero)
    W, K = sum(weights), sum(w for _, w in known)
    note('figures: no pixel', not values)
    note('figures: pixels, but none known', bool(values) and not known)
    return dict(count=len(known),
                known=nearest(Fraction(10**6 * K, W)) if values else None,
                mean=nearest(Fraction(sum(v * w for v, w in known), 100 * K)) if known else None,
                smallest=min(v for v, _ in known) if known else None,
                percentiles=[percentile(known, p) for p in percents])


def most_frequent(codes, weights, table, zero, listed):
    one_of(listed, 'before', 'after')
    refuse_pixels([(codes, weights, MOST_CODE)])
    known = known_pixels(codes, weights, zero)
    if listed == 'before':
        known = [(code, w) for code, w in known if code in table]
    sums = Counter()
    for code, w in known:
        sums[code] += w
    if not sums:
        note('class: none known')
        return None
    most = max(sums.values())
    winners = [code for code in sums if sums[code] == most]
    note('class: a tie', len(winners) > 1)
    note('class: the winner is not in the table', min(winners) not in table)
    return min(winners) if min(winners) in table else None


# ---------------------------------------------------------------- section 4

TOPSOIL = {1: 'Coarse', 2: 'Medium', 3: 'Fine'}
SUBSOIL = {1: 'Clay (heavy)', 2: 'Silty clay', 3: 'Clay', 4: 'Silty clay loam', 5: 'Clay loam', 6: 'Silt',
           7: 'Silt loam', 8: 'Sandy clay', 9: 'Loam', 10: 'Sandy clay loam', 11: 'Sandy loam',
           12: 'Loamy sand', 13: 'Sand'}
WATER = {1: 150, 2: 125, 3: 100, 4: 75, 5: 50, 6: 15, 7: 0}
DRAINED = ('Excessively drained', 'Somewhat excessively drained', 'Well drained', 'Moderately well drained',
           'Imperfectly drained', 'Poorly drained', 'Very poorly drained')
DRAINAGE = {'from0': dict(zip(range(7), DRAINED)), 'from1': dict(zip(range(1, 8), DRAINED)),
            'turned': dict(zip(range(7, 0, -1), DRAINED))}
SOIL_MEANS = ('topsoil bulk density', 'subsoil bulk density', 'topsoil exchange capacity',
              'subsoil exchange capacity', 'topsoil organic carbon', 'subsoil organic carbon',
              'topsoil pH', 'subsoil pH')
SOIL_CLASSES = ('topsoil texture', 'subsoil texture', 'available water', 'drainage')


def names_given(maps, *names):
    caller_error_unless(sorted(maps) == sorted(names), 'the names of the maps')


def largest_of(name):
    return MOST_CODE if name in SOIL_CLASSES else MOST_VALUE


def soil_class(name, codes, weights, drains, listed):
    """A name, for available water a number in mm per m, or missing."""
    table = {'topsoil texture': TOPSOIL, 'subsoil texture': SUBSOIL, 'available water': WATER,
             'drainage': DRAINAGE[drains]}[name]
    zero = 'value' if name == 'drainage' and drains == 'from0' else 'missing'
    code = most_frequent(codes, weights, table, zero, listed)
    return None if code is None else table[code]


def soil(maps, drains, listed):
    """`maps` gives for each of the twelve names a list of values, or of codes."""
    one_of(drains, *DRAINAGE)
    names_given(maps, *SOIL_MEANS, *SOIL_CLASSES)
    refuse_large(maps.values())
    refuse_pixels([(maps[name], [1] * len(maps[name]), largest_of(name)) for name in SOIL_MEANS + SOIL_CLASSES])
    answer = {name: figures(maps[name], [1] * len(maps[name]), 'missing', [])['mean'] for name in SOIL_MEANS}
    for name in SOIL_CLASSES:
        answer[name] = soil_class(name, maps[name], [1] * len(maps[name]), drains, listed)
    return answer


# ---------------------------------------------------------------- section 5

NUTRIENTS = ('N', 'K', 'P', 'OC', 'OC_OLM')
PERCENTS = [5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95]


def nutrients(maps):
    """`maps` gives for each of the five names a list of values."""
    names_given(maps, *NUTRIENTS)
    refuse_large(maps.values())
    refuse_pixels([(maps[name], [1] * len(maps[name]), MOST_VALUE) for name in NUTRIENTS])
    answer = {}
    for name in NUTRIENTS:
        got = figures(maps[name], [1] * len(maps[name]), 'value', PERCENTS)
        answer[name] = {key: got[key] for key in ('count', 'mean', 'percentiles', 'known')}
    return answer


# ---------------------------------------------------------------- section 6

SITE_MEANS = ('rain', 'temperature', 'aridity', 'evapotranspiration', 'elevation', 'slope')
DISTANCES = ('roads', 'drainage lines', 'settlements')


def direction_of_site(sectors, weights):
    """Each of `sectors` is 0 to 7, 'flat' or missing. The answer is one of these."""
    known = [(sector, w) for sector, w in zip(sectors, weights) if sector is not None]
    if not known:
        note('site: no direction')
        return None
    if all(sector == FLAT for sector, _ in known):
        note('site: all flat')
        return FLAT
    sums = [sum(w for sector, w in known if sector == k) for k in range(8)]
    note('site: a tie of sectors', sums.count(max(sums)) > 1)
    return sums.index(max(sums))


def site(maps, drains):
    """`maps` gives for each property a list of (value, weight)."""
    one_of(drains, *DRAINAGE)
    names_given(maps, *SITE_MEANS, *SOIL_MEANS, *SOIL_CLASSES, 'direction', *DISTANCES)
    refuse_large(maps.values())
    maps = {name: ([v for v, _ in pixels], [w for _, w in pixels]) for name, pixels in maps.items()}
    # 'flat' is no number, so it is taken out before the numbers of the sectors are looked at.
    refuse_pixels([([None if v == FLAT else v for v in values] if name == 'direction' else values, weights,
                    7 if name == 'direction' else largest_of(name)) for name, (values, weights) in maps.items()])
    refuse_unless(all(v in (None, FLAT) or v >= 0 for v in maps['direction'][0]), 'Value')
    answer = {}
    for name in SITE_MEANS + SOIL_MEANS:
        got = figures(*maps[name], 'value' if name in SITE_MEANS else 'missing', [])
        answer[name] = dict(mean=got['mean'], known=got['known'])
    for name in SOIL_CLASSES:
        answer[name] = soil_class(name, *maps[name], drains, 'before')
    answer['direction'] = direction_of_site(*maps['direction'])
    for name in DISTANCES:
        smallest = figures(*maps[name], 'value', [])['smallest']
        answer[name] = None if smallest is None else nearest(Fraction(smallest, 1000))
    return answer


# ---------------------------------------------------------------- section 7

def codes_of_names(table):
    return {str(name): [code] for code, name in table.items()}


LAND = {'Forest': [6], 'Grassland': [12], 'Flooded vegetation': [6], 'Cropland': [5, 8, 9, 10, 11],
        'Shrub and scrub': [12], 'Bare ground': [7], 'Snow and ice': []}
ASPECT = {'North': [0], 'Northeast': [1], 'East': [2], 'Southeast': [3], 'South': [4], 'Southwest': [5],
          'West': [6], 'Northwest': [7]}


def profile(variable, text, drains):
    """[(code, 1 or 0), ...] in growing order of the codes."""
    one_of(drains, *DRAINAGE)
    tables = {'topsoil': codes_of_names(TOPSOIL), 'subsoil': codes_of_names(SUBSOIL), 'water': codes_of_names(WATER),
              'drainage': codes_of_names(DRAINAGE[drains]), 'land': LAND, 'aspect': ASPECT}
    refuse_unless(len(text) <= 10_000, 'Long')
    refuse_unless(variable in tables, 'Variable')
    table = tables[variable]
    pieces = [piece.strip(' ') for piece in text.split(',')]
    names = [piece for piece in pieces if piece]
    note('profile: an empty piece beside a name', bool(names) and len(names) < len(pieces))
    refuse_unless(names, 'Empty')
    for place, name in enumerate(names, 1):
        refuse_unless(name in table, 'Name', place)
    note('profile: a name comes twice', len(set(names)) < len(names))
    meant = {code for name in names for code in table[name]}
    note('profile: only names without a code', not meant)
    return [(code, int(code in meant)) for code in sorted({code for codes in table.values() for code in codes})]
