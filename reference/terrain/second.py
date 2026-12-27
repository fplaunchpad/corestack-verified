"""Second program for land cover on terrain: labels, shares and areas of one watershed from its pixels.

Written from the words of experiments/reuse/terrain_draft.txt. All numbers are integers, or fractions
when Choices(exact=True). Tests import `watershed` for one pixel after another in plain Python,
`tally` for the same from arrays, and `cases` for small random watersheds.

Run it to check itself: second.py [CASES] [SEED]. It needs numpy only for `tally`.
"""
import itertools, math, random, sys
from collections import Counter, namedtuple
from fractions import Fraction

# A pixel: its landform, its class of land in three years in order of time, its ground area in square
# centimetres, and whether it is in the watershed. 1 to 11 is a landform and 1 to 13 a class. Any
# other number is no data.
Pixel = namedtuple('Pixel', 'landform years area inside')

SLOPES, PLAINS, RIDGES, VALLEYS, HILLS = range(5)      # kinds of terrain, in the order of the centres
KIND = {6: SLOPES, 5: PLAINS, 7: RIDGES, 10: RIDGES, 11: RIDGES, 1: VALLEYS, 2: VALLEYS, 4: VALLEYS, 8: HILLS}
GROUPS = [{7}, {10}, {12}, {8}, {9}, {6, 13}, {11}, {1, 2, 3, 4, 5}]      # codes 1 to 8
GROUP = {kind: n for n, kinds in enumerate(GROUPS, 1) for kind in kinds}
OTHER_SIDE, OTHER_TERRAIN, NO_CLASS, NO_LANDFORM, OUTSIDE = 9, 10, 11, 14, 15
CODES = [*range(1, 12), 14, 15]

# Centres in hundredths of a percent, as in the draft. The slopes have barren land, shrub and trees.
TERRAIN = ((3626, 2104, 1216, 1739, 1315), (917, 8430, 352, 217, 83),
           (850, 105, 2376, 3799, 2869), (2230, 5612, 851, 731, 575))
ZONE_8 = {'plains': ((214, 754, 947, 3572, 939, 2153, 411), (69, 1416, 254, 673, 90, 4746, 867),
                     (79, 3987, 244, 758, 44, 2431, 1148)),
          'slopes': ((17, 78, 1824), (0, 0, 5614))}
SIDES = {'plains': (PLAINS, SLOPES), 'slopes': (SLOPES, PLAINS)}
USED = {'plains': (0, 1, 2, 3, 4, 5, 6), 'slopes': (0, 2, 5)}      # which of the seven shares have a centre

_fields = {
    'three': RIDGES,               # kind of landform 3
    'nine': VALLEYS,               # kind of landform 9
    'tie': 'smallest',             # class when no two years agree: 'smallest', 'latest' or 'none'
    'own': False,                  # divide by the side alone, not by plains and slopes together
    'first': True,                 # label of the first of equally near centres, or else of the last
    'limit': 400 * 10 ** 8,        # a label needs more than this many square centimetres
    'plains': (0, 1, 3),           # terrain labels whose plains get a label
    'slopes': (0, 3),              # terrain labels whose slopes get a label
    'terrain': TERRAIN, 'zone': ZONE_8,      # the centres
    'exact': False,                # fractions of the whole, not whole hundredths of a percent rounded down
    'empty': 'count',              # land without a class in any year: 'count' it in the divisor, or 'leave' it out
}
Choices = namedtuple('Choices', _fields, defaults=_fields.values())
DRAFT = Choices()


def kind(landform, ch=DRAFT):
    """Kind of terrain, None without a landform."""
    return {3: ch.three, 9: ch.nine}.get(landform, KIND.get(landform))


def usual(years, ch=DRAFT):
    """The class of the three years, 0 for none."""
    known = [k for k in years if 1 <= k <= 13]
    if not known: return 0
    k, n = Counter(known).most_common(1)[0]
    if n >= 2 or len(known) == 1: return k
    return {'smallest': min(known), 'latest': known[-1], 'none': 0}[ch.tie]


def code(side, inside, landform, years, ch=DRAFT):
    if not inside: return OUTSIDE
    mine, other = SIDES[side]
    k = kind(landform, ch)
    if k is None: return NO_LANDFORM
    if k in (mine, other) and ch.empty == 'leave' and not any(1 <= y <= 13 for y in years):
        return OTHER_TERRAIN      # in no divisor, as land that is neither plains nor slopes
    if k == mine: return GROUP.get(usual(years, ch), NO_CLASS)
    return OTHER_SIDE if k == other else OTHER_TERRAIN


def share(part, whole, ch=DRAFT):
    """In hundredths of a percent."""
    return Fraction(part * 10_000, whole) if ch.exact else part * 10_000 // whole


def distances(shares, centres):
    return [sum((a - b) ** 2 for a, b in zip(shares, c, strict=True)) for c in centres]


def nearest(shares, centres, ch=DRAFT):
    d = distances(shares, centres)
    near = [k for k, x in enumerate(d) if x == min(d)]
    return near[0 if ch.first else -1]


def terrain_of(areas, ch=DRAFT):
    """Label and five shares from the area of each landform, for any kind of pixel."""
    five = [0] * 5
    for landform, area in areas.items():
        if kind(landform, ch) is not None: five[kind(landform, ch)] += area
    whole = sum(five)
    if not whole: return -1, None
    shares = [share(p, whole, ch) for p in five]
    return nearest(shares, ch.terrain, ch), shares


def side_of(side, areas, area, label, ch=DRAFT):
    """Label and seven shares of one side from the area of each code. No label: -1 and no shares."""
    if not (area > ch.limit and label in getattr(ch, side)): return -1, None
    whole = sum(areas[k] for k in (*range(1, 9), NO_CLASS))
    if not ch.own: whole += areas[OTHER_SIDE]
    if not whole: return -1, None
    seven = [share(areas[k], whole, ch) for k in range(1, 8)]
    return nearest([seven[i] for i in USED[side]], ch.zone[side], ch), seven


def answer(landforms, sides, area, ch=DRAFT, terrain=None):
    """`terrain` replaces the label and shares of the terrain, for landforms counted on another raster."""
    label, five = terrain or terrain_of(landforms, ch)
    out = {'area': area, 'terrain': label, 'terrain_shares': five}
    for side in SIDES:
        out[side], out[side + '_shares'] = side_of(side, sides[side], area, label, ch)
        out[side + '_areas'] = {k: sides[side][k] for k in CODES}
    return out


def watershed(pixels, ch=DRAFT):
    """The answer for a list of pixels, one after another."""
    landforms, sides, area = Counter(), {s: Counter() for s in SIDES}, 0
    for p in pixels:
        if p.inside:
            landforms[p.landform] += p.area; area += p.area
        for s in SIDES: sides[s][code(s, p.inside, p.landform, p.years, ch)] += p.area
    return answer(landforms, sides, area, ch)


_tables = {}

def table(side, ch=DRAFT):
    """Code of every pair of a landform 0..11 and three classes 0..13, for pixels inside."""
    key = side, ch.three, ch.nine, ch.tie, ch.empty
    if key not in _tables:
        import numpy as np
        # One row for each kind of terrain, so that a class is chosen once and not for each landform.
        rows = {}
        for l in range(12):
            if kind(l, ch) not in rows:
                rows[kind(l, ch)] = [code(side, True, l, y, ch) for y in itertools.product(range(14), repeat=3)]
        _tables[key] = np.array([rows[kind(l, ch)] for l in range(12)], 'u1')
    return _tables[key]


def tally(landform, years, ground, inside, ch=DRAFT, terrain=None):
    """The answer from arrays: landform and three years by row and column, one area for each row."""
    import numpy as np
    known = lambda a, top: np.where((a >= 1) & (a <= top), a, 0).astype(np.intp)
    form = known(landform, 11); a, b, c = (known(y, 13) for y in years)
    triple = (a * 14 + b) * 14 + c
    ground = [int(g) for g in ground]
    def add(values, size):
        # Counts are exact, so sums of areas are, in Python's integers.
        rows = np.arange(len(ground))[:, None] * size + values
        counts = np.bincount(rows.ravel(), minlength=len(ground) * size).reshape(-1, size)
        return Counter({k: sum(int(n) * g for n, g in zip(counts[:, k], ground)) for k in range(size)})
    forms = add(np.where(inside, form, 12), 13); area = sum(forms[k] for k in range(12)); del forms[12]
    sides = {s: add(np.where(inside, table(s, ch)[form, triple], OUTSIDE), 16) for s in SIDES}
    return answer(forms, sides, area, ch, terrain)


# ---- Small random watersheds ----

def split(total, most=2 * 10 ** 9):
    """`total` as areas of pixels of at most 447 m."""
    return [most] * (total // most) + ([total % most] if total % most else [])


def equal(rng, a, b, tries=4000):
    """Whole shares, at most 10,000 in all, with the same distance to the centres a and b, or None."""
    step = [2 * (x - y) for x, y in zip(a, b)]
    goal = sum(x * x for x in a) - sum(x * x for x in b)
    g = math.gcd(*step)
    if not g or goal % g: return None
    for _ in range(tries):
        t = [rng.randint(0, 40) + (x + y) // 2 for x, y in zip(a, b)]
        i, j = rng.sample(range(len(t)), 2)
        if not step[j]: continue
        rest = goal - sum(s * x for k, (s, x) in enumerate(zip(step, t)) if k not in (i, j))
        for x in range(max(0, t[i] - 400), t[i] + 400):
            if (rest - step[i] * x) % step[j] == 0:
                y = (rest - step[i] * x) // step[j]
                if y >= 0 and sum(t) - t[i] - t[j] + x + y <= 10_000:
                    t[i], t[j] = x, y
                    return t
    return None


def from_shares(rng, ch, side, shares, limit):
    """Pixels with exactly these shares. `side` is 'terrain', 'plains' or 'slopes'."""
    unit = limit // 10_000 + 1; out = []
    forms = {SLOPES: 6, PLAINS: 5, RIDGES: 7, VALLEYS: 2, HILLS: 8}
    def put(landform, kind_, parts):
        out.extend(Pixel(landform, (kind_,) * 3, a, True) for a in split(parts * unit))
    if side == 'terrain':
        for k, n in enumerate(shares): put(forms[k], 10, n)
        # Shares that do not fill the whole cannot come from terrain.
        return out if sum(shares) == 10_000 else None
    seven = [0] * 7
    for i, n in zip(USED[side], shares): seven[i] = n
    if sum(seven) > 10_000: return None
    for i, n in enumerate(seven): put(forms[SIDES[side][0]], rng.choice(sorted(GROUPS[i])), n)
    put(forms[SIDES[side][0]], 1, 10_000 - sum(seven))      # built-up land fills the side
    # Other terrain, so that the terrain label is one with labels for this side.
    for _ in range(40):
        extra = Counter({k: rng.randint(0, 12_000) for k in (RIDGES, VALLEYS, HILLS)})
        extra[SIDES[side][0]] = 10_000
        if terrain_of({forms[k]: n for k, n in extra.items()}, ch)[0] in getattr(ch, side):
            for k in (RIDGES, VALLEYS, HILLS): put(forms[k], 0, extra[k])
            return out
    return None


def case(rng, ch=DRAFT, sort=None):
    """One small watershed: its sort and its pixels. The sorts are in SORTS."""
    sort = sort or rng.choice(SORTS)
    limit = ch.limit
    if sort.startswith('equal'):
        side = sort.split()[1]
        centres = ch.terrain if side == 'terrain' else ch.zone[side]
        pairs = list(itertools.combinations(centres, 2)); rng.shuffle(pairs)
        for a, b in pairs:
            for _ in range(30):
                s = equal(rng, a, b)
                if s is None: break
                if side == 'terrain' and sum(s) != 10_000: continue
                d = distances(s, centres)
                if d.count(min(d)) > 1:
                    pixels = from_shares(rng, ch, side, s, limit)
                    if pixels: return sort, pixels
        return case(rng, ch, 'mixed')
    n = rng.randint(1, 60)      # pixels
    forms = {'no landform': [0, 12, 255], 'no plains': [6, 6, 6, 8, 7, 2, 3, 9], 'no slopes': [5, 5, 5, 7, 4, 3, 9],
             'neither side': [1, 2, 3, 4, 7, 8, 9, 10, 11]}.get(sort) or rng.choices([*range(1, 12), 5, 5, 6, 6, 0, 254], k=5)
    few = rng.sample([0, *range(1, 14), 14, 255], rng.randint(2, 6))
    def years():
        if sort == 'three years differ': return tuple(rng.sample(range(1, 14), 3))
        if sort == 'years without data':
            y = [rng.randint(1, 13) if rng.random() < .5 else rng.choice([0, 255]) for _ in range(3)]; return tuple(y)
        return tuple(rng.choices(few, k=3))
    if sort == 'at the limit' and rng.random() < .8:      # mostly land that has labels
        forms = [5, 5, 5, 5, 6, 6, 7, 2, 0]
    out = []
    while len(out) < n:      # a row: neighbours with one area, 1 cm2 to 447 m squared
        area = rng.choice([rng.randint(1, 2 * 10 ** 9)] * 4 + [rng.randint(1, 5), 2 * 10 ** 9 - rng.randint(0, 5)])
        out += [Pixel(rng.choice(forms), years(), area, rng.random() < .9) for _ in range(rng.randint(1, 8))]
    if sort == 'at the limit':
        # Only the pixels inside count, so the last ones bring the area to the limit or close to it.
        beside = rng.choice([0, 0, 1, -1, rng.randint(-10, 10), rng.randint(-10 ** 9, 10 ** 9)])
        goal, have, kept = max(1, limit + beside), 0, []
        for p in out:
            if p.inside and have + p.area > goal - 1: continue
            kept.append(p); have += p.area * p.inside
        return sort, kept + [Pixel(rng.choice(forms), years(), a, True) for a in split(goal - have)]
    if sort == 'outside': out = [p._replace(inside=False) for p in out]
    return sort, out


def layout(pixels, wide=8):
    """The pixels in rows for `tally`: neighbours with one area share a row. Rows are filled up with
    pixels outside. Returns landform, years, ground, inside, and the pixels that were added."""
    import numpy as np
    rows = []
    for p in pixels:
        if not rows or len(rows[-1]) == wide or rows[-1][0].area != p.area: rows.append([])
        rows[-1].append(p)
    added = [Pixel(5, (8, 8, 8), r[0].area, False) for r in rows for _ in range(wide - len(r))]
    rows = [r + [Pixel(5, (8, 8, 8), r[0].area, False)] * (wide - len(r)) for r in rows]
    of = lambda f: np.array([[f(p) for p in r] for r in rows])
    return of(lambda p: p.landform), [of(lambda p: p.years[y]) for y in range(3)], [r[0].area for r in rows], of(lambda p: p.inside), added


SORTS = ['mixed', 'three years differ', 'years without data', 'no landform', 'no plains', 'no slopes', 'neither side',
         'at the limit', 'outside', 'equal terrain', 'equal plains', 'equal slopes']


def cases(n, seed=1, ch=DRAFT):
    rng = random.Random(seed)
    for i in range(n): yield case(rng, ch, SORTS[i % len(SORTS)])


def examples():
    """Answers worked out by hand from the draft. Returns the number that are wrong."""
    same = lambda k: (k, k, k)
    ha = lambda form, years, n: [Pixel(form, years, 10 ** 8, True)] * n
    no = DRAFT._replace(tie='none'); late = DRAFT._replace(tie='latest'); leave = DRAFT._replace(empty='leave')
    flat = lambda *parts: [p for q in parts for p in q]
    asked = [
        ('landforms 1 to 11', [kind(l) for l in range(1, 12)], [3, 3, 2, 3, 1, 0, 2, 4, 3, 2, 2]),
        ('no landform', [kind(l) for l in (0, 12, 255)], [None] * 3),
        ('classes 0 to 14', [code('plains', True, 5, same(k)) for k in range(15)], [11, 8, 8, 8, 8, 8, 6, 1, 4, 5, 2, 7, 3, 6, 11]),
        ('two of three years', [usual(y) for y in ((9, 8, 9), (9, 9, 8), (8, 9, 9), (0, 9, 8), (0, 0, 9))], [9, 9, 9, 8, 9]),
        ('three classes', [usual((10, 8, 9), c) for c in (DRAFT, late, no)], [8, 9, 0]),
        ('two classes and a gap', [usual((8, 10, 0), c) for c in (DRAFT, late, no)], [8, 10, 0]),
        ('codes beside the side', [code('plains', i, l, same(8)) for i, l in ((True, 6), (True, 7), (True, 0), (False, 5))], [9, 10, 14, 15]),
        ('no class in any year', [code('plains', True, l, same(0), c) for c in (DRAFT, leave) for l in (5, 6, 7)], [11, 9, 10, 10, 10, 10]),
        ('a tie without a class is not land without a class', code('plains', True, 5, (8, 9, 10), leave._replace(tie='none')), 11),
        ('2 of 3 is 66.66%', share(2, 3), 6666),
        ('equally near centres', [nearest([5], ((9,), (4,), (6,)), c) for c in (DRAFT, DRAFT._replace(first=False))], [1, 2]),
        ('400 ha', watershed(ha(5, same(8), 400))['plains'], -1),
        ('401 ha', watershed(ha(5, same(8), 401))['plains'], 0)]
    # 600 ha of plains: 300 of kharif crop, 100 built-up, 200 without a class. 400 ha of slopes: 100 of
    # shrub, 100 of kharif crop and 200 of trees.
    land = flat(ha(5, same(8), 300), ha(5, same(1), 100), ha(5, same(0), 200), ha(6, same(12), 100), ha(6, same(8), 100), ha(6, same(13), 200))
    # Shares of terrain 40% and 60%: nearest to centre 3, broad plains and slopes.
    for name, c, plains, slopes in (('both sides', DRAFT, 3000, (1000, 2000)), ('one side', DRAFT._replace(own=True), 5000, (2500, 5000)),
                                    ('without empty land', leave, 3750, (1250, 2500))):
        w = watershed(land, c)
        asked += [(name, (w['terrain'], w['terrain_shares'], w['plains_shares'], w['slopes_shares']),
                   (3, [4000, 6000, 0, 0, 0], [0, 0, 0, plains, 0, 0, 0], [0, 0, slopes[0], slopes[0], 0, slopes[1], 0]))]
    # Slopes with 37.5% trees: squared distances 372 and 347 to the centres 0 and 1 in points of percent, so
    # label 1. With 20% shrub as well they are 740 and 747, so label 0. Single crop has no centre there.
    asked += [(f'20% {name} on slopes with 37.5% trees', side_of('slopes', Counter({k: 200, 6: 375, 8: 425}), 500 * 10 ** 8, 3)[0], want)
              for name, k, want in (('shrub', 3, 0), ('kharif crop', 4, 1))]
    wrong = [(n, got, want) for n, got, want in asked if got != want]
    for w in wrong: print('  WRONG', *w)
    print(f'{len(asked)} examples worked out by hand, {len(wrong)} wrong')
    return len(wrong)


def main(n=3000, seed=1):
    n, seed = int(n), int(seed)
    seen, labels, bad = Counter(), Counter(), 0
    several = near = 0
    every = [Choices(tie=t, own=o, three=a, nine=b, empty=e) for t in ('smallest', 'latest', 'none') for o in (False, True)
             for e in ('count', 'leave')
             for a, b in ((RIDGES, VALLEYS), (VALLEYS, RIDGES))]
    for i, (sort, pixels) in enumerate(cases(n, seed)):
        turn = i // len(SORTS)
        ch = every[turn // 2 % len(every)] if turn % 2 else DRAFT
        one = watershed(pixels, ch)
        *columns, added = layout(pixels)
        bad += watershed(pixels + added, ch) != tally(*columns, ch)
        several += any(r.sum() > 1 for r in columns[3]); near += abs(one['area'] - ch.limit) <= 10
        for s in SIDES: bad += sum(one[s + '_areas'].values()) != sum(p.area for p in pixels)
        seen[sort] += 1
        for s in ('terrain', *SIDES): labels[s, one[s]] += 1
        if one['terrain_shares']:
            d = distances(one['terrain_shares'], ch.terrain); labels['tie of terrain centres'] += d.count(min(d)) > 1
        for s in SIDES:
            if one[s + '_shares']:
                d = distances([one[s + '_shares'][i] for i in USED[s]], ch.zone[s])
                labels[f'tie of {s} centres'] += d.count(min(d)) > 1
        labels['area is 400 ha'] += one['area'] == ch.limit
    print(f'{sum(seen.values())} watersheds, {bad} faults between the two ways of adding up; {several} have several pixels '
          f'inside in a row, {near} are within 10 cm2 of 400 ha')
    print(dict(seen)); print({str(k): v for k, v in sorted(labels.items(), key=str)})
    return bad + examples()


if __name__ == '__main__': sys.exit(bool(main(*sys.argv[1:])))
