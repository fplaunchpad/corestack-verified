"""Water areas by season and their report figures: a second program for the rule of
experiments/pipelines/A/rule.md, written from its words. Whole numbers only.

usage: second.py [FILE]     without a file: the 15 worked examples of the rule
                            with a file: the results for an input, one item a line

  pixels(n, W, lists, pixels, crops, gaps, split, base, bare)          sections 2 and 3
  layer(n, W, lists, extents, totals, values, crops, gaps, split, base, bare)    section 4

  lists    for each body the numbers of the watersheds it touches
  pixels   (area, body, watershed, classes), with bodies from 1
  extents, totals   one for each body, in cm2
  values   for each body and year (A, K kharif, K rabi, K zaid), in cm2 and ten-thousandths of a percent
  crops    for each watershed and year (one crop in kharif, one crop outside it, two crops, three crops)

Both return a Result, or raise Refused, whose `why` is one of the words in REASONS.

A file is text, one line for an item, all numbers whole and in base ten:

  water pixels 1                     or: water layer 1
  gaps split base bare
  n W B P                            P is the number of pixels, 0 for a layer
  for each body, 1 to B:             m, then the m numbers of its list; for a layer then extent and
                                     total, and four numbers for each year
  for each pixel:                    area body watershed class_1 ... class_n
  for each watershed and year:       the four areas of cropped land
"""
import sys
from typing import NamedTuple

MISSING = -1
WHOLE = 1_000_000           # 100% in ten-thousandths of a percent
MOST = 10 ** 14
SEASONS = ({2, 3, 4}, {3, 4}, {4})      # the classes that are water in kharif, rabi, zaid
LEAST_OF_CLASS = (5_000_000, 10_000_000, 50_000_000)    # cm2, for size classes 1, 2, 3
NO_WATER = (MISSING,) * 3
REASONS = {
    'number': 'a number is outside its range',
    'argument': 'gaps, split, base or bare is not 0 or 1',
    'shape': 'a table does not have one entry for each item',
    'no pixel': 'a body has no pixel',
    'list': 'the list of a body is empty, or has a watershed twice',
    'elsewhere': 'a pixel lies in a watershed that is not in the list of its body',
    'sum': 'the areas of all pixels, or all extents, are more than 10^14 cm2',
    'order': 'rabi is above kharif, or zaid above rabi',
    'disagree': 'the area of a year is not its share of the extent',
    'split': 'split is 1, and a layer does not say which watershed holds what',
}


class Refused(ValueError):
    def __init__(self, why, where=''):
        super().__init__(f'{REASONS[why]}{": " if where else ""}{where}'); self.why = why


class Result(NamedTuple):
    areas: list         # body, year: three areas
    extent: list        # body
    shares: list        # body, year: three shares of the extent
    size: list          # body: -1 to 3
    ws_areas: list      # watershed, year: three areas
    ws_extent: list     # watershed
    of_water: list      # watershed: 8a, three seasons
    of_crops: list      # watershed: 8b, three seasons
    mean_area: list     # watershed: 8c, kharif and rabi
    ratio: list         # watershed: 8d
    left_areas: list    # year: three areas
    left_extent: int


def nearest(a, b):
    """a / b to the nearest whole number, a half up."""
    return (2 * a + b) // (2 * b)


def mean(values):
    return nearest(sum(values), len(values)) if values else MISSING


def total(parts):
    """The sum, or -1 if a part is missing. 0 without parts."""
    return MISSING if MISSING in parts else sum(parts)


def size_class(extent):
    return MISSING if extent == MISSING else sum(extent >= least for least in LEAST_OF_CLASS)


# What is refused

def number(x, low, high, where):
    if type(x) is not int or not (low is None or low <= x) or not (high is None or x <= high):
        raise Refused('number', f'{where} is {x!r}')


def length(table, wanted, where):
    if len(table) != wanted: raise Refused('shape', f'{where} has {len(table)} entries, not {wanted}')


def check_common(n, W, lists, crops, arguments):
    for name, value in arguments.items():
        if type(value) is not int or value not in (0, 1): raise Refused('argument', f'{name} is {value!r}')
    number(n, 1, 100, 'the number of years'); number(W, 1, None, 'the number of watersheds')
    for b, touched in enumerate(lists, 1):
        if not touched: raise Refused('list', f'body {b} has none')
        if len(touched) > 100: raise Refused('number', f'body {b} has a list of {len(touched)}')
        for w in touched: number(w, 0, W, f'a watershed of body {b}')
        inside = [w for w in touched if w]
        if len(set(inside)) < len(inside): raise Refused('list', f'body {b} has {touched}')
    length(crops, W, 'the cropped land')
    for w, years in enumerate(crops, 1):
        length(years, n, f'the cropped land of watershed {w}')
        for four in years:
            length(four, 4, f'a year of cropped land of watershed {w}')
            for a in four:
                number(a, MISSING, MOST, f'cropped land of watershed {w}')
                if 0 < a < 10_000: raise Refused('number', f'cropped land of watershed {w} is {a}')


def check_pixels(n, W, lists, pixels):
    whole, seen = 0, set()
    for i, p in enumerate(pixels, 1):
        length(p, 4, f'pixel {i}'); area, body, holder, classes = p
        number(area, 10_000, 2_000_000_000, f'the area of pixel {i}')
        number(body, 1, len(lists), f'the body of pixel {i}')
        number(holder, 0, W, f'the watershed of pixel {i}')
        length(classes, n, f'the classes of pixel {i}')
        for c in classes: number(c, None, None, f'a class of pixel {i}')
        if holder and holder not in lists[body - 1]: raise Refused('elsewhere', f'pixel {i}, watershed {holder}, body {body}')
        whole += area; seen.add(body)
    if len(seen) < len(lists): raise Refused('no pixel', f'{len(lists) - len(seen)} bodies')
    if whole > MOST: raise Refused('sum', whole)


def check_layer(n, lists, extents, totals, values, split):
    if split: raise Refused('split')
    for table, name in ((extents, 'extents'), (totals, 'total areas'), (values, 'values')): length(table, len(lists), f'the table of {name}')
    for b, (extent, all_area, years) in enumerate(zip(extents, totals, values), 1):
        number(extent, MISSING, MOST, f'the extent of body {b}'); number(all_area, MISSING, MOST, f'the total area of body {b}')
        length(years, n, f'the values of body {b}')
        for year in years:
            length(year, 4, f'a year of body {b}'); number(year[0], MISSING, MOST, f'an area of body {b}')
            for k in year[1:]: number(k, MISSING, WHOLE, f'a share of body {b}')
            area, kharif, rabi, zaid = year
            if MISSING in (kharif, rabi, zaid): continue
            if rabi > kharif or zaid > rabi: raise Refused('order', f'body {b}')
            if extent > 0 and area != MISSING and WHOLE * abs(nearest(extent * kharif, WHOLE) - area) > WHOLE + extent:
                raise Refused('disagree', f'body {b}')


# Steps 1 to 3: the bodies, from pixels

def season_areas(n, pixels):
    """Three areas for each year: the pixels that are wet, whatever is missing."""
    return [tuple(sum(p[0] for p in pixels if p[3][y] in wet) for wet in SEASONS) for y in range(n)]


def extent_area(pixels):
    return sum(p[0] for p in pixels if any(c in SEASONS[0] for c in p[3]))


def known(c):
    return 1 <= c <= 13


def missing_years(n, pixels, gaps):
    enough = all if gaps else any
    return [not enough(known(p[3][y]) for p in pixels) for y in range(n)]


def without(years, gone):
    return [NO_WATER if g else y for y, g in zip(years, gone)]


# Step 6: the parts of a body, as pairs of a watershed and an amount

def equal_parts(amount, touched):
    m = len(touched)
    return [(w, MISSING if amount == MISSING else (amount + m - 1 - i) // m) for i, w in enumerate(touched)]


# Steps 6 to 8, for both entries

def seasons_apart(body_areas):
    """The (year, season) amounts of a body as one flat list."""
    return [a for year in body_areas for a in year]


def figures(n, areas, extent, crops, base):
    """8a to 8d of one watershed."""
    of_water, of_crops = [], []
    for s in range(3):
        rows = [(year[s], extent if base else year[0]) for year in areas]
        of_water.append(mean([nearest(WHOLE * a, whole) for a, whole in rows if a != MISSING and whole > 0]))
        parts = ((0, 2, 3), (1, 2, 3), (3,))[s]
        land = [total([four[i] for i in parts]) for four in crops]
        of_crops.append(mean([nearest(WHOLE * year[s], l) for year, l in zip(areas, land) if year[s] != MISSING and l > 0]))
    present = [year for year in areas if year[0] != MISSING]
    kharif, rabi = ([year[s] for year in present] for s in (0, 1))
    return (tuple(of_water), tuple(of_crops), (mean(kharif), mean(rabi)),
            nearest(10_000 * sum(rabi), sum(kharif)) if sum(kharif) else MISSING)


def finish(n, W, areas, extent, parts, crops, base, bare):
    """`parts` gives for each body a list of (watershed, amounts): season by season for each year, then the extent."""
    shares = [[NO_WATER if year == NO_WATER or e <= 0 else tuple(nearest(WHOLE * a, e) for a in year) for year in years]
              for years, e in zip(areas, extent)]
    got = {}
    for body in parts:
        for w, amounts in body: got.setdefault(w, []).append(amounts)

    def added(w, empty):
        columns = [total(c) for c in zip(*got[w])] if w in got else [empty] * (3 * n + 1)
        return [tuple(columns[3 * y:3 * y + 3]) for y in range(n)], columns[-1]
    sheds = [added(w, 0 if bare else MISSING) for w in range(1, W + 1)]
    left_areas, left_extent = added(0, 0)
    report = [figures(n, a, e, c, base) for (a, e), c in zip(sheds, crops)]
    return Result(areas, extent, shares, [size_class(e) for e in extent],
                  [a for a, _ in sheds], [e for _, e in sheds],
                  [r[0] for r in report], [r[1] for r in report], [r[2] for r in report], [r[3] for r in report],
                  left_areas, left_extent)


def divided(areas, extent, lists):
    """`parts` for split = 0."""
    out = []
    for years, e, touched in zip(areas, extent, lists):
        columns = [equal_parts(t, touched) for t in (*seasons_apart(years), e)]
        out.append([(w, [c[i][1] for c in columns]) for i, w in enumerate(touched)])
    return out


def pixels(n, W, lists, pixels, crops, gaps=0, split=0, base=0, bare=0):
    check_common(n, W, lists, crops, dict(gaps=gaps, split=split, base=base, bare=bare))
    check_pixels(n, W, lists, pixels)
    of_body = [[] for _ in lists]
    for p in pixels: of_body[p[1] - 1].append(p)
    areas, extent, held = [], [], []
    for own, touched in zip(of_body, lists):
        gone = missing_years(n, own, gaps)
        blind = all(missing_years(n, own, 0))
        areas.append(without(season_areas(n, own), gone))
        extent.append(MISSING if blind else extent_area(own))
        if split:
            by_holder = {w: [] for w in touched}
            for p in own: by_holder.setdefault(p[2], []).append(p)
            held.append([(w, seasons_apart(without(season_areas(n, some), gone)) + [MISSING if blind else extent_area(some)])
                         for w, some in by_holder.items()])
    return finish(n, W, areas, extent, held if split else divided(areas, extent, lists), crops, base, bare)


# Section 4: the bodies, from a layer

def find_extent(extent, all_area, years):
    if extent > 0: return extent
    for area, kharif, _, _ in reversed(years):
        if area > 0 and kharif > 0: return nearest(WHOLE * area, kharif)
    return all_area if all_area > 0 else MISSING


def layer(n, W, lists, extents, totals, values, crops, gaps=0, split=0, base=0, bare=0):
    check_common(n, W, lists, crops, dict(gaps=gaps, split=split, base=base, bare=bare))
    check_layer(n, lists, extents, totals, values, split)
    extent = [find_extent(*body) for body in zip(extents, totals, values)]
    if sum(e for e in extent if e != MISSING) > MOST: raise Refused('sum', 'extents')
    areas = [[NO_WATER if e == MISSING or MISSING in year[1:] else tuple(nearest(e * k, WHOLE) for k in year[1:]) for year in years]
             for e, years in zip(extent, values)]
    return finish(n, W, areas, extent, divided(areas, extent, lists), crops, base, bare)


# Files

def write(path, kind, n, W, lists, body_rows, pixel_rows, crops, gaps=0, split=0, base=0, bare=0):
    """`body_rows`: for a layer (extent, total, years) for each body, else None."""
    with open(path, 'w') as f:
        line = lambda *v: f.write(' '.join(map(str, v)) + '\n')
        line('water', kind, 1); line(gaps, split, base, bare); line(n, W, len(lists), len(pixel_rows))
        for i, touched in enumerate(lists):
            e, t, years = body_rows[i] if kind == 'layer' else (None, None, ())
            line(len(touched), *touched, *((e, t) if kind == 'layer' else ()), *(v for y in years for v in y))
        for area, body, w, classes in pixel_rows: line(area, body, w, *classes)
        for years in crops:
            for four in years: line(*four)


def read(path):
    """The kind, and the arguments of `pixels` or `layer` by name."""
    with open(path) as f:
        head = f.readline().split()
        if head not in (['water', 'pixels', '1'], ['water', 'layer', '1']): raise SystemExit(f'{path}: not a file of this format')
        row = lambda: [int(v) for v in f.readline().split()]
        gaps, split, base, bare = row(); n, W, B, P = row()
        bodies = [row() for _ in range(B)]
        given = dict(n=n, W=W, lists=[b[1:1 + b[0]] for b in bodies], gaps=gaps, split=split, base=base, bare=bare)
        if head[1] == 'pixels': given['pixels'] = [(p[0], p[1], p[2], tuple(p[3:])) for p in (row() for _ in range(P))]
        else:
            rest = [b[1 + b[0]:] for b in bodies]
            given.update(extents=[r[0] for r in rest], totals=[r[1] for r in rest],
                         values=[[tuple(r[i:i + 4]) for i in range(2, len(r), 4)] for r in rest])
        given['crops'] = [[tuple(row()) for _ in range(n)] for _ in range(W)]
        if f.read().strip(): raise SystemExit(f'{path}: there is more than the first lines say')
    return head[1], given


def run(path):
    kind, given = read(path); return (pixels if kind == 'pixels' else layer)(**given)


def show(r):
    """The results, one item a line: its name, its number, its values. Years follow one another."""
    flat = lambda years: ' '.join(str(v) for y in years for v in y)
    for b in range(len(r.extent)):
        print('body', b + 1, flat(r.areas[b]), r.extent[b], flat(r.shares[b]), r.size[b])
    for w in range(len(r.ws_extent)):
        print('watershed', w + 1, flat(r.ws_areas[w]), r.ws_extent[w], *r.of_water[w], *r.of_crops[w], *r.mean_area[w], r.ratio[w])
    print('left', flat(r.left_areas), r.left_extent)


if __name__ == '__main__':
    if len(sys.argv) > 1:
        try: show(run(sys.argv[1]))
        except Refused as e: print('refused', e.why); print(e, file=sys.stderr); sys.exit(2)
    else:
        import examples
        examples.main()
