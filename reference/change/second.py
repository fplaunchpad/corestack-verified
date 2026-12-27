"""Second program for the change of land cover: areas by watershed, theme and code.

usage: second.py RASTER_DIR LAYER_ZIP OUT.csv [FIRST LAST]
Compares years FIRST..FIRST+2 with LAST-2..LAST (2017 and 2025). Needs rasterio and geopandas.
Written from the comments of native/change/change_spec.ml. The rule is worked out once for each
possible input and kept in tables, so no pixel goes through a chain of conditions.
Codes: 1 to 9 of the theme, 10 a pair that the theme does not count, 14 no data.
Areas are whole square centimetres; each row of pixels has one rounded area.
"""
import itertools, pathlib, sys
from collections import Counter
import geopandas as gpd, numpy as np, rasterio
from rasterio.features import rasterize
from rasterio.transform import Affine

BUILT, WATER, TREES, BARE, SHRUB = {1}, {2, 3, 4}, {6, 13}, {7}, {12}
ONCE, TWICE, THRICE = {8, 9}, {10}, {11}
CROPS = ONCE | TWICE | THRICE

# For each theme: the groups in their order, from number 1, and the pairs (before, after) by code.
FOREST = [BUILT, WATER, TREES, CROPS, BARE, SHRUB]
THEMES = {
    'Urbanization': ([BUILT, WATER, TREES | CROPS, BARE | SHRUB],
                     [(BUILT, BUILT), (WATER, BUILT), (TREES | CROPS, BUILT), (BARE | SHRUB, BUILT)]),
    'Degradation': ([BUILT, WATER, CROPS, TREES, BARE, SHRUB],
                    [(CROPS, CROPS), (CROPS, BUILT), (CROPS, BARE), (CROPS, SHRUB)]),
    'Deforestation': (FOREST, [(TREES, x) for x in (TREES, BUILT, CROPS, BARE, SHRUB)]),
    'Afforestation': (FOREST, [(x, TREES) for x in (TREES, BUILT, CROPS, BARE, SHRUB)]),
    'CropIntensity': ([BUILT, WATER, TREES, BARE, ONCE, TWICE, THRICE, SHRUB],
                      [(TWICE, ONCE), (THRICE, ONCE), (THRICE, TWICE), (ONCE, TWICE), (ONCE, THRICE),
                       (TWICE, THRICE), (ONCE, ONCE), (TWICE, TWICE), (THRICE, THRICE)]),
    'ShrubChange': ([BUILT, WATER, TREES, BARE, CROPS, SHRUB],
                    [(SHRUB, x) for x in (SHRUB, CROPS, TREES, BUILT, WATER, BARE)]),
}
# Codes that the published total of a theme adds up: those where the land changed.
TOTAL = {'Urbanization': [2, 3, 4], 'Degradation': [2, 3, 4], 'Deforestation': [2, 3, 4, 5],
         'Afforestation': [2, 3, 4, 5], 'CropIntensity': [1, 2, 3, 4, 5, 6], 'ShrubChange': [2, 3, 4, 5, 6]}


def groups(theme):
    """Group number of each class 0..13; 0 for no data."""
    number = [0] * 14
    for g, kinds in enumerate(THEMES[theme][0], 1):
        for k in kinds: number[k] = g
    return number


def choose(three, tie='smallest'):
    """One group for groups of three years in order of time. Returns it and whether there was a tie."""
    seen = [g for g in three if g]
    if not seen: return 0, False
    votes = Counter(seen)
    best = [g for g in votes if votes[g] == max(votes.values())]
    if len(best) == 1: return best[0], False
    return {'smallest': min(best), 'largest': max(best), 'latest': seen[-1], 'unknown': 0}[tie], True


def triples(stack):
    """One number for the classes of three years; a class that is not 1..13 counts as 0."""
    a, b, c = (np.where(x <= 13, x, 0).astype(np.uint16) for x in stack)
    return (a * 14 + b) * 14 + c


def vote_table(theme, tie='smallest'):
    n = groups(theme)
    rows = [choose((n[a], n[b], n[c]), tie) for a, b, c in itertools.product(range(14), repeat=3)]
    return np.array([r[0] for r in rows], np.uint8), np.array([r[1] for r in rows])


def code_table(theme):
    order, pairs = THEMES[theme]
    table = np.full((9, 9), 10, np.uint8)
    table[0, :] = table[:, 0] = 14
    for code, (before, after) in enumerate(pairs, 1):
        table[order.index(before) + 1, order.index(after) + 1] = code
    return table


def codes(theme, before, after, tie='smallest'):
    """Code of each pixel, given the triples of the two periods."""
    vote = vote_table(theme, tie)[0]
    return code_table(theme)[vote[before], vote[after]]


def row_areas(top, step, width, rows):
    """Ground area of a pixel of each row in square centimetres: sphere and ellipsoid."""
    lat = np.radians(top - step * np.arange(rows)); below = np.radians(top - step * np.arange(rows) - step)
    sphere = 6378137.0 ** 2 * np.radians(width) * np.abs(np.sin(lat) - np.sin(below))
    b, e = 6356752.314245179, 0.0818191908426215
    def q(x):
        s = np.sin(x)
        return b * b / 2 * (s / (1 - (e * s) ** 2) + np.arctanh(e * s) / e)
    ellipsoid = np.radians(width) * np.abs(q(lat) - q(below))
    return [np.rint(x * 1e4).astype(np.int64) for x in (sphere, ellipsoid)]


def load(folder, years):
    """The maps, on one grid that has to be the same for all."""
    maps, grid = {}, None
    for y in years:
        with rasterio.open(pathlib.Path(folder) / f'{y}.tif') as r:
            here = (r.transform, r.shape, r.crs)
            if grid not in (None, here): raise SystemExit(f'the grid of {y} differs')
            grid, maps[y] = here, r.read(1)
    return maps, grid[0]


def zones(layer, at, shape):
    """For each watershed: name, slices of the grid, and which pixels have their centre inside."""
    table = gpd.read_file(f'zip://{layer}')[['uid', 'geometry']].to_crs(4326)
    for uid, shape_ in zip(table.uid, table.geometry):
        w, s, e, n = shape_.bounds
        c0, r0 = (int(np.floor(v)) for v in ~at * (w, n)); c1, r1 = (int(np.ceil(v)) for v in ~at * (e, s))
        if min(c0, r0) < 0 or r1 > shape[0] or c1 > shape[1]: raise SystemExit(f'{uid} is not within the maps')
        inside = rasterize([shape_], (r1 - r0, c1 - c0), transform=at * Affine.translation(c0, r0))
        yield uid, (slice(r0, r1), slice(c0, c1)), inside.astype(bool)


def main(folder, layer, out, first=2017, last=2025):
    first, last = int(first), int(last)
    if last < first + 5: raise SystemExit('six years are needed')
    maps, at = load(folder, [first, first + 1, first + 2, last - 2, last - 1, last])
    stack = list(maps.values()); before, after = triples(stack[:3]), triples(stack[3:])
    earth = row_areas(at.f, -at.e, at.a, before.shape[0])
    places = list(zones(layer, at, before.shape))
    with open(out, 'w') as f:
        f.write('uid,theme,code,pixels,sphere_cm2,ellipsoid_cm2\n')
        for theme in THEMES:
            code = codes(theme, before, after)
            for uid, where, inside in places:
                here = np.where(inside, code[where], 15)
                rows = np.stack([(here == k).sum(1) for k in range(15)])      # pixels by code and row
                for k in [*range(1, 11), 14]:
                    areas = [int(rows[k] @ a[where[0]]) for a in earth]
                    f.write(f'{uid},{theme},{k},{rows[k].sum()},{areas[0]},{areas[1]}\n')


if __name__ == '__main__': main(*sys.argv[1:])
