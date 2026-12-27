"""Puts a mistake into a copy of second.py or inputs.py and runs the tests. Each has to be caught.

usage: breaks.py CHECKOUT RASTER_DIR LAYER.json DATA_DIR [WORD]      needs rasterio and geopandas
DATA_DIR is filled by inputs.py. With WORD, only the mistakes that have it in their name. Two run at
once. A mistake in second.py must be caught by cases.py, one in inputs.py by check_inputs.py; the
output says which other tests catch it too, and `stops` where a test ended with a Python error.
"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent
S, I = 'second.py', 'inputs.py'

# file, name, text, wrong text
MISTAKES = [
    (S, 'nothing changed', '', ''), (I, 'nothing changed in the inputs', '', ''),
    (S, 'round down', 'return (2 * a + b) // (2 * b)', 'return a // b'),
    (S, 'a half to the even number', 'return (2 * a + b) // (2 * b)', 'return round(__import__("fractions").Fraction(a, b))'),
    (S, 'round in floating point', 'return (2 * a + b) // (2 * b)', 'return int(a / b + .5)'),
    (S, 'round only the mean', 'mean([nearest(WHOLE * a, whole) for', 'mean([__import__("fractions").Fraction(WHOLE * a, whole) for'),
    (S, 'a missing part counts as 0', 'return MISSING if MISSING in parts else sum(parts)', 'return sum(p for p in parts if p != MISSING)'),
    (S, 'class 2 is water in rabi', 'SEASONS = ({2, 3, 4}, {3, 4}, {4})', 'SEASONS = ({2, 3, 4}, {2, 3, 4}, {4})'),
    (S, 'one season for each class', 'SEASONS = ({2, 3, 4}, {3, 4}, {4})', 'SEASONS = ({2, 3, 4}, {3}, {4})'),
    (S, 'class 13 has no data', 'return 1 <= c <= 13', 'return 1 <= c <= 12'),
    (S, 'class 0 has data', 'return 1 <= c <= 13', 'return 0 <= c <= 13'),
    (S, 'gaps the other way', 'enough = all if gaps else any', 'enough = any if gaps else all'),
    (S, 'the extent leaves out the last year', 'any(c in SEASONS[0] for c in p[3]))', 'any(c in SEASONS[0] for c in p[3][:-1]))'),
    (S, 'the extent leaves out missing years', 'else extent_area(own))', 'else extent_area([(*p[:3], [c for c, g in zip(p[3], gone) if not g]) for p in own]))'),
    (S, 'a body without data has an extent of 0', 'extent.append(MISSING if blind else', 'extent.append(0 if blind else'),
    (S, 'the extent is missing with one year', 'blind = all(', 'blind = any('),
    (S, 'the limit belongs to the smaller class', 'sum(extent >= least for', 'sum(extent > least for'),
    (S, 'size classes with 499 m2', '(5_000_000, 10_000_000, 50_000_000)    #', '(4_990_001, 9_990_001, 49_990_001)    #'),
    (S, 'the parts are rounded down', '(amount + m - 1 - i) // m', 'amount // m'),
    (S, 'the rest goes to the last', '(amount + m - 1 - i) // m', '(amount + i) // m'),
    (S, 'watershed 0 is not counted', 'm = len(touched)\n', 'm = len([w for w in touched if w]) or 1\n'),
    (S, 'split 1 divides equally', 'held if split else divided', 'divided(areas, extent, lists) if split else divided'),
    (S, 'missing is decided for each watershed', 'seasons_apart(without(season_areas(n, some), gone))', 'seasons_apart(without(season_areas(n, some), missing_years(n, some, gaps)))'),
    (S, 'a watershed without pixels has no part', 'by_holder = {w: [] for w in touched}', 'by_holder = {}'),
    (S, 'bare the other way', '0 if bare else MISSING', 'MISSING if bare else 0'),
    (S, 'the left-over is missing without parts', 'added(0, 0)', 'added(0, 0 if bare else MISSING)'),
    (S, 'base the other way', 'extent if base else year[0]', 'year[0] if base else extent'),
    (S, 'dry years count in 8a', 'mean([nearest(WHOLE * a, whole) for a, whole in rows if a != MISSING and whole > 0])', 'mean([nearest(WHOLE * a, whole or 1) for a, whole in rows if a != MISSING and whole >= 0])'),
    (S, 'rabi against the crops of kharif', '((0, 2, 3), (1, 2, 3), (3,))', '((0, 2, 3), (0, 2, 3), (3,))'),
    (S, 'zaid with two crops', '(1, 2, 3), (3,))', '(1, 2, 3), (2, 3))'),
    (S, 'crops that are missing count as 0', 'land = [total([four[i] for i in parts]) for', 'land = [sum(max(0, four[i]) for i in parts) for'),
    (S, 'dry years do not count in 8c', 'if year[0] != MISSING]\n', 'if year[0] > 0]\n'),
    (S, 'the ratio of two rounded means', 'nearest(10_000 * sum(rabi), sum(kharif)) if sum(kharif)', 'nearest(10_000 * mean(rabi), mean(kharif)) if mean(kharif) > 0'),
    (S, 'the ratio upside down', 'nearest(10_000 * sum(rabi), sum(kharif)) if sum(kharif)', 'nearest(10_000 * sum(kharif), sum(rabi)) if sum(rabi)'),
    (S, 'the oldest year gives the extent', 'in reversed(years):', 'in years:'),
    (S, 'the total area before the years', 'if extent > 0: return extent\n', 'if extent > 0: return extent\n    if all_area > 0: return all_area\n'),
    (S, 'an extent of 0 is kept', 'if extent > 0: return extent\n', 'if extent >= 0: return extent\n'),
    (S, 'a missing share is 0', 'if e == MISSING or MISSING in year[1:] else tuple(nearest(e * k, WHOLE)', 'if e == MISSING else tuple(nearest(e * max(k, 0), WHOLE)'),
    (S, 'the area of the year is used', 'else tuple(nearest(e * k, WHOLE) for k in year[1:])', 'else (max(year[0], 0), *(nearest(e * k, WHOLE) for k in year[2:]))'),
    (S, 'no check of the order', 'if rabi > kharif or zaid > rabi:', 'if rabi > kharif:'),
    (S, 'a wider tolerance', '> WHOLE + extent:', '> 2 * WHOLE + extent:'),
    (S, 'the tolerance is refused', '> WHOLE + extent:', '>= WHOLE + extent:'),
    (S, 'a watershed twice is accepted', "if len(set(inside)) < len(inside): raise", "if False: raise"),
    (S, '0 twice is refused', 'inside = [w for w in touched if w]', 'inside = touched'),
    (S, 'a pixel elsewhere is accepted', 'if holder and holder not in', 'if False and holder not in'),
    (S, 'small cropped land is accepted', 'if 0 < a < 10_000:', 'if 0 < a < 1_000:'),
    (S, 'any sum of extents', 'if e != MISSING) > MOST:', 'if e != MISSING) > 10 ** 30:'),
    (S, 'any sum of pixels', 'if whole > MOST:', 'if whole > 10 ** 30:'),
    (I, 'areas on a sphere', 'b, e = 6356752.314245179, 0.0818191908426215', 'b, e = 6378137.0, 1e-4'),
    (I, 'areas one row south', 'top - step * np.arange(rows + 1)', 'top - step * np.arange(1, rows + 2)'),
    (I, 'pixels that touch the edge', "last = rasterize(shapes[::-1], grid[1], transform=at, dtype='int32')\n", "last = rasterize(shapes[::-1], grid[1], transform=at, dtype='int32')\n        if len(shapes) == 114: first = last = rasterize(shapes, grid[1], transform=at, dtype='int32', all_touched=True)\n"),
    (I, 'one map used twice', 'maps.append(r.read(1)); at', 'maps.append(maps[-1] if y == 2023 else r.read(1)); at'),
    (I, 'years from the newest', 'tuple(int(m[i, j]) for m in maps)', 'tuple(int(m[i, j]) for m in maps[::-1])'),
    (I, 'crop classes in another order', 'CROPS = (8, 9, 10, 11)', 'CROPS = (9, 8, 10, 11)'),
    (I, 'overlaps count once', '(shed == w) | (shed_too == w)', '(shed == w)'),
    (I, 'a watershed outside is left out of the list', '[[number.get(u, 0) for u in l] for l in lists]', '[[number[u] for u in l if u in number] for l in lists]'),
    (I, 'published numbers rounded down', 'ROUND_HALF_UP))', '"ROUND_DOWN"))'),
    (I, 'rabi and zaid of the layer swapped', "('k', 'kr', 'krz')", "('k', 'krz', 'kr')"),
    (I, 'watersheds from the rounded shapes', "gpd.read_file(f'zip://{tifs / \"layer.zip\"}')", "gpd.read_file(tifs / 'watersheds.json')"),
]


def run(case):
    file, name, text, wrong = case
    with tempfile.TemporaryDirectory(dir=data) as t:
        t = pathlib.Path(t); code = t / 'code'; code.mkdir()
        for f in here.glob('*.py'): shutil.copy(f, code)
        source = (code / file).read_text()
        if text:
            if source.count(text) != 1: return name, f'the text is {source.count(text)} times in {file}', False
            (code / file).write_text(source.replace(text, wrong))
        def fails(script, *a):
            r = subprocess.run([sys.executable, '-B', str(code / script), *map(str, a)], capture_output=True, text=True)
            return r.returncode and (' (stops)' if 'Traceback' in r.stderr else ' ')
        given = data
        if file == I:
            given = t / 'data'
            if fails(I, tifs, layer, given): return name, 'inputs.py stops', False
            tests = {'check_inputs': (tifs, layer, given)}
        else: tests = {'cases': (1500, 3), 'examples': ()}
        tests['published'] = (checkout, layer, given, 150); must = next(iter(tests))
        caught = {n: how for n, a in tests.items() if (how := fails(f'{n}.py', *a))}
    return name, ', '.join((n + how).strip() for n, how in caught.items()) or 'nothing', (must in caught) if text else not caught


if __name__ == '__main__':
    checkout, tifs, layer, data = (pathlib.Path(p).resolve() for p in sys.argv[1:5]); word = sys.argv[5] if len(sys.argv) > 5 else ''
    chosen = [m for m in MISTAKES if word in m[1]]; bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, caught, good in pool.map(run, chosen):
            bad += not good; print(f'{name:46}{caught}{"" if good else "   NOT AS IT SHOULD BE"}', flush=True)
    print(f'{sum(bool(m[2]) for m in chosen)} mistakes, ' + ('each caught' if not bad else f'{bad} not as they should be')); sys.exit(bool(bad))
