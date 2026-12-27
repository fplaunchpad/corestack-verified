"""Puts a mistake into a copy of inputs.py or second.py and runs the tests. Each mistake has to be caught.

usage: breaks.py CHECKOUT RASTER_DIR LAYER_ZIP PIXELS.json WORK_DIR PUBLISHED [WORD]
WORK_DIR is the folder that inputs.py fills. With WORD, only the mistakes that have it in their name.
Two run at once. `must` are the tests that have to catch a mistake; any other may.
"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent
checkout, tifs, layer, index, work, published = (str(pathlib.Path(p).resolve()) for p in sys.argv[1:7])
word = sys.argv[7] if len(sys.argv) > 7 else ''
I, S = 'inputs.py', 'second.py'
CHECK, SELF, PUB, PROJ = 'check_inputs', 'second', 'published', 'project'

# name, file, text, wrong text, the tests that must catch it
MISTAKES = [
    ('none', I, '', '', []),
    ('10 m pixels one 30 m column east', I, 'r = np.floor(x).astype(int), np.floor(y)', 'r = np.floor(x).astype(int) + 1, np.floor(y)', [CHECK, PUB, PROJ]),
    ('10 m pixels one 10 m row south', I, "(v['row'] + np.arange(h) + .5)", "(v['row'] + np.arange(h) + 1.5)", [CHECK, PUB, PROJ]),
    ('10 m pixels at their corner', I, "(v['col'] + np.arange(w) + .5)", "(v['col'] + np.arange(w))", [CHECK, PUB, PROJ]),
    ('30 m pixels that touch the edge', I, 'transform=at * Affine.translation(c0, r0))', 'transform=at * Affine.translation(c0, r0), all_touched=True)', [CHECK, PUB, PROJ]),
    ('30 m areas of other latitudes', I, 'ellipsoid(at.f, -at.e, at.a, range(r0, r1))', 'ellipsoid(at.f, -at.e, at.a, [5000 + 40 * r for r in range(r0, r1)])', [CHECK, PUB, PROJ]),
    ('30 m areas one row south', I, 'ellipsoid(at.f, -at.e, at.a, range(r0, r1))', 'ellipsoid(at.f, -at.e, at.a, range(r0 + 1, r1 + 1))', [CHECK, PROJ]),
    ('30 m areas on a sphere', I, 'a, b, e = 6378137.0, 6356752.314245179, 0.0818191908426215', 'a, b, e = 6378137.0, 6378137.0, 1e-3', [CHECK, PUB, PROJ]),
    ('landform 11 lost', I, '(form >= 1) & (form <= 11)', '(form >= 1) & (form <= 10)', [CHECK, PUB, PROJ]),
    ('centres 0.01% too large', I, 'round(Fraction(Decimal(x)) * 10_000)', 'round(Fraction(Decimal(x)) * 10_000) + 1', ['inputs']),
    ('centres of zone 5 0.01% too large', I, "table['chintamani'] = fits(table, published)",
     "table['chintamani'] = fits(table, published); table['zones']['5']['plains']['whole'][0][5] += 1", [CHECK]),
    ('land cover of 2024 twice', I, 'for y in years]', 'for y in [2024 if y == 2025 else y for y in years]]', [PUB, PROJ]),
    ('landform 9 a ridge', S, "'nine': VALLEYS", "'nine': RIDGES", [SELF, PUB, PROJ]),
    ('landform 3 a valley', S, "'three': RIDGES", "'three': VALLEYS", [SELF, PUB, PROJ]),
    ('class 13 not trees', S, '{6, 13}, {11}, {1, 2, 3, 4, 5}', '{6}, {11}, {1, 2, 3, 4, 5, 13}', [SELF, PUB, PROJ]),
    ('exactly 400 ha gets a label', S, 'area > ch.limit', 'area >= ch.limit', [SELF, PROJ]),
    ('the last of equally near centres', S, "'first': True", "'first': False", [SELF]),
    ('shares to the nearest', S, 'else part * 10_000 // whole', 'else (part * 10_000 + whole // 2) // whole', [SELF, PUB]),
    ('slopes use one crop for shrub', S, "'slopes': (0, 2, 5)}", "'slopes': (0, 3, 5)}", [SELF]),
    ('built-up land not in the divisor', S, '(*range(1, 9), NO_CLASS)', '(*range(1, 8), NO_CLASS)', [SELF, PUB, PROJ]),
    ('a tie without a class takes the smallest', S, "'none': 0}", "'none': min(known)}", [SELF]),
    ('land without a class always left out', S, "ch.empty == 'leave' and", '', [SELF, PROJ]),
    ('land without a class never left out', S, "ch.empty == 'leave' and", 'False and', [SELF, PROJ]),
    ('rows take the area of the row above', S, 'ground = [int(g) for g in ground]', 'ground = [int(g) for g in ground]; ground = ground[:1] + ground[:-1]', [SELF]),
]


def run(case):
    name, file, text, wrong, must = case
    with tempfile.TemporaryDirectory(dir=work) as t:
        t = pathlib.Path(t); code = t / 'code'; code.mkdir()
        for f in here.glob('*.py'): shutil.copy(f, code)
        source = (code / file).read_text()
        if text:
            if source.count(text) != 1: return name, f'the text is {source.count(text)} times in {file}', False
            (code / file).write_text(source.replace(text, wrong))
        def fails(script, *args): return subprocess.run([sys.executable, '-B', str(code / script), *map(str, args)], capture_output=True).returncode != 0
        data = pathlib.Path(work)
        if file == I and text:
            data = t / 'data'
            if fails(I, checkout, index, published, layer, data): return name, 'inputs', must == ['inputs']
        caught = [n for n, bad in (
            (CHECK, file == I and fails('check_inputs.py', checkout, tifs, layer, index, data, published)),
            (SELF, file == S and fails(S, 1200)), (PUB, fails('published.py', index, data, published)),
            (PROJ, fails('project.py', checkout, tifs, layer, index, data, published, 240, 7))) if bad]
    return name, ', '.join(caught) or 'nothing', set(must) <= set(caught) and bool(caught) == bool(text)


bad = 0
with ThreadPoolExecutor(2) as pool:
    for name, caught, good in pool.map(run, [m for m in MISTAKES if word in m[0]]):
        bad += not good; print(f'{name:44}{caught}{"" if good else "   NOT AS IT SHOULD BE"}', flush=True)
print('every mistake is caught' if not bad else f'{bad} not as they should be'); sys.exit(bool(bad))
