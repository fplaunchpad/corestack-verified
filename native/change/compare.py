"""Compare the areas of change with CoRE Stack's own rules on the same pixels.

usage: compare.py CORE_STACK_CHECKOUT CODES        (from `run codes CODES`: all values 0 to 13 in six years)
       compare.py CORE_STACK_CHECKOUT PIXELS ELLIPSOID.csv YEAR,YEAR,YEAR,YEAR,YEAR,YEAR
PIXELS.bin and PIXELS.json come from `class-areas clip`: which pixels are in a watershed and how
large they are is taken from there, so this compares the groups, periods, codes and sums only.
Needs numpy. The project's code is read from the checkout and run as it is.
"""
import ast, csv, json, pathlib, sys
import numpy as np
repo = sys.argv[1]
source = (pathlib.Path(repo)/'computing/change_detection/change_detection_local.py').read_text()
tree = ast.parse(source)
def wanted(n):
    if isinstance(n, ast.FunctionDef):
        return n.name in ('_build_lookup_table', '_as_lulc_int_array', '_remap_array', '_combine_transitions') \
            or n.name.startswith(('_compute_', '_build_de', '_build_aff')) and 'outputs' not in n.name and 'output' not in n.name
    return isinstance(n, ast.Assign) and n.targets[0].id.endswith(('_REMAP', '_LOOKUP'))
tree.body = [n for n in tree.body if wanted(n)]
env = {'np': np}; exec(compile(tree, 'change_detection_local.py', 'exec'), env)
rules = [env[f'_compute_{n}_change'] for n in
         ('built_up', 'degradation', 'deforestation', 'afforestation', 'crop_intensity', 'shrub')]
totals = [[2, 3, 4], [2, 3, 4], [2, 3, 4, 5], [2, 3, 4, 5], [1, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6]]
if len(sys.argv) == 3:
    ours = np.fromfile(sys.argv[2], np.uint8).reshape(6, 14**6)
    k = np.arange(14**6); maps = [(k // 14**(5 - i) % 14).astype(np.int16) for i in range(6)]
    empty = [np.isin(m, [0, 5]) for m in maps]
    gap = (empty[0] & empty[1] & empty[2]) | (empty[3] & empty[4] & empty[5])
    wrong = 0
    for t, rule in enumerate(rules):
        code = rule(maps); wrong += int((ours[t] != np.where(gap, 14, np.where(code == 0, 10, code))).sum())
    print(f'{ours.size} codes compared, {wrong} differ'); sys.exit(bool(wrong))
pixels, table, years = sys.argv[2:]
index = json.load(open(pixels + '.json')); data = np.memmap(pixels + '.bin', np.uint8, 'r')
place = [index['years'].index(int(y)) for y in years.split(',')]; n = len(index['years'])
ours = {(r['uid'], int(r['theme'])): r for r in csv.DictReader(open(table))}
cells = wrong = zero = 0
for w in index['windows']:
    ground = np.array(w['ground'], np.int64); shape = len(ground), w['width']; size = shape[0]*shape[1]
    maps = [np.array(data[w['at'] + k*size:w['at'] + (k + 1)*size]).reshape(shape) for k in place]
    inside = maps[0] != 254
    assert all(((m != 254) == inside).all() for m in maps)
    maps = [np.where(m <= 13, m, 0) for m in maps]
    for t, rule in enumerate(rules):
        code = rule(maps); r = ours.pop((w['uid'], t))
        area = lambda which: int((which & inside).sum(axis=1) @ ground)
        want = {f'code_{g}': area(code == g) for g in range(1, 10)}
        want |= {'changed': area(np.isin(code, totals[t])), 'total': area(inside)}
        want['other+missing'] = want['total'] - sum(want[f'code_{g}'] for g in range(1, 10))
        r['other+missing'] = int(r['other']) + int(r['missing'])
        for k, v in want.items():
            cells += 1; zero += v == 0
            if int(r[k]) != v: wrong += 1; print(w['uid'], t, k, 'ours', r[k], 'theirs', v)
print(f'{cells} areas compared, {zero} of them 0; {wrong} differ; {len(ours)} rows left over')
sys.exit(bool(wrong or ours or not cells))
