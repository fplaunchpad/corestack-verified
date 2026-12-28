#!/usr/bin/env python3
"""The examples of sections 10 and 11 of the rule, and those that a program needs besides: python3 -I examples.py PROGRAM"""
import pathlib, struct, sys, tempfile
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); from forms import *
binary = sys.argv[1]; folder = pathlib.Path(tempfile.mkdtemp()); done = 0
def same(name, got, want):
    global done; done += 1
    if got != want: sys.exit(f'{name}: {got} and not {want}')
def maps(name, kind, rows, state=None, refused=None, **k):
    """[rows]: the states of all years as lists of rows, or three such maps in [state]."""
    three = state or [rows]*3; h, w = len(three[0]), len(three[0][0]); flat = lambda m: [v for r in m for v in r]
    inside = k.pop('inside', [[1]*w]*h); division = k.pop('division', [[7]*w]*h); raw = k.pop('raw', None)
    code, page, out = run(binary, 'maps', raw or maps_file(kind, h, w, [flat(inside), flat(division), *map(flat, three)], **k), folder)
    if refused: same(name, (code, page, out), (2, ['refused ' + refused], None)); return
    if code: sys.exit(f'{name}: ends with {code}, {page}')
    return read_maps(page, out)
ones = lambda h, w: [[1]*w]*h
D = 10**15

# Moving. The lists are the source rows and the source columns.
r = maps('1', 'metres', ones(2, 6)); same('1', (r['rows'], r['cols'], r['sure']), ([0, 1, -1], [0, 1, 2, 2, 3, 4, 5, -1], True))
r = maps('2', 'metres', ones(1, 2), dx=37_500, dy=37_500); same('2', (r['rows'], r['cols']), ([0, -1], [0, 1, 1]))
r = maps('2, down', 'metres', ones(2, 1), dx=37_500, dy=37_500); same('2, down', (r['rows'], r['cols']), ([0, 1, 1], [0, -1]))
r = maps('3', 'metres', ones(5, 5), dx=10_000, dy=10_000); same('3', (r['rows'], r['cols']), ([1, 3], [1, 3]))
small = 3*10**11
r = maps('4', 'degrees', ones(4, 4), x0=78*D, y0=135*D//10, dx=small, dy=small); same('4', (r['rows'], r['cols'], r['sure']), ([0, 1, 1, 2, 3, 3], [0, 1, 2, 3, 3], True))
r = maps('5', 'degrees', ones(4, 4), x0=78*D, y0=34*D, dx=small, dy=small); same('5', (r['rows'], r['cols'], r['sure']), ([0, 1, 1, 2, 3, -1], [0, 1, 2, 3, 3], True))
maps('6', 'metres', ones(2, 2), dx=0, refused='width'); maps('6', 'degrees', ones(2, 2), x0=78*D, y0=60*D+1, dx=small, dy=small, refused='sides')
# The bounds leave open whether new column 3562 begins before the end of this column: by section 11.3 it has no source, and the map is not sure.
r = maps('an undecided end', 'degrees', ones(1, 1), dx=923_058_695_686_141, dy=10**11); same('an undecided end', (r['cols'][3560:3563], r['sure']), ([0, 0, -1], False))
maps('60 degrees', 'degrees', ones(2, 2), x0=78*D, y0=60*D, dx=small, dy=small)

# Distances. Pixels of 25 m, so the new grid is the source.
P = dict(dx=25_000, dy=25_000)
def far(name, rows, want, **k): r = maps(name, 'metres', rows, **P, **k); same(name, r['d1'], want); return r
far('7', [[1, 1, 1, 0]], [[75, 50, 25, 0]])
far('8', [[0, 1, 1], [1, 1, 1], [1, 1, 1]], [[0, 25, 50], [25, 35, 55], [50, 55, 70]])
far('9', [[1, 1, 1, 0]], [[0, 25, 25, 0]], inside=[[0, 1, 1, 1]]); far('9', [[1, 1, 1, 0]], [[75, 50, 25, 0]], inside=[[0, 1, 1, 1]], border=0)
far('10', [[1, -1, 1, 1, 0]], [[100, -1, 50, 25, 0]]); far('10', [[1, -1, 1, 1, 0]], [[25, 0, 25, 25, 0]], blank=1)
far('11', [[1, 1]], [[-1, -1]])
for y in (1, 2, 3):
    three = [ones(1, 3)]*3; three[y-1] = [[1, 1, 0]]; r = maps('each year', 'metres', None, three, **P)
    same(f'distance of year {y}', [r[f'd{i}'] for i in (1, 2, 3)], [[[50, 25, 0]] if i == y else [[-1]*3] for i in (1, 2, 3)])

# States and changes, one pixel after the other in one row.
def years(name, given, **k): r = maps(name, 'metres', None, [[[t[y] for t in given]] for y in range(3)], **P, **k); return r, [tuple(r[f't{y}'][0][i] for y in (1, 2, 3)) for i in range(len(given))]
given = [(1, 0, 1), (0, 1, 1), (1, -1, 1), (1, -1, 0)]
same('12', years('12', given, regrown=0)[1], [(1, 0, 0), (0, 0, 0), (1, -1, -1), (1, -1, 0)]); same('12', years('12', given)[1], given)
r, _ = years('13', [(1, 0, 0), (0, 1, 1), (1, 1, 1), (0, 0, 0), (1, -1, 0), (-1, 0, 0), (0, -1, 1), (-1, 1, 0)])
same('13', (r['change12'], r['loss12'], r['gain12']), ([[1, -1, 0, 0, 2, 2, 2, 2]], [[1, 0, 0, 0, -1, -1, -1, -1]], [[0, 1, 0, 0, -1, -1, -1, -1]]))
same('13, 1 to 3', r['change13'], [[1, -1, 0, 0, 1, 2, -1, 2]]); same('13, 2 to 3', r['change23'], [[0, 0, 0, 0, 2, 0, 2, 1]])
r, _ = years('changes of the counted states', [(1, 0, 1), (0, 1, 1)], regrown=0)
same('as given', (r['change23'], r['gain23'], r['change13']), ([[-1, 0]], [[1, 0]], [[0, -1]])); same('counted', (r['change23_counted'], r['gain23_counted'], r['change13_counted'], r['loss13_counted']), ([[0, 0]], [[0, 0]], [[1, 0]], [[1, 0]]))

# The threshold. Each number is the distance of a lost pixel: a row of its own, with an edge pixel at that distance and nothing near.
def losses(name, distances, want, **k):
    """The rows are forest in the first year but for one pixel, 40 rows of forest lie between two of them."""
    w = max(distances, default=25)//25 + 1; s1, s3 = [], []
    for d in distances:
        s1 += [[0] + [1]*(w-1)] + [[-1]*w]*40; s3 += [[0] + [0 if i == d//25 else 1 for i in range(1, w)]] + [[-1]*w]*40
    s1 = s1 or [[0, 1]]; s3 = s3 or [[0, 1]]
    r = maps(name, 'metres', None, [s1, s1, s3], **P, **k); same(name, r['limit'], want)
losses('14', [25, 25, 50, 50], 'threshold 37'); losses('14', [25, 25, 50, 50, 50], 'threshold 62')
losses('15', [25, 50, 50], 'threshold 62'); losses('15', [25, 100, 100], 'threshold 112'); losses('15', [25, 25, 50, 50], 'threshold 62', share=1000); losses('15', [], 'no loss')
losses('the first share', [25, 25, 50, 50], 'threshold 37', share=1)
# 40 40 40 of example 15 are no distances on a grid of 25 m. Here are three of 35, whose bin begins at 35.
corner = [[0, 1], [1, 1]]; gone = [[0, 1], [1, 0]]; wide = lambda c: [sum(([*row, -1, -1, -1] for _ in range(3)), []) for row in c]
same('15, one bin', maps('15', 'metres', None, [wide(corner), wide(corner), wide(gone)], **P)['limit'], 'threshold 47')
same('no edge', maps('no edge', 'metres', None, [[[1, 1]], [[1, 1]], [[1, 0]]], **P)['limit'], 'no edge')

# Section 11.
r = maps('11.1', 'metres', ones(2, 2)); same('11.1', r['d1'], [[50, 25, 0], [25, 25, 0], [0, 0, 0]]); same('11.1', maps('11.1', 'metres', ones(2, 2), **P)['d1'], [[-1, -1], [-1, -1]])
r = maps('no source', 'metres', ones(2, 2)); same('no source: not known, and in no district', [r[k][2][2] for k in ('inside', 'division', 's1', 't3', 'change12', 'loss12', 'd1')], [0, 0, -1, -1, 2, -1, 0])
same('no source, border 0', maps('no source', 'metres', ones(2, 2), border=0)['d1'], [[-1]*3]*3)
r, _ = years('0 to -1', [(0, -1, 0)]); same('0 to -1', (r['change12'], r['change23'], r['change13']), ([[2]], [[2]], [[0]]))
r = maps('losses outside', 'metres', None, [[[0, 1, 1, 1]]]*2 + [[[0, 0, 1, 0]]], inside=[[1, 0, 1, 1]], border=0, **P); same('losses outside do not count', (r['limit'], r['loss13']), ('threshold 87', [[0, 1, 0, 1]]))
same('no loss inside', maps('no loss inside', 'metres', None, [[[0, 1]]]*2 + [[[0, 0]]], inside=[[1, 0]], border=0, **P)['limit'], 'no loss')
bad = [[1, 9], [1, 1]]
maps('wrong size and value', 'metres', None, [bad, ones(2, 2), ones(2, 2)], sizes=[(2, 2), (2, 2), (2, 2), (2, 2), (2, 3)], refused='size s3'); maps('wrong value', 'metres', None, [ones(2, 2), bad, ones(2, 2)], refused='value s2')
for k, word in ((dict(kind=3), 'kind'), (dict(kind=0), 'kind'), (dict(regrown=2), 'regrown'), (dict(border=-1), 'border'), (dict(blank=2), 'blank'), (dict(share=0), 'share'), (dict(share=1001), 'share'), (dict(dy=1_000_001), 'height')):
    kind = k.pop('kind', 'metres'); maps(word, kind, ones(2, 2), refused=word, **k)
for h, w, word in ((0, 2, 'rows'), (1_000_001, 2, 'rows'), (2, 0, 'columns'), (0, 0, 'rows')): maps(word, 'metres', ones(1, 1), raw=maps_file('metres', h, w, [[]]*5), refused=word)
maps('too many', 'metres', ones(5, 5), dx=1_000_000, dy=1_000_000); maps('too many', 'metres', ones(103, 103), dx=1_000_000, dy=1_000_000, refused='pixels')
maps('west', 'degrees', ones(1, 1), x0=-180*D-1, y0=0, dx=small, dy=small, refused='sides'); maps('east', 'degrees', ones(1, 1), x0=180*D-small+1, y0=0, dx=small, dy=small, refused='sides')
maps('south', 'degrees', ones(1, 1), x0=0, y0=-60*D+small-1, dx=small, dy=small, refused='sides')
maps('huge numbers', 'degrees', ones(1, 1), x0=0, y0=0, dx=2**63-1, dy=small, refused='sides'); maps('huge numbers', 'degrees', ones(1, 1), x0=0, y0=0, dx=-2**63, dy=small, refused='width'); maps('no metres', 'metres', ones(1, 1), dx=2**62, refused='width')
maps('with metres the corner does not count', 'metres', ones(1, 1), x0=2**63-1, y0=-2**63)

# Two faults in one file, and numbers just out of their range.
maps('regrown before border', 'metres', ones(2, 2), regrown=2, border=2, refused='regrown')
maps('sizes in their order', 'metres', ones(2, 2), sizes=[(2, 2), (2, 3), (2, 3), (2, 2), (2, 2)], refused='size division')
for v, maps_, word in ((1000, (1,), 'division'), (-1, (1,), 'division'), (2, (2,), 's1'), (-2, (3,), 's2'), (2, (4,), 's3'), (2, (0,), 'inside'), (5000, (1, 2), 'division'), (9, (2, 3), 's1')):
    five = [[1], [1], [1], [1], [1]]
    for m in maps_: five[m] = [v]
    maps(f'value {word}', 'metres', ones(1, 1), raw=maps_file('metres', 1, 1, five, **P), refused='value ' + word)
# Not sure. The numbers were looked for: a column ends so near to the centre of new column 3562, and to the end of 2707 new ones, that the bounds
# do not decide. The smaller number is given, which is column 0 there and 2707 columns here.
for name, w, dx, columns, last in (('a centre that is not sure', 3, 923_058_695_686_141, 10_688, 3562), ('a side that is not sure', 1, 701_395_056_623_827, 2707, 2706)):
    code, page, out = run(binary, 'maps', maps_file('degrees', 1, w, [[1]*w]*5, dx=dx, dy=10**11), folder); r = read_maps(page, out)
    same(name, (code, r['sure'], len(r['cols']), r['cols'].index(1) - 1 if w == 3 else len(r['cols']) - 1), (0, False, columns, last))

# Classes.
def classes(name, n, top, risk, use=None, want=None, v=None, refused=None, **k):
    code, page, out = run(binary, 'classes', classes_file(n, top, risk, use or [1]*len(risk), **k), folder)
    if refused: same(name, (code, page, out), (2, ['refused ' + refused], None))
    else: same(name, (code, page, list(struct.unpack(f'<{len(out or b"")}b', out or b''))), (0, [f'made {len(risk)} {v}'], want))
classes('16', 30, 1000, [0, 500, 900, 999, 1000, -1, 7], [1]*6 + [0], [1, 13, 26, 30, 30, -1, 0], 1000)
classes('17', 2, 1000, [0, 585, 586, 1000], None, [1, 1, 2, 2], 1000); classes('17', 1, 1000, [0, 585, 586, 1000], None, [1]*4, 1000)
classes('18', 2, 0, [0, 500, 1000], [1, 1, 0], [1, 2, 0], 500)
classes('19', 30, 0, [0, 0], refused='zero'); classes('19', 30, 10, [11], refused='above'); classes('19', 30, 0, [-1, 5], [1, 0], [-1, 0], 0)
classes('a top and no risk', 30, 10, [-1, 5], [1, 0], [-1, 0], 0); classes('above the top without use', 30, 10, [11, 10], [0, 1], [0, 30], 10); classes('0 with a top', 3, 10, [0], None, [1], 10)
classes('largest', 60, 10**9, [0, 10**9 - 1, 10**9], None, [1, 60, 60], 10**9)
classes('lengths', 0, -1, [1, 2], [1], refused='lengths'); classes('pixels', 0, -1, [], refused='pixels'); classes('classes', 61, -1, [-2], [2], refused='classes'); classes('classes', 0, -1, [-2], [2], refused='classes')
classes('top', 1, -1, [-2], [2], refused='top'); classes('top', 1, 10**9 + 1, [-2], [2], refused='top'); classes('all risks before any use', 1, 1, [1, -2], [2, 1], refused='risk'); classes('risk', 1, 1, [10**9 + 1], [2], refused='risk'); classes('use', 1, 1, [5], [2], refused='use')

# Slope.
def slope(name, heights, want=None, east=30_000, south=30_000, refused=None, sure=True, **k):
    h, w = len(heights), len(heights[0]); of = lambda v: v if isinstance(v, list) else [v]*h
    code, page, out = run(binary, 'slope', slope_file(h, w, of(east), of(south), [v for r in heights for v in r], **k), folder)
    if refused: same(name, (code, page, out), (2, ['refused ' + refused], None)); return
    cells = list(struct.iter_unpack('<ib', out)); same(name, (page, [[cells[r*w+c][0] for c in range(w)] for r in range(h)], all(c[1] == 1 for c in cells)), ([f'made {h} {w}'], want, sure))
M = -1_000_000
slope('20', [[0, 300, 600]]*3, [[5711]*3]*3); slope('21', [[0, 3000]]*2, [[45_000]*2]*2); slope('22', [[0, 100, 600]]*2, [[1909, 5711, 9462]]*2)
slope('23', [[0, 300, M, 900], [0, 300, 600, 900]], [[5711, 5711, M, M], [5711, 5711, M, 5711]])
slope('24', [[0, 300]], [[M, M]]); slope('one column', [[0], [300]], [[M], [M]]); slope('25', [[0, 300], [200, 500]], [[8049]*2]*2, south=20_000); slope('26', [[0, 1_000_000]]*2, [[89_994]*2]*2, east=1000, south=1000)
slope('flat', [[7, 7], [7, 7]], [[0, 0], [0, 0]]); slope('steepest', [[-100_000, 1_000_000], [1_000_000, -100_000]], [[89_996]*2]*2, east=1000, south=1000)
slope('its own row', [[0, 300], [0, 300]], [[5711]*2, [45_000]*2], east=[30_000, 3_000])
slope('a gap beside', [[0, 0, 0], [0, M, 600], [0, 300, 900]], [[0, M, 11_310], [M, M, M], [5711, M, 12_604]])
slope('east before south', [[0, 0]]*2, east=[1000, 999], south=[0, 0], refused='east'); slope('south', [[0, 0]]*2, east=1000, south=[1000, 1_000_001], refused='south'); slope('size', [[1_000_001, 0]]*2, size=(3, 2), refused='size'); slope('height', [[-100_001, 0]]*2, refused='height')
slope('lengths before sizes', [[0, 0]]*2, east=[0, 0], south=[1000], refused='souths'); slope('length of east', [[0, 0]]*2, east=[0], south=[0], refused='easts')
for h, w, word in ((0, 0, 'rows'), (40_001, 0, 'rows'), (1, 0, 'columns'), (1, 40_001, 'columns')): same(word, run(binary, 'slope', slope_file(h, w, [], [], []), folder), (2, ['refused ' + word], None))
for program, whole in (('maps', maps_file('metres', 1, 1, [[1]]*5)), ('classes', classes_file(1, 1, [1], [1])), ('slope', slope_file(1, 1, [1000], [1000], [0]))):
    for data in (b'', whole[:-1], whole + b'\0'): same(f'{program}, another length', run(binary, program, data, folder), (2, ['refused length'], None))
slope('south before the size', [[0, 0]]*2, east=1000, south=[1000, 999], size=(3, 2), refused='south')
# The first of four pixels is not sure in the first three, where the slope is within 10^-20 of half a step, and it is the smaller number. In the last
# one it is about 10^-9 of a degree below half a step, or a little more, and has to be sure.
for s, e, o, a, b, sure in ((77_879, 973_605, 926_353, 131, 431_352, 0), (78_588, 921_762, 583_522, 509, 289_095, 0), (66_117, 668_648, 651_636, 335, 147_171, 0), (None, 45_910, 274_571, 33, 21_825, 1)):
    code, page, out = run(binary, 'slope', slope_file(2, 2, [e]*2, [o]*2, [0, a, b, 0]), folder); got = struct.unpack_from('<ib', out)
    same('half a step', (code, got[0] if s else None, got[1]), (0, s, sure))
print(f'{done} examples hold')
