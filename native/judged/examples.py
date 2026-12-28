#!/usr/bin/env python3
"""The examples of the rule, those that its section 9 asks for, and a number on each side of every limit, with results that are written by hand or
follow from one line: examples.py PROGRAM ..."""
import math, pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from files import *
bad = done = 0
folder = tempfile.TemporaryDirectory(); PROGRAM = None
def check(name, got, want):
    global bad, done
    done += 1
    if got != want: bad += 1; print('WRONG', name, str(got)[:400], 'and not', str(want)[:400])
def run(h, w, maps={}, **more): return ran(PROGRAM, packed(h, w, maps, **more), folder.name)
def put(h, w, base, *changes):
    """A map with [base] everywhere but at the places (row, column, number)."""
    v = [base] * (h * w)
    for r, c, x in changes: v[r * w + c] = x
    return v
def row(r, w, k): return r[k * w:(k + 1) * w]
def district(r): return [r.one[k] for k in ('unjudged', 'eligible', 'observed', 'predicted', 'difference', 'error', 'observed_share', 'predicted_share')]

def rule():
    # 1. The side.
    for ha, g in ((1, 4), (10_000, 400), (100_000, 1264), (1_000_000, 4000)): check(f'1 side of {ha} ha', run(1, 1, hectares=ha).one['side'], g)
    # 2. Which cell: every pixel of a column of 8 has a number of its own cell when all cells are kept, here with one pixel in each of 0, 1 and 2.
    r = run(8, 8); check('2 rows', [v > 0 for v in [r.numbers[8 * k + 2] for k in range(8)]], [False, False, True, True, True, True, False, False])
    r = run(8, 1, {'inside': [0, 1, 1, 0, 0, 0, 1, 0]}); check('2 cells of rows 1, 2 and 6', (r.numbers, r.cells), ([0, 1, 2, 0, 0, 0, 3, 0], [(1, 0, 0, 1), (2, 1, 0, 1), (3, 2, 0, 1)]))
    r = run(8, 1, {'inside': [1, 0, 0, 0, 0, 1, 0, 1]}); check('2 cells of rows 0, 5 and 7', (r.numbers, r.cells), ([1, 0, 0, 0, 0, 2, 0, 3], [(1, 0, 0, 1), (2, 1, 0, 1), (3, 2, 0, 1)]))
    # An odd side: 2 ha has 5, and row 2, whose centre is midway between the points at 0 and 5, goes to the south; in a row to the east.
    r = run(1, 13, {'inside': [0, 1, 1] + [0] * 10}, hectares=2); check('2 a tie goes to the east', (r.one['side'], r.cells), (5, [(1, 0, 0, 1), (2, 0, 1, 1)]))
    r = run(13, 1, {'inside': [0] * 6 + [1, 1] + [0] * 5}, hectares=2); check('2 a tie goes to the south', r.cells, [(1, 1, 0, 1), (2, 2, 0, 1)])
    # 3 to 6. Cells of 1 ha.
    hole = {'inside': put(8, 8, 1, (3, 3, 0))}
    for name, h, w, maps, found, kept0, kept1 in (('3', 8, 8, {}, 9, [(1, 1, 1, 16)], None), ('4', 8, 8, hole, 9, [(1, 1, 1, 15)], []), ('5', 8, 12, {'inside': put(8, 12, 1, (3, 3, 0))}, 12, [(1, 1, 2, 16)], None),
                                               ('6', 6, 4, {}, 4, [(1, 1, 0, 8), (2, 1, 1, 8)], []), ('6 one pixel, outside', 1, 1, {'inside': 0}, 0, [], [])):
        for whole, kept in ((0, kept0), (1, kept0 if kept1 is None else kept1)):
            r = run(h, w, maps, whole=whole); check(f'{name}, whole {whole}', (r.one['side'], r.one['found'], r.one['kept'], r.cells), (4, found, len(kept), kept))
            if not kept: check(f'{name}, whole {whole}, map', set(r.numbers), {0})
    # 7. The residual.
    loss = put(8, 8, 0, (0, 0, 1), (2, 2, 1), (2, 3, 1), (4, 4, 1), (4, 5, -1)); density = put(8, 8, 0, (2, 2, P), (3, 3, 100), (4, 4, -2), (4, 5, 7))
    for period, name in ((2, 'late'), (1, 'early')):
        r = run(8, 8, {name: loss, 'density': density}, period=period); check('7 residual', r.residuals, [(1, 14, 1_250_000_000, 625_000_100, -624_999_900)]); check('7 map', row(r.numbers, 8, 2), [0, 0, 1, 1, 1, 1, 0, 0])
        other = run(8, 8, {'early' if period == 2 else 'late': loss, 'density': density}, period=period); check('7 the other loss', other.residuals, [(1, 15, 0, P + 107, P + 107)])
    check('7 the page', run(8, 8, {'late': loss, 'density': density}).page, 'side 4\nfound 9\nkept 1\ncell 1 1 1 16\nresidual 1 14 1250000000 625000100 -624999900\n'
          'unjudged 2\neligible 38750000000\nobserved 1875000000\npredicted 625000100\ndifference -1249999900\nerror -666667\nobserved_share 48387\npredicted_share 16129\n')
    # 8. Both periods.
    cases = [(1, 0, 0, 1), (0, 0, 0, 0), (1, 1, 0, 2), (1, 0, 1, 3), (1, 1, 1, 3), (0, 0, 1, 3), (1, 1, -1, -1), (1, -1, 0, -1), (1, -1, 1, 3)]
    f, e, l, want = map(list, zip(*cases)); check('8 both periods', run(1, 9, {'first': f, 'early': e, 'late': l}).codes, want)
    # 9. The district.
    seven = {'inside': [1] * 6 + [0], 'start': [1] * 5 + [0, 1], 'late': [1, 0, 0, 0, -1, 0, 1], 'density': [312_500_000, 156_250_000, 0, -2, 5, 0, P]}
    check('9 district', district(run(1, 7, seven)), [2, 1_875_000_000, 625_000_000, 468_750_000, -156_250_000, -250_000, 333_333, 250_000])
    check('10 no loss', district(run(1, 1, {'density': 100})), [0, P, 0, 100, 100, M, 0, 0]); check('11 nothing eligible', district(run(1, 1, {'start': 0, 'density': 5})), [0, 0, 0, 0, 0, M, M, M])
    # 12. Refused.
    check('12 no hectares', run(1, 1, hectares=0).refused, 'hectares')
    for inside in (0, 1): check('12 a density above P', run(1, 1, {'inside': inside, 'density': P + 1}).refused, 'value density')

def section_9():
    # 1. A pixel that was no forest is in the sum of its cell and not in that of the district.
    r = run(8, 8, {'start': 0, 'density': 3}); check('9.1 start and the cells', (r.residuals, district(r)), ([(1, 16, 0, 48, 48)], [0, 0, 0, 0, 0, M, M, M]))
    # 2. The rounding of the error.
    for d, e in ((0, -1_000_000), (312, -1_000_000), (313, -999_999), (P, 0), (P - 1, 0), (P - 312, 0), (P - 313, -1)): check(f'9.2 error for {d}', district(run(1, 1, {'late': 1, 'density': d}))[5], e)
    # 3. Maps that do not fit each other.
    check('9.3 a loss without forest', run(1, 1, {'start': 0, 'first': 0, 'early': 1, 'late': 1}).code, 0)
    # 4. Rows, columns, pixels, in this order.
    for h, w, why in ((0, 1, 'rows'), (0, 0, 'rows'), (-1, 2**62, 'rows'), (1, 0, 'columns'), (2**62, 0, 'columns'), (2**62, 1, 'pixels'), (16_777_217, 1, 'pixels'), (4097, 4096, 'pixels'), (2**62, 2**62, 'pixels'), (2**32, 2**32, 'pixels'), (-2**63, 1, 'rows'), (1, -2**63, 'columns')):
        check(f'9.4 {h} by {w}', run(1, 1, head={0: h, 1: w}).refused, why)
    # A cell of exactly 99.9% of the largest. With 64 ha the side is 32: the cells (1, 1) and (1, 2) have rows 16 to 47 and columns 16 to 47 and 48 to 79.
    for first, second, kept in ((1000, 999, [1]), (1001, 1000, [1, 2]), (999, 1000, [2]), (1000, 1001, [1, 2]), (1000, 1000, [1, 2]), (1002, 1000, [1])):
        v = [0] * (64 * 96)
        for b, n in ((1, first), (2, second)):
            for k in range(n): v[(16 + k // 32) * 96 + 32 * b - 16 + k % 32] = 1
        r = run(64, 96, {'inside': v}, hectares=64); check(f'9 cells with {first} and {second}', r.cells, [(i + 1, 1, b, (first, second)[b - 1]) for i, b in enumerate(kept)])
    # The order of the numbers: by a, then b.
    r = run(12, 12, {'late': put(12, 12, 0, (2, 6, 1))}); check('9 order', (r.cells, r.residuals), ([(1, 1, 1, 16), (2, 1, 2, 16), (3, 2, 1, 16), (4, 2, 2, 16)], [(1, 16, 0, 0, 0), (2, 16, P, 0, -P), (3, 16, 0, 0, 0), (4, 16, 0, 0, 0)]))
    check('9 order on the map', [r.numbers[k * 12 + j] for k, j in ((2, 2), (5, 9), (6, 5), (9, 6))], [1, 2, 3, 4])
    # A map of the wrong size that also has a wrong value.
    for m in MAPS: check(f'9 {m} of another size with a wrong value', run(2, 3, {m: 9 if m != 'density' else P + 1}, sizes={m: (3, 2)}).refused, f'size {m}')

def limits():
    check('the side for all areas near a square', [k for k in range(1, 1001) for ha in {k * k - 1, k * k, k * k + 1} if 1 <= ha <= 10**6 and k % 20 == 1 and run(1, 1, hectares=ha).one['side'] != math.isqrt(10_000 * ha) // 25], [])
    # The side is cut and not rounded: 6 ha has 244.9 m, which is 9.8 pixels; 7 ha 264.5 m, 10.6.
    for ha, g in ((3, 6), (6, 9), (7, 10), (999_999, 3999)): check(f'side of {ha} ha', run(1, 1, hectares=ha).one['side'], g)
    # The arguments, on each side of each limit, and all their orders.
    for k, name, low, high in ((2, 'period', 1, 2), (3, 'hectares', 1, 10**6), (4, 'whole', 0, 1)):
        for v in (low, high): check(f'{name} {v}', run(1, 1, head={k: v}).code, 0)
        for v in (low - 1, high + 1, -2**63, 2**63 - 1, 2**32 + low, 2**56 + low): check(f'{name} {v}', (run(1, 1, head={k: v}).refused, run(1, 1, head={k: v}).code), (name, 2))
    # Every reason with each one after it: the first is said.
    reasons = [('rows', {'head': {0: 0}}), ('columns', {'head': {1: 0}}), ('pixels', {'head': {0: 2**40}}), ('period', {'head': {2: 3}}), ('hectares', {'head': {3: 0}}), ('whole', {'head': {4: 2}})]
    reasons += [(f'size {m}', {'head': {5 + 2 * i: 2}}) for i, m in enumerate(MAPS)] + [('length', {'more': b'\0'})] + [(f'value {m}', {'maps': {m: 10**9}}) for m in MAPS]
    for i, (first, x) in enumerate(reasons):
        for second, y in reasons[i:]:
            if {first, second} == {'rows', 'pixels'}: continue
            b = packed(1, 1, x.get('maps', {}) | y.get('maps', {}), head=y.get('head', {}) | x.get('head', {})) + x.get('more', y.get('more', b''))
            check(f'{first} before {second}', ran(PROGRAM, b, folder.name).refused, first)
    for n in (0, 1, 135): check(f'{n} bytes', ran(PROGRAM, packed(0, 0, {}, period=7)[:n], folder.name).refused, 'length')
    check('a byte is missing', ran(PROGRAM, packed(2, 2, {})[:-1], folder.name).refused, 'length'); check('136 bytes', ran(PROGRAM, packed(1, 1, {})[:136], folder.name).refused, 'length')
    for i, m in enumerate(MAPS):
        for rows, cols in ((1, 6), (2, 4), (3, 3), (3, 2), (2**62, 3), (2, -3)): check(f'{m} has {rows} by {cols}', run(2, 3, head={5 + 2 * i: rows, 6 + 2 * i: cols}).refused, f'size {m}')
    # The values of each map, at each place of it.
    good = {'inside': (0, 1), 'density': (-2, -1, 0, 1, P - 1, P)}; wrong = {'inside': (-1, 2, 257), 'density': (-3, P + 1, -2**31, 2**31 - 1)}
    for m in MAPS:
        for v in good.get(m, (-1, 0, 1)): check(f'{m} {v}', run(1, 2, {m: [0, v]}).code, 0)
        for v in wrong.get(m, (-2, 2, 256, -2**31)):
            for k in range(6): check(f'{m} {v} at {k}', run(2, 3, {m: put(2, 3, 0, (k // 3, k % 3, v))}).refused, f'value {m}')
    # What counts in a cell and in the district: each loss with densities on both sides of 0. All of the pixels of cell (1, 1) are alike.
    for period, name in ((1, 'early'), (2, 'late')):
        for loss in (-1, 0, 1):
            for d in (-2, -1, 0, 1, P):
                n = 16 if loss >= 0 and d >= 0 else 0; lost = n * P if loss == 1 else 0; much = n * max(d, 0)
                r = run(8, 8, {name: loss, 'density': d}, period=period); check(f'loss {loss} and density {d}', r.residuals, [(1, n, lost, much, much - lost)])
                got = district(r); n *= 4; check(f'district, loss {loss} and density {d}', got[:5], [64 - n, n * P, 4 * lost, 4 * much, 4 * (much - lost)])
    # A pixel outside is in no cell and not in the district.
    r = run(8, 8, {'inside': put(8, 8, 1, (2, 2, 0)), 'late': put(8, 8, 0, (2, 2, 1)), 'density': 2}); check('outside', (r.cells, r.residuals, r.numbers[18], district(r)[:4]), ([(1, 1, 1, 15)], [(1, 15, 0, 30, 30)], 0, [0, 63 * P, 0, 126]))
    # Halves go up: 7812.5, and errors of half a millionth.
    check('half a millionth', district(run(1, 128, {'late': put(1, 128, 0, (0, 0, 1)), 'density': 0}))[6], 7813)
    for d, e in ((-1875, -1), (-1876, -2), (-626, -1), (-625, 0), (-624, 0), (624, 0), (625, 1), (1874, 1), (1875, 2)):
        check(f'error for {d}', district(run(1, 3, {'late': [1, 1, 0], 'density': [P, P - 2000, 2000 + d]}))[4:6], [d, e])
    # Edges of the grid: the last row and column, and cells that are all kept in a strip.
    r = run(3, 6, {'inside': put(3, 6, 0, (0, 0, 1), (2, 5, 1))}); check('first and last pixel', (r.cells, r.numbers), ([(1, 0, 0, 1), (2, 1, 1, 1)], put(3, 6, 0, (0, 0, 1), (2, 5, 2))))
    r = run(1, 100); check('a row', (r.one['found'], r.one['kept'], r.cells[0], r.cells[-1]), (26, 24, (1, 0, 1, 4), (24, 0, 24, 4)))
    r = run(4000, 1, {'density': P, 'late': 0}, hectares=1_000_000); check('the largest cell', (r.one['side'], r.cells, r.residuals), (4000, [(1, 0, 0, 2000), (2, 1, 0, 2000)], [(1, 2000, 0, 2000 * P, 2000 * P), (2, 2000, 0, 2000 * P, 2000 * P)]))

for PROGRAM in sys.argv[1:]:
    done = bad = 0; rule(); section_9(); limits(); print(f'{pathlib.Path(PROGRAM).name}: {done - bad} of {done} examples as they should be', flush=True)
    if bad: sys.exit(1)
