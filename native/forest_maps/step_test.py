#!/usr/bin/env python3
"""The program beside the centres and the ends of new pixels, as real numbers give them: python3 -I step_test.py PROGRAM

With degrees a line between two rows or columns lies half a mm on either side of a centre, or the end of the map half a mm on either side of the end of a
new pixel. So a centre or an end that is 1 mm off is seen, also when the law, the definition and the code agree on it. The program has to be sure each time."""
import pathlib, sys, tempfile
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); from forms import *; from reals import *
binary, folder, bad, done = sys.argv[1], pathlib.Path(tempfile.mkdtemp()), 0, 0
def same(name, got, want):
    global bad, done
    done += 1
    if got != want: bad += 1; print('WRONG', name, got, 'and not', want)
def size(length, want):
    """The number of units for which [length], which grows, is nearest above [want] mm. A unit is about 10^-7 mm."""
    low, high = 1, 2*10**15
    while high - low > 1:
        m = (low + high)//2; low, high = (m, high) if length(m) < want else (low, m)
    if abs(length(high) - want) > N('0.01'): sys.exit(f'no size gives {want} mm')
    return high
across = lambda d: A*K*PI/180*d/DEGREE
def made(h, w, **k):
    code, page, out = run(binary, 'maps', maps_file('degrees', h, w, [[1]*h*w]*5, **k), folder)
    if code != 0: sys.exit(f'not made: {code} {page}')
    return read_maps(page, out)
for y0 in (13*DEGREE, 0, 60*DEGREE, 2*10**11, -40*DEGREE):
    down = lambda d: north(y0) - north(y0 - d)
    for off in (N('-0.5'), N('0.5')):
        # Two source pixels, whose line is near the centre of the second new one.
        r = made(2, 2, y0=y0, dy=size(down, 37_500 + off), dx=size(across, 37_500 + off)); source = 1 if off < 0 else 0
        same(f'the centre of a row, {off} mm, from {y0}', r['rows'][1], source); same(f'the centre of a column, {off} mm', r['cols'][1], source); same('sure', r['sure'], True)
        # One source pixel, which ends near the end of the second new one.
        r = made(1, 1, y0=y0, dy=size(down, 50_000 + off), dx=size(across, 50_000 + off)); many = 2 if off < 0 else 3
        same(f'the last row, {off} mm, from {y0}', len(r['rows']), many); same(f'the last column, {off} mm', len(r['cols']), many); same('sure', r['sure'], True)
# The same far from the first new pixel, where a pitch or a middle that is a little off has grown.
y0 = 30*DEGREE; down = lambda d: north(y0) - north(y0 - d); far = 4_000
for off in (N('-0.5'), N('0.5')):
    r = made(2, 1, y0=y0, dy=size(down, 25_000*far + 12_500 + off), dx=10**11); same(f'the centre of row {far}, {off} mm', (r['rows'][far], r['sure']), (1 if off < 0 else 0, True))
    r = made(1, 1, y0=y0, dy=size(down, 25_000*far + off), dx=10**11); same(f'{far} rows, {off} mm', (len(r['rows']), r['sure']), (far if off < 0 else far + 1, True))
    r = made(1, 2, dy=10**11, dx=size(across, 25_000*far + 12_500 + off)); same(f'the centre of column {far}, {off} mm', (r['cols'][far], r['sure']), (1 if off < 0 else 0, True))
    r = made(1, 1, dy=10**11, dx=size(across, 25_000*far + off)); same(f'{far} columns, {off} mm', (len(r['cols']), r['sure']), (far if off < 0 else far + 1, True))
# Lines so near a middle or an end that the bounds leave two numbers, by section 11.3 of the rule: none at the end, else the smaller number, and not sure.
r = made(1, 1, dy=10**11, dx=923058695686141); same('a column at an undecided end', (r['cols'][3561:3563], r['sure']), ([0, -1], False))
r = made(1, 1, y0=y0, dy=64592335787877, dx=10**11); same('a row at an undecided end', (r['rows'][285:287], r['sure']), ([0, -1], False))
r = made(2, 1, y0=y0, dy=64592335787877, dx=10**11); same('a row at an undecided line', (r['rows'][286:288], r['sure']), ([0, 1], False))
r = made(1, 1, y0=y0, dy=177108093192030, dx=10**11); same('undecided rows', (len(r['rows']), r['sure']), (786, False))
print(f'{done - bad} of {done} lines beside a centre or an end as they should be'); sys.exit(bad > 0)
