#!/usr/bin/env python3
"""The step between Vox and Lean, which no tool checks: python3 -I step_test.py PROGRAM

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
    low, high = 1, 10**13
    while high - low > 1:
        m = (low + high)//2; low, high = (m, high) if length(m) < want else (low, m)
    assert abs(length(high) - want) < N('0.01'); return high
across = lambda d: A*K*PI/180*d/DEGREE
def made(h, w, **k): code, page, out = run(binary, 'maps', maps_file('degrees', h, w, [[1]*h*w]*5, **k), folder); assert code == 0, page; return read_maps(page, out)
for y0 in (13*DEGREE, 0, 60*DEGREE, 2*10**11, -40*DEGREE):
    down = lambda d: north(y0) - north(y0 - d)
    for off in (N('-0.5'), N('0.5')):
        # Two source pixels, whose line is near the centre of the second new one.
        r = made(2, 2, y0=y0, dy=size(down, 37_500 + off), dx=size(across, 37_500 + off)); source = 1 if off < 0 else 0
        same(f'the centre of a row, {off} mm, from {y0}', r['rows'][1], source); same(f'the centre of a column, {off} mm', r['cols'][1], source); same('sure', r['sure'], True)
        # One source pixel, which ends near the end of the second new one.
        r = made(1, 1, y0=y0, dy=size(down, 50_000 + off), dx=size(across, 50_000 + off)); many = 2 if off < 0 else 3
        same(f'the last row, {off} mm, from {y0}', len(r['rows']), many); same(f'the last column, {off} mm', len(r['cols']), many); same('sure', r['sure'], True)
print(f'{done - bad} of {done} lines beside a centre or an end as they should be'); sys.exit(bad > 0)
