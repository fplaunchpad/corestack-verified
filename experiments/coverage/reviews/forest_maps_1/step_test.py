"""Examples for the step between Vox and Lean: with degrees a line between two rows or columns lies half a mm on either side of a centre, and half a mm on
either side of the end of a new pixel. And slopes that are not sure. python3 -I step_test.py BASE PROGRAM RUNS. Exits with 1 when one is not as it should be."""
import pathlib, sys, struct, re
from decimal import Decimal as N, getcontext
sys.dont_write_bytecode = True; base = pathlib.Path(sys.argv[1]).resolve(); sys.path.insert(0, str(base/'native/forest_maps')); from forms import *
src = (base/'native/forest_maps/compare.py').read_text(); getcontext().prec = 60; exec(src[src.index('# {1 Real numbers}'):src.index('# {1 Program A}')])
exe, t = sys.argv[2], pathlib.Path(sys.argv[3]).resolve(); bad = 0
def same(name, got, want):
    global bad
    if got != want: bad = 1; print('WRONG', name, got, 'and not', want)
def solve(length, want):
    lo, hi = 1, 10**13
    while hi - lo > 1:
        m = (lo+hi)//2
        if length(m) < want: lo = m
        else: hi = m
    return hi
for y0 in (13*DEGREE, 0, 60*DEGREE, 2*10**11, -40*DEGREE):
    down = lambda d: north(y0) - north(y0-d); across = lambda d: A*K*PI/180*d/DEGREE
    for off in ('-0.5', '0.5'):
        at = N(37_500) + N(off); dy, dx = solve(down, at), solve(across, at); assert abs(down(dy)-at) < N('0.01') and abs(across(dx)-at) < N('0.01')
        want = 1 if at < 37_500 else 0
        c, page, out = run(exe, 'maps', maps_file('degrees', 2, 2, [[1]*4]*5, y0=y0, dy=dy, dx=dx), t); r = read_maps(page, out)
        same(f'centre {off} mm, {y0}', (r['rows'][1], r['cols'][1], r['sure']), (want, want, True))
        at = N(50_000) + N(off); dy, dx = solve(down, at), solve(across, at); n = 2 if at < 50_000 else 3
        c, page, out = run(exe, 'maps', maps_file('degrees', 1, 1, [[1]]*5, y0=y0, dy=dy, dx=dx), t); r = read_maps(page, out)
        same(f'end {off} mm, {y0}', (len(r['rows']), len(r['cols']), r['sure']), (n, n, True))
for s, e, so, a, b in ((77879, 973605, 926353, 131, 431352), (78588, 921762, 583522, 509, 289095), (66117, 668648, 651636, 335, 147171)):
    c, page, out = run(exe, 'slope', slope_file(2, 2, [e]*2, [so]*2, [0, a, b, 0]), t); same(f'a slope that is not sure, {s}', struct.unpack_from('<ib', out), (s, 0))
print('step_test:', 'WRONG' if bad else 'all as they should be'); sys.exit(bad)
