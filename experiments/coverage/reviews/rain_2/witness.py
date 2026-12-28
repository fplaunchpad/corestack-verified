#!/usr/bin/env python3
"""For each accepted change an input on which the changed program is wrong: witness.py DIR, with DIR/base and DIR/wN built."""
import fractions, os, pathlib, subprocess, sys, tempfile
D = pathlib.Path(sys.argv[1]).resolve(); sys.path.insert(0, str(D / 'base/native/onset/rain')); sys.dont_write_bytecode = True
from files import *; from examples_base import *
only = [int(a) for a in sys.argv[2:]]; T = tempfile.TemporaryDirectory(dir=D); i, o = pathlib.Path(T.name, 'i'), pathlib.Path(T.name, 'o'); F = fractions.Fraction
def go(where, env=None):
    o.write_text('BEFORE'); r = subprocess.run([str(D / where / 'native/build/onset_rain/onset'), str(i), str(o)], capture_output=True, text=True, env=env)
    return r.returncode, o.read_text(), r.stderr.strip()[:60]
def see(n, name, numbers, env=None):
    if only and n not in only: return
    if not (D / f'w{n}/native/build/onset_rain/onset').exists(): return
    i.write_bytes(pack(numbers)); a, b = go('base', env), go(f'w{n}', env); short = lambda x: (x[0], x[1] if len(x[1]) < 90 else x[1][:60] + '...', x[2])
    print(n, 'DIFFERENT' if a != b else 'THE SAME', name, '| right', short(a), '| changed', short(b))
wet = [[15000] * 12] * 117; first = lambda v: [v] + [0] * 27; rect = lambda w, s, e, n: [[(w, s), (e, s), (e, n), (w, n)]]
unit_boxes = [[0, 0, 1, 1, 10], [1, 0, 2, 1, 20], [2, 0, 3, 1, 30]]; ones = dict(unit=60, table=unit_boxes, table_unit=1)
see(1, 'an onset of 9 years', onset(1989, 800, 5140, 1, 1, [4], [1], [wet] * 9, [[[500]] * 117] * 9))
see(2, 'OUT after a failure', regions(0, 0, 700, 700, [1] * 490_000, [(3, [[[(-7200, -3600), (7200, -3600), (7200, 3600), (-7200, 3600)]]])], []), dict(os.environ, OCAMLRUNPARAM='l=1000'))
see(3, 'a file of 90 MB', deviation([(1, first(81), [first(100)] * 3)] * 100_000))
see(21, 'a part of 600 columns with rain only in column 550', onset(1981, 800, 5140, 1, 600, [4] * 600, [1 if c == 550 else 0 for c in range(600)], [wet], [[[500] * 600] * 117]))
long = [(1, first(81 + k % 7), [first(1_999_993 - 2 * k)]) for k in range(20)]
see(22, 'a long number', deviation(long, ratios=1)); see(23, 'q', deviation(long, ratios=1))
see(24, 'a square with a corner in the middle of its south side', zone([rect(20, 0, 60, 60), [[(60, 0), (90, 0), (120, 0), (120, 60), (60, 60)]]], 1, **ones))
see(25, 'an outline a little south of the equator', zone([rect(10, -505, 20, -501)], 1, unit=1000, table=[[-1, -1, 1, 1, 7]], table_unit=1))
see(26, 'an outline south of the equator', zone([rect(10, -60, 20, -10)], 1, unit=60, table=[[-1, -1, 1, 1, 7]], table_unit=1))
see(27, 'a file of 112 MB', deviation([(1, first(81 if k < 50_000 else 0), [first(100)] * 4) for k in range(100_000)]))
see(29, 'seven numbers behind the last year', older([[0] * 365]) + [9] * 7)
see(30, 'three numbers behind the mainland', regions(ROW, COL, 1, 1, [1], [(4, cell(0, 0))], []) + [9] * 3)
see(31, '1.5 m of rain each day', onset(1981, 800, 5140, 1, 1, [4], [1], [wet], [[[1_500_000]] * 117]))
see(32, 'an outline of 21 islands', zone([rect(0, 0, 20, 60)] + [rect(60 + k, 0, 61 + k, 1) for k in range(20)] + [rect(90, 0, 120, 60)], 1, **ones))
