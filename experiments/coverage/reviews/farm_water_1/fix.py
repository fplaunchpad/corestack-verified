#!/usr/bin/env python3
"""Puts the tested fixes into a copy: fix.py COPY_OF_NATIVE. Examples for what no test sees, and a pipe that is closed as a failure like others."""
import pathlib, sys
d = pathlib.Path(sys.argv[1]) / 'farm_water'; p = d / 'examples.py'; t = p.read_text(); at = '\ndef check(run):'; assert t.count(at) == 1
p.write_text(t.replace(at, r'''
put('a half of a unit of the year goes up', correct(0, 2019, 25, *alone(6, 0)), fixed(alone(6, 5), 140, 1, alone(6, 45 * 10 ** 9), 31 * 45 * 10 ** 9)); put('a year without water is 0', correct(0, 2019, 0, *alone(6, 0)), fixed(alone(6, 0), 0, 1, alone(6, 0), 0))
maps('10^8 pixels are said, and one is there', [0, 0, 1, 1, 10 ** 8, 1, 10 ** 8, 5], 22)
for k in (4, 98, 99):
    for j in (0, 1): maps(f'the shape of map {k + 1} of 100, {j}', [0, 0, 100, 1, 1] + [2 if i == 2 * k + j else 1 for i in range(200)] + [5] * 100, 22)
put('1000 years in section 6', types(1, 0, *[a] * 1000), [0, 2, 1000, 1000, 100, 6000, *none(1000)])
''' + at))
p = d / 'run.ml'; t = p.read_text(); at = "let () =\n  try Sys.with_async_exns"; assert t.count(at) == 1
p.write_text(t.replace(at, "let () =\n  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n  try Sys.with_async_exns"))
