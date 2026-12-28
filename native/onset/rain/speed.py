#!/usr/bin/env python3
"""Measures the program on made-up files of real size, in seconds: speed.py PROGRAM"""
import math, os, resource, subprocess, sys, tempfile, time
import numpy as np
from files import *


def timed(name, data):
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as d:
        a = os.path.join(d, 'in'); data.tofile(a)
        t = time.time(); r = subprocess.run([sys.argv[1], a, os.path.join(d, 'out')]); t = time.time() - t
        need(r.returncode == 0, 'the program ends with', r.returncode)
        print(f'{name}: {t:.1f} s, input {data.nbytes / 1e6:.0f} MB, most memory of the runs so far {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1e9:.1f} GB', flush=True)


def circle(x, y, r, n, unit): return [[[(round((x + r * math.cos(2 * math.pi * k / n)) * unit), round((y + r * math.sin(2 * math.pi * k / n)) * unit)) for k in range(n)]]]


unit = 2 ** 50; side = 70   # 4,900 areas with 200 corners on 35 by 35 degrees, and a mainland with 50,000
areas = [(1 + (i + k) % 7, circle(65 + (k + 0.5) / 2, 38 - (i + 0.5) / 2, 0.27, 200, unit)) for i in range(side) for k in range(side)]
main = [circle(82, 21, 14, 50_000, unit)]
timed('700 x 700 cells, 4,900 areas over all of it', np.array(regions(240, 4900, 700, 700, [1] * 490_000, areas, main, unit), '<i8'))
timed('700 x 700 cells, 100 areas in one corner', np.array(regions(240, 4900, 700, 700, [1] * 490_000, [(1 + k % 7, circle(65 + k % 10 / 2, 37 - k // 10 / 2, 0.27, 200, unit)) for k in range(100)], main, unit), '<i8'))
timed('the zone, an outline of 50,000 corners', np.array(zone(circle(80, 24, 6, 50_000, unit), 1, unit), '<i8'))
timed('the zone, 200 parts with 500 corners each, which overlap', np.array(zone([circle(75 + k % 20 / 2, 20 + k // 20, 0.8, 500, unit)[0] for k in range(200)], 1, unit), '<i8'))
rng = np.random.default_rng(1); years, down, across = 45, 70, 70; n = down * across
head = onset(1980 + years, 740, 5140, down, across, [4] * n, [1] * n, [[[15000] * 12]], [[[0]]], years=years, shape=(years, 117, n, years, 117, 12))[:-13]
stations = np.where(rng.random((years, 117, 12)) < 0.6, 20000, 0); stations[:, 40:] = 20000
rain = np.where(rng.random((years, 117, n)) < 0.2, rng.integers(0, 2600, (years, 117, n)), 0); rain[:, 80:] *= 10
timed(f'the onset, {years} years of {n} cells', np.concatenate([np.array(head), stations.ravel(), rain.ravel()]).astype('<i8'))
c, p = 5000, 44
timed(f'the deviation, {c} cells and {p} past years, totals', np.concatenate([[4, 0, 0, 0, p, c, p + 1, 28], np.full(c, 7), rng.integers(0, 90000, c * (p + 1) * 28)]).astype('<i8'))
timed(f'the same, ratios', np.concatenate([[4, 1, 0, 0, p, c, p + 1, 28], np.full(c, 7), rng.integers(0, 90000, c * (p + 1) * 28)]).astype('<i8'))
