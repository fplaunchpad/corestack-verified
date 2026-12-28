#!/usr/bin/env python3
"""Time and memory of the built program on made-up maps of 16,777,216 pixels, the most that are accepted. Needs numpy.

    ../../.tools/venv/bin/python -I native/judged/speed.py [PROGRAM]
"""
import os, pathlib, subprocess, sys, tempfile, time
import numpy as np
RUN = sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1] / 'build/judged_proof/judged'
P = 625_000_000
def run(name, h, w, hectares, whole, full):
    n = h * w; rng = np.random.default_rng(1)
    pick = lambda values: rng.choice(np.array(values, '<i4'), n)
    maps = [np.ones(n, '<i4') if full else pick([0, 1, 1, 1]), pick([-1, 0, 1]), pick([0, 1, 1]), pick([-1, 0, 0, 1]), pick([-1, 0, 0, 1]), rng.integers(-2, P + 1, n, dtype='<i4')]
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        with open(t / 'in', 'wb') as f:
            f.write(np.array([h, w, 2, hectares, whole] + [h, w] * 6, '<i8').tobytes())
            for m in maps: f.write(m.tobytes())
        start = time.time(); p = subprocess.Popen([RUN, t / 'in', t / 'out'], stdout=open(t / 'page', 'wb')); _, code, used = os.wait4(p.pid, 0)
        page = (t / 'page').read_bytes()
        print(f'{name}: {time.time() - start:.1f} s, {used.ru_maxrss / (1e9 if sys.platform == "darwin" else 1e6):.1f} GB, {page.count(b"cell ")} cells kept, ends with {code}', flush=True)
run('4096 by 4096, 10,000 ha', 4096, 4096, 10_000, 1, True)
run('4096 by 4096, 1 ha, parts missing', 4096, 4096, 1, 0, False)
run('4096 by 4096, 1 ha, all inside', 4096, 4096, 1, 1, True)
run('one row, 1 ha, all inside', 1, 2**24, 1, 0, True)
run('one column, 1 ha, all inside', 2**24, 1, 1, 0, True)
