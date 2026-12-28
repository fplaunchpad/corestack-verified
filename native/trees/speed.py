#!/usr/bin/env python3
"""Time and memory of the built program on made-up maps of 5,000 by 5,000 pixels of 10 m. Needs numpy.

    ../../.tools/venv/bin/python native/trees/speed.py [SIDE]
"""
import pathlib, resource, subprocess, sys, tempfile, time
import numpy as np
RUN = pathlib.Path(__file__).resolve().parents[1] / 'build/trees_proof/trees'
n = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
rng = np.random.default_rng(1)
# Blocks of 20 by 20 pixels, and single pixels strewn over them.
blocks = np.repeat(np.repeat(rng.choice([6, 8, 12, 13, 7], (n // 20 + 1, n // 20 + 1)), 20, 0), 20, 1)[:n, :n]
def classes(): return np.where(rng.random((n, n)) < .05, rng.choice([6, 8, 12, 13, 0], (n, n)), blocks).astype('<i4')
years = [classes() for _ in range(3)]; trees = np.isin(years[0], (6, 13)).astype('<i4'); trees[years[0] == 0] = -1_000_000
ground = np.tile(np.array([9_730, 9_940, 967_000], '<i8'), n).tobytes()
def run(name, entry, args, maps, on_ground=False):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        with open(t / 'in', 'wb') as f:
            f.write(np.array([entry, n, n, *args], '<i8').tobytes()); f.write(ground if on_ground else b'')
            for m in maps: f.write(m.tobytes())
        start = time.time(); p = subprocess.Popen([RUN, t / 'in', t / 'out'], stdout=subprocess.PIPE); said = p.stdout.read(); _, code, used = __import__('os').wait4(p.pid, 0)
        print(f'{entry} {name}: {time.time() - start:.1f} s, {used.ru_maxrss / (1e9 if sys.platform == "darwin" else 1e6):.1f} GB, {said.decode().strip()}, ends with {code}', flush=True)
run('patches', 217, (8, 1, 1, 10**8, 0), [trees], True)
run('ring of 50 m', 207, (8, 1, 1, 10**8, 50_000), [trees], True)
run('trees among shrubs, 100 m', 209, (0, 1, 1, 0, 100_000), years[:1], True)
run('trees in most years', 206, (0, 0, 0, 0, 0), years)
run('from 10 m to 25 m, class', 216, (1, 0, 0, 0, 0), years[:1])
run('from 10 m to 25 m, tree', 216, (0, 0, 0, 0, 0), years[:1])
