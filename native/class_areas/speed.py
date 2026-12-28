#!/usr/bin/env python3
"""Time and memory of the runner on 20 made-up maps of 5000 by 5000 pixels with 10,000 watersheds. Needs numpy.

The table is entry 118 with all 20 years wanted: 121 figures. The file of 2.1 GB is deleted at the end.
"""
import pathlib, subprocess, tempfile
import numpy as np

OUT = pathlib.Path(__file__).resolve().parents[1] / 'build/class_areas_proof'
SIDE, MAPS = 5000, 20
rng = np.random.default_rng(1)
with tempfile.TemporaryDirectory(dir=OUT) as t:
    t = pathlib.Path(t); r = np.arange(SIDE)[:, None]; c = np.arange(SIDE)[None, :]
    with open(t / 'pixels', 'wb') as f:
        ids = r // 50 * 100 + c // 50 + 1; ids[(r + c) % 50 == 0] = 0; ids.astype('<i4').tofile(f)
        for _ in range(MAPS):
            m = np.kron(rng.integers(1, 12, (SIDE // 5, SIDE // 5)), np.ones((5, 5), int)); n = rng.random((SIDE, SIDE))
            m[n > .99] = -1_000_000; m.astype('<i4').tofile(f)
    areas = [1_000_000 - i for i in range(SIDE)]
    for name, table in ('entry 118', [118, 2036, MAPS, *range(2017, 2037)]), ('entry 338', [338, MAPS, 1, 8, 11]):
        (t / 'header').write_text(' '.join(map(str, table + [10_000, SIDE, SIDE, MAPS] + areas)))
        p = subprocess.run(['/usr/bin/time', '-l', OUT / 'run', '-b', t / 'header', t / 'pixels'], capture_output=True, text=True)
        w = p.stderr.split()
        print(f"{name}: {w[0]} s, {int(w[w.index('maximum') - 1]) / 1e9:.1f} GB, {len(p.stdout.splitlines())} lines")
