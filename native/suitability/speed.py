"""Time for maps where the nearest "yes" is far: python3 suitability/speed.py [COLUMNS ROWS]

One road pixel and one built-up pixel in a corner, and no drainage line at all."""
import pathlib, subprocess, sys
import numpy as np
from rule import *
build = pathlib.Path(__file__).parent.parent.resolve() / 'build/suitability'
w, h = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (1800, 1400)
full = lambda v, k=1: np.full((k * h, k * w), v, 'i4')
P = [6_000_000, 240_000, 30_000_000, 20_000_000, 64_000, 8_600, 120_000, 15_400, 63_000, 3_800, 150_000, 15_200, 8_500_000, 30_000, 1_800_000, 3_000]
roads = full(0); roads[-1, -1] = 1
years = full(8, 3); years[-1, -1] = 1
case = dict(inside=full(1), measured=[full(v) for v in P], codes=[full(v) for v in (2, 5, 4, 1)], roads=roads, streams=full(0),
            years=[years] * 3, areas=np.full(h, 8_700_000), small_areas=np.full(3 * h, 966_000), tables=TABLES, lines=LINES,
            weights=WEIGHTS, choices=dict(missing='best', unlisted='best', tie='lowest', total='refuse', scale='five', other='leave'), sites=[])
source, target = build / 'speed.in', build / 'speed.out'
with open(source, 'wb') as f: flat(case).tofile(f)
r = subprocess.run(['/usr/bin/time', '-l', str(build / 'run'), source, target], check=True, capture_output=True, text=True)
source.unlink(); target.unlink()
memory = next(int(l.split()[0]) for l in r.stderr.splitlines() if 'maximum resident' in l)
print(r.stdout.strip(), f'memory {memory / 1e9:.1f} GB')
