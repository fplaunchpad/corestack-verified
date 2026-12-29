from ask import *
import math, random, time, tempfile, subprocess, sys
RUN = sys.argv[1]; A = ['a', 'b', 'c']
def rough(n, seed, cx, cy, size):
    r = random.Random(seed); return [[[(round((cx + size * (1 + r.uniform(-.02, .02)) * math.cos(2 * math.pi * k / n)) * DEG), round((cy + size * (1 + r.uniform(-.02, .02)) * math.sin(2 * math.pi * k / n)) * DEG)) for k in range(n)]]]
for n, m in ((1000, 1000), (2000, 1000), (4000, 1000), (8000, 1000), (16000, 1000), (4000, 4000), (8000, 8000)):
    with tempfile.TemporaryDirectory() as t:
        i = t + '/in'; open(i, 'wb').write(question(3, 0, 0, asked=A, one=[(None, A, rough(n, 1, 78, 13.5, .2))], two=[(1, [], rough(m, 2, 78.15, 13.5, .06))])); s = time.time()
        try: subprocess.run([RUN, i, t + '/out'], timeout=100, capture_output=True); print(n, m, round(time.time() - s, 1), 's', open(t + '/out').read().split(), flush=True)
        except subprocess.TimeoutExpired: print(n, m, 'no answer in 100 s', flush=True)
