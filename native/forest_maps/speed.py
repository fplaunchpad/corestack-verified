#!/usr/bin/env python3
"""Measures the time and the memory of the programs on large maps: python3 -I speed.py PROGRAM [NAME]"""
import array, pathlib, random, struct, subprocess, sys, tempfile, time
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); from forms import *
binary = sys.argv[1]; only = sys.argv[2] if len(sys.argv) > 2 else ''; folder = pathlib.Path(tempfile.mkdtemp()); rng = random.Random(1)
def cells(n, share):  # n numbers, 1 but for a share of 0, from a block that is repeated
    block = array.array('i', (int(rng.random() >= share) for _ in range(99_991))); return (block.tobytes()*(n//99_991 + 1))[:4*n]
def maps(kind, h, w, share, **k): n = h*w; return maps_file(kind, h, w, [], **k) + cells(n, 0.1) + cells(n, 0) + cells(n, share) + cells(n, 2*share) + cells(n, 3*share)
P = dict(dx=25_000, dy=25_000, border=0); G = dict(x0=78*DEGREE, y0=135*DEGREE//10, dx=269_494_585_235, dy=269_494_585_235)
def slopes(h, w): return slope_file(h, w, [30_000]*h, [30_000]*h, []) + (array.array('i', (rng.randint(0, 9000) for _ in range(99_991))).tobytes()*(h*w//99_991 + 1))[:4*h*w]
CASES = {
 'maps, metres, 4096 by 4096': ('maps', lambda: maps('metres', 4096, 4096, 0.01, **P)), 'maps, few edges': ('maps', lambda: maps('metres', 4096, 4096, 3e-5, **P)), 'maps, no edge': ('maps', lambda: maps('metres', 4096, 4096, 0, **P)),
 'maps, 1,000,000 by 16': ('maps', lambda: maps('metres', 10**6, 16, 0.01, **P)), 'maps, 16 by 1,000,000': ('maps', lambda: maps('metres', 16, 10**6, 0.01, **P)), 'maps, degrees, 3400 by 3400 of 30 m': ('maps', lambda: maps('degrees', 3400, 3400, 0.01, **G)),
 'classes, 16,777,216': ('classes', lambda: struct.pack('<4q', 2**24, 2**24, 30, 0) + (array.array('i', (rng.randint(0, 10**6) for _ in range(99_991))).tobytes()*169)[:2**26] + b'\1\0\0\0'*2**24),
 'slope, 4096 by 4096': ('slope', lambda: slopes(4096, 4096))}
for name, (word, data) in CASES.items():
    if only not in name: continue
    a, b = folder/'in', folder/'out'; a.write_bytes(data()); start = time.time()
    r = subprocess.run(['/usr/bin/time', '-l', binary, word, a, b], capture_output=True, text=True); took = time.time() - start
    room = next((int(l.split()[0]) for l in r.stderr.splitlines() if 'maximum resident' in l), 0)
    print(f'{name}: {took:.1f} s, {room/1e9:.1f} GB, {" / ".join(r.stdout.splitlines())}', flush=True); a.unlink(); b.unlink(missing_ok=True)
