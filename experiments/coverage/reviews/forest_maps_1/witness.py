"""Inputs with a wrong result for the changes that were accepted: python3 -I witness.py BASE WORK RUNS"""
import pathlib, struct, subprocess, sys, os, resource, signal
sys.dont_write_bytecode = True
base, work, t = (pathlib.Path(p).resolve() for p in sys.argv[1:4]); sys.path.insert(0, str(base/'native/forest_maps')); from forms import *
exe = lambda k: str((base if k == 'base' else work/k)/'native/build/forest_maps_proof/forest_maps')
def go(k, word, f, **m):
    try: r = subprocess.run([exe(k), word, f, t/'o'], capture_output=True, timeout=120, **m); return r.returncode, r.stdout, r.stderr[:80]
    except subprocess.TimeoutExpired: return 'no end in 120 s'
n = 2300*2300; (t/'big').write_bytes(maps_file('metres', 2300, 2300, [], dx=25_000, dy=25_000) + b'\1\0\0\0'*5*n)
for k in ('base', 'C12', 'C15', 'X7'): print(k, go(k, 'maps', t/'big'), flush=True)
h, w = 1100, 1001; (t/'s').write_bytes(slope_file(h, w, [30_000]*h, [30_000]*h, []) + bytes(4*h*w))
for k in ('base', 'C13', 'C19'): print(k, go(k, 'slope', t/'s'), flush=True)
# Slopes: one that is not sure, and one a little below half a step.
(t/'u').write_bytes(struct.pack('<10q', *[2]*6, 973605, 973605, 926353, 926353) + struct.pack('<4i', 0, 131, 431352, 0))
def sl(k): go(k, 'slope', t/'u'); return list(struct.iter_unpack('<ib', (t/'o').read_bytes()))
for k in ('base', 'B17', 'B18', 'X5'): print(k, sl(k))
