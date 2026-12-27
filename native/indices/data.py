"""The file that run.ml reads, and what it prints."""
import subprocess, numpy as np
from pathlib import Path
OUT = Path(__file__).resolve().parent.parent / 'build/indices'
i32 = lambda *a: np.array(a, '<i4').tobytes()
i64 = lambda *a: np.array(a, '<i8').tobytes()
def ints(a): return i32(len(a)) + np.asarray(a, '<i4').tobytes()
def images(m): return i32(len(m)) + b''.join(map(ints, m))
def write_record(f, r):
    f.write(i32(1, r['first_green'], r['green_pixels']))
    for k in ('ndvi', 'ndwi', 'clear'): f.write(images(r[k]))
    f.write(i32(r['first_water'], r['water_pixels']))
    for k in ('et', 'pet'): f.write(images(r[k]))
    f.write(i32(r['first_rain'], r['rain_cells'])); f.write(images(r['rain']))
def write_task(f, t, cut=0):
    f.write(i32(2, cut, t['year']))
    for k in ('crop', 'cells', 'g_low', 'g_high'): f.write(ints(t[k]))
    f.write(i32(t['cloudy_years'], t['least'], t['onset'])); f.write(i64(t['sown'], t['usual']))
PARTS = (('rain', 25), ('normal', 25), ('vci', 22), ('vci_open', 22), ('mai', 22), ('spi', 22), ('open', 22), ('labels', 25))
def answers(path, program=OUT / 'run'):
    out = []
    for l in subprocess.run([str(program), str(path)], capture_output=True, text=True, check=True).stdout.splitlines():
        v = list(map(int, l.split()))
        if v == [0]: out.append(None); continue
        assert v[0] == 1 and len(v) == 1 + sum(n for _, n in PARTS), l[:80]
        d = {}; i = 1
        for k, n in PARTS: d[k] = v[i:i + n]; i += n
        out.append(d)
    return out
