"""The file that run.ml reads, and what it prints."""
import json, math, subprocess
from pathlib import Path
import numpy as np
NATIVE = Path(__file__).resolve().parents[2]; OUT = NATIVE / 'build/source_season'
i32 = lambda *a: np.array(a, '<i4').tobytes()
i64 = lambda *a: np.array(a, '<i8').tobytes()
def ints(a): return i32(len(a)) + np.asarray(a, '<i4').tobytes()
def images(m): return i32(len(m)) + b''.join(map(ints, m))
def binary(x):
    """m and e with x = m * 2^e."""
    m, e = math.frexp(float(x)); m = int(m * 2**53); e -= 53
    while m and m % 2 == 0: m //= 2; e += 1
    assert math.ldexp(m, e) == x; return i64(m) + i32(e if m else 0)
def record(r):
    b = i32(1) + b''.join(i64(*divmod(int(v), 10**15)) for v in r['grid']) + i32(*r['images'],
        *r['rain_part']) + ints(r['cropland'])
    b += i32(r['first_green']) + b''.join(images(r[k]) for k in ('ndvi', 'ndwi', 'clear'))
    b += i32(r['first_water']) + images(r['et']) + images(r['pet']) + i32(r['first_rain']) + images(r['rain'])
    return b + i32(r['cloudy_years'], r['least'])
def task(t):
    """`outline`: parts, each of rings, each of corners (x, y). `seasons`: (year, onset). `maps`: (year, values), of the watershed `map_name`."""
    n = t['name'].encode(); b = i32(2, len(n)) + n + i32(len(t['outline']))
    for p in t['outline']:
        b += i32(len(p))
        for ring in p: b += i32(len(ring)) + b''.join(binary(v) for c in ring for v in c)
    b += i32(len(t['seasons'])) + b''.join(i32(y, o) for y, o in t['seasons'])
    m = t.get('map_name', t['name']).encode(); b += i32(len(m)) + m
    b += i32(t.get('width', 0), len(t.get('ground', []))) + i64(*t.get('ground', [])) + i32(len(t.get('maps', [])))
    for y, v in t.get('maps', []): b += i32(y, len(v)) + np.asarray(v, 'i1').tobytes()
    return b
def answers(path, program=OUT / 'run'):
    return [json.loads(l) for l in subprocess.run([str(program), str(path)], capture_output=True, text=True,
        check=True).stdout.splitlines()]
