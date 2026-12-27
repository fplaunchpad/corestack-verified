"""The file that run.ml reads, and what it prints."""
import json, math, subprocess
from pathlib import Path
import numpy as np
NATIVE = Path(__file__).resolve().parents[1]; OUT = NATIVE / 'build/cropland'
YEARS = range(2017, 2025)
i32 = lambda *a: np.array(a, '<i4').tobytes()
i64 = lambda *a: np.array(a, '<i8').tobytes()
def binary(x):
    """m and e with x = m * 2^e."""
    m, e = math.frexp(float(x)); m = int(m * 2**53); e -= 53
    while m and m % 2 == 0: m //= 2; e += 1
    assert math.ldexp(m, e) == x; return m, e if m else 0
def case(maps, frame, grid, images, years=YEARS):
    """`maps`: a 2D array of bytes a year. `frame`: left, top, width and height, as numbers of a file or as (m, e), for all maps or
    one for each. `grid`: west, north, half the width and height in 10^-15 m. `images`: first row and column, rows and columns."""
    frames = frame if isinstance(frame, list) else [frame] * len(maps); b = [i32(len(maps))]
    for y, m, f in zip(years, maps, frames):
        b += [i32(y)] + [i64(q[0]) + i32(q[1]) for q in (v if isinstance(v, tuple) else binary(v) for v in f)]
        if isinstance(m, tuple): b += [i32(m[1], m[0], len(m[2])),
            m[2]]                # rows, columns and bytes that need not fit
        else: b += [i32(m.shape[1], m.shape[0], m.size), m.astype('u1').tobytes()]
    return b''.join(b) + b''.join(i64(*divmod(int(v), 10**15)) for v in grid) + i32(*images)
def answers(path, program=OUT / 'run'):
    return [json.loads(l) for l in subprocess.run([str(program), str(path)], capture_output=True, text=True,
        check=True).stdout.splitlines()]
