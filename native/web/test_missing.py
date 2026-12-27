"""The code of the page against the second program of ../join on made-up watersheds, which have what
Chintamani has not: days without rain data, fortnights without evapotranspiration, land without data
and years without land. Usage: test_missing.py SITE [CASES]. Needs numpy and node."""
import pathlib, shlex, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
import numpy as np
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent/'join'))
from random_cases import make, one

def holes(seed):
    """How often a case has each kind of missing data."""
    with tempfile.TemporaryDirectory() as t:
        d = pathlib.Path(t); make(d, seed); rd = lambda n, t='<i4': np.fromfile(d/f'{n}.bin', t)
        st = rd('unit_start'); kind = rd('unit_kind').reshape(-1, 3)[:, 0]; area = rd('unit_area', '<i8').reshape(-1, 9)
        f = len(rd('et_fortnight'))//(len(st) - 1); rain = rd('rain_day').reshape(len(st) - 1, -1)[:, 5:5 + 14*f]
        gap = whole = 0
        for a, b in zip(st, st[1:]): whole += int((area[a:b].sum(0) == 0).sum()); gap += int((area[a:b][kind[a:b] == 0].sum(0) > 0).sum())
        return int((rain < 0).sum()), int((rd('et_fortnight') < 0).sum()), gap, whole

if __name__ == '__main__':
    site = pathlib.Path(sys.argv[1]).resolve(); n = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    with tempfile.TemporaryDirectory() as t, ProcessPoolExecutor(3) as pool:
        run = pathlib.Path(t)/'run'; run.write_text(f'#!/bin/sh\nexec node {shlex.quote(str(here/"run.mjs"))} {shlex.quote(str(site))} "$@"\n'); run.chmod(0o755)
        Z, figures, missing, bad = map(sum, zip(*pool.map(one, [(str(run), s) for s in range(n)])))
        rain, et, gap, whole = map(sum, zip(*pool.map(holes, range(n))))
    print(f'{n} random inputs, {Z} watersheds, {figures} figures, {missing} of them missing, {bad} differ')
    print(f'in the inputs: {rain} days without rain data, {et} fortnights without evapotranspiration, {gap} years of a watershed with land without data, {whole} without any land')
    sys.exit(bool(bad) or not min(rain, et, gap, whole))
