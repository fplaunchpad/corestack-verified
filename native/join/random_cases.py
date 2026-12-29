"""Runs the proved program on made-up watersheds and compares it with second.py. They have what
Chintamani has not: missing rain, evapotranspiration and indices, land without data, years without
land, every class and soil code, and rains that set in early, late or not at all.
Usage: random_cases.py RUN [CASES]. Needs numpy."""
import json, pathlib, subprocess, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from second import GRP, R, balance, binof, cover, crops, drought, scs, ys

def make(d, seed, years=9):
    """Writes made-up input with this number of years."""
    g = np.random.default_rng(seed); Z = int(g.integers(2, 9)); n = g.integers(0, 40, Z); n[g.integers(Z)] = 0; st = np.r_[0, n.cumsum()]; U = int(st[-1])
    save = lambda k, a, t='<i4': np.asarray(a).astype(t).tofile(d/f'{k}.bin')
    kind = np.stack([g.integers(0, 14, U), g.choice([0, 1, 2, 3, 4, 11, 12, 13, 14], U), g.integers(0, 50, U)], 1)
    area = g.integers(0, 10**10, (U, years))*(g.random((U, years)) < .8); own = np.repeat(np.arange(Z), n)
    clear = g.random((Z, years)) < .8; clear[:Z//2] = True; area[(kind[:, 0] == 0)[:, None] & clear[own]] = 0
    area[(g.random((Z, years)) < .1)[own]] = 0
    f = int(g.integers(1, 26 * years + 1)); D = 5 + 14*f + int(g.integers(0, 12))
    save('unit_start', st); save('unit_kind', kind); save('unit_area', area, '<i8'); save('slope_bin', np.stack([g.integers(0, 520000, 50), np.zeros(50)], 1))
    save('rain_day', np.where(g.random((Z, D)) < .004, -1, np.where(g.random((Z, D)) < .4, g.integers(0, 90000, (Z, D)), 0)))
    save('et_fortnight', np.where(g.random((Z, f)) < .01, -1, g.integers(0, 70000, (Z, f))))
    N = g.integers(1, 30000, (years, 52, Z)); q = (years, 22, Z); save('week_normal', N)
    save('week_rain', np.where(g.random(N.shape) < .02, -1, (N*g.random(N.shape)*g.choice([.5, 1, 2], (years, 1, Z))).astype(int)))
    save('spi', g.integers(-40000, 40000, q)); save('spi_known', g.random(q) < .8); save('onset_week', g.integers(-1, 53, (years, Z)))
    save('vci', np.where(g.random(q) < .1, -1, g.integers(0, 10001, q))); save('mai', np.where(g.random(q) < .1, -1, g.integers(0, 12000, q)))

def one(job):
    run, seed = job; figures = bad = missing = 0
    with tempfile.TemporaryDirectory() as t:
        d = pathlib.Path(t); make(d, seed)
        subprocess.run([run, d, '1', '1', d/'out.json'], check=True, stdout=subprocess.DEVNULL); out = json.loads((d/'out.json').read_text())
        rd = lambda n, t='<i4': np.fromfile(d/f'{n}.bin', t)
        st = rd('unit_start'); Z = len(st) - 1; K = rd('unit_kind').reshape(-1, 3); A = rd('unit_area', '<i8').reshape(-1, 9); sb = rd('slope_bin').reshape(-1, 2)
        rain = rd('rain_day').reshape(Z, -1).tolist(); et = rd('et_fortnight').reshape(Z, -1).tolist()
        W = [rd(k).reshape(9, -1, Z) for k in ('week_rain', 'week_normal', 'spi', 'spi_known', 'vci', 'mai', 'onset_week')]
    assert len(out) == Z
    def same(a, b):
        nonlocal figures, bad, missing
        a = list(a); b = list(b); assert len(a) == len(b); figures += len(a); bad += sum(x != y for x, y in zip(a, b)); missing += sum(x == -1 for x in b)
    for z in range(Z):
        k, a = K[st[z]:st[z+1]], A[st[z]:st[z+1]]; P = rain[z]; m = 14*len(et[z]); o = out[z]; assert all(o['ok']); sums = {}
        land = [[(cover(int(c), s), GRP[int(g)], binof(int(sb[b, 0])), x) for (c, g, b), x in zip(k, a.tolist()) if c] for s in range(3)]
        def runoff(d, flows):
            five = P[d-5:d]
            if min(P[d-5:d+1]) < 0: return -1
            w = 0 if sum(five) <= 35000 else 1 if sum(five) <= 52500 else 2; y, s = ys(d); p = P[d]; key = (y, s, w, p, flows)
            if key not in sums:
                T = sum(x[y] for *_, x in land[s])
                sums[key] = sum(((p if flows else 0) if c == 'water' else scs(p, R(c, g, b)[w]))*x[y] for c, g, b, x in land[s] if x[y])//T if T else -1
            return sums[key]
        for i, flows in enumerate((True, False)):
            q = [runoff(d, flows) for d in range(5, 5 + m)]
            same(o['daily'][i], q); same(sum(o[('on', 'off')[i]], []), balance(P[5:5+m], q, et[z]))
        areas = [[int(a[k[:, 0] == g, j].sum()) for g in [*range(1, 14), 0]] for j in range(9)]
        same(o['no_data'], [x[13] for x in areas]); same(sum(o['crops'], []), crops(areas)); V = [w[:, :, z].tolist() for w in W]; assert len(o['drought']) == 9
        for j in range(9):
            g = o['drought'][j]; assert g['ok']; same([g['onset'], g['spell']] + g['labels'] + g['windows'], sum(drought(areas, j, V), []))
    return Z, figures, missing, bad
if __name__ == '__main__':
    run = str(pathlib.Path(sys.argv[1]).resolve()); n = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    with ProcessPoolExecutor(6) as pool: Z, figures, missing, bad = map(sum, zip(*pool.map(one, [(run, s) for s in range(n)])))
    print(f'{n} random inputs, {Z} watersheds, {figures} figures, {missing} of them missing, {bad} differ'); sys.exit(bad > 0)
