"""Runs the program on made-up maps and compares it with ../join/second.py, which takes the area of each
class, soil code and slope bin. Those are added up here from the same pixels, and area_sown.py works out the area sown. The maps have what Chintamani
has not: pixels without data, years without land, every class and soil code, single rows and columns, and 8 to 16 maps, so
seasons to 2032. The examples of ../source/AREA_SOWN.md are run too.
Usage: random_cases.py RUN [CASES]. Needs numpy."""
import json, pathlib, subprocess, sys, tempfile; sys.dont_write_bytecode = True
from concurrent.futures import ProcessPoolExecutor
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'join'))
import random_cases as base, area_sown
from second import GRP, R, balance, binof, cover, crops, drought, scs, ys
SOILS = [0, 1, 2, 3, 4, 11, 12, 13, 14]

def write(d, name, windows, years):
    (d/f'{name}.json').write_text(json.dumps({'x': 0, 'y': 0, 'dx': 1, 'dy': 1, 'w': 1, 'h': 1, 'years': list(range(2017, 2017 + years)), 'windows': windows}, separators=(',', ':')))

def pixels(d, seed, Z, years):
    """Writes the maps, and returns for each watershed its land, (class, soil, bin) to an area for each year, and what area_sown.py says of
    its seasons."""
    g = np.random.default_rng(seed + 10**6); lands = []; seasons = []; windows = []; at = 0
    with open(d/'px.bin', 'wb') as f, open(d/'layers.bin', 'wb') as f2:
        for z in range(Z):
            h, w = (int(v) for v in g.integers(1, 13, 2)); ground = g.integers(1, 2 * 10**9 if g.random() < .2 else 10**7, h)
            kinds = g.integers(1, 14, int(g.integers(1, 6))); few = g.choice(SOILS, 2), g.integers(0, 50, 3)
            inside = g.random((h, w)) < g.choice([.3, .8, 1]); soil, slope = g.choice(few[0], (h, w)), g.choice(few[1], (h, w)); land = {}; maps = []
            clean = z % 2 == 0
            for j in range(years):
                v = g.choice(kinds, (h, w)); v = np.where((g.random((h, w)) < .1) & (not clean and g.random() < .4), g.choice([0, 14, 77, 255], (h, w)), v)
                here = inside & (g.random() > .05); f.write(np.where(here, v, 254).astype(np.uint8).tobytes())
                maps.append({(int(r), int(c)): int(v[r, c]) for r, c in zip(*np.nonzero(here))})
                for r, c in zip(*np.nonzero(here)):
                    k = int(v[r, c]) if 1 <= v[r, c] <= 13 else 0
                    land.setdefault((k, int(soil[r, c]), int(slope[r, c])), [0]*years)[j] += int(ground[r])
            f2.write(soil.astype(np.uint8).tobytes()); f2.write(slope.astype(np.uint8).tobytes())
            windows.append({'uid': f'{z:03}', 'row': 0, 'col': 0, 'width': w, 'at': at, 'ground': ground.tolist()}); at += years*h*w; lands.append(land); seasons.append(area_sown.seasons(maps, lambda p: int(ground[p[0]])))
    (d/'manifest.json').write_text(json.dumps({'watersheds': [w['uid'] for w in windows]}))
    windows = [windows[i] for i in g.permutation(len(windows))]
    write(d, 'px', windows, years)
    return lands, seasons

def built(run):
    """The seasons of [run] for the maps of an example: each pixel is a row of its own."""
    def answer(maps, size):
        places = sorted(maps[0]); years = len(maps)
        with tempfile.TemporaryDirectory() as t:
            d = pathlib.Path(t); (d/'manifest.json').write_text(json.dumps({'watersheds': ['a']}))
            for name, per in (('week_rain', 52), ('week_normal', 52), ('spi', 22), ('spi_known', 22), ('vci', 22), ('mai', 22), ('onset_week', 1)): np.ones(years * per, '<i4').tofile(d/f'{name}.bin')
            (d/'px.bin').write_bytes(bytes(m[p] for m in maps for p in places)); write(d, 'px', [{'uid': 'a', 'row': 0, 'col': 0, 'width': 1, 'at': 0, 'ground': [size(p) for p in places]}], years)
            subprocess.run([run, d/'px', '-', d, '1', d/'out.json'], check=True, stdout=subprocess.DEVNULL); return json.loads((d/'out.json').read_text())['a']['compared']
    return answer

def one(job):
    run, seed = job; years = 8 + seed % 9; figures = bad = missing = missing_pixel = compared = 0
    with tempfile.TemporaryDirectory() as t:
        d = pathlib.Path(t); base.make(d, seed, years)
        rd = lambda n, t='<i4': np.fromfile(d/f'{n}.bin', t)
        Z = len(rd('unit_start')) - 1; lands, seasons = pixels(d, seed, Z, years); sb = rd('slope_bin').reshape(-1, 2)
        rain = rd('rain_day').reshape(Z, -1).tolist(); et = rd('et_fortnight').reshape(Z, -1).tolist()
        W = [rd(k).reshape(years, -1, Z) for k in ('week_rain', 'week_normal', 'spi', 'spi_known', 'vci', 'mai', 'onset_week')]
        subprocess.run([run, d/'px', d/'layers', d, '1', d/'out.json'], check=True, stdout=subprocess.DEVNULL); out = list(json.loads((d/'out.json').read_text()).values())
    assert len(out) == Z
    def same(a, b):
        nonlocal figures, bad, missing
        a = list(a); b = list(b); assert len(a) == len(b); figures += len(a); bad += sum(x != y for x, y in zip(a, b)); missing += sum(x == -1 for x in b)
    for z in range(Z):
        P = rain[z]; m = 14*len(et[z]); o = out[z]; assert o['ok'] and o['on']['ok'] and o['off']['ok'], (seed, z); sums = {}
        land = [[(cover(c, s), GRP[g], binof(int(sb[b, 0])), x) for (c, g, b), x in lands[z].items() if c] for s in range(3)]
        def runoff(d, flows):
            five = P[d-5:d]
            if min(P[d-5:d+1]) < 0: return -1
            w = 0 if sum(five) <= 35000 else 1 if sum(five) <= 52500 else 2; y, s = ys(d); p = P[d]; key = (y, s, w, p, flows)
            if key not in sums:
                T = sum(x[y] for *_, x in land[s])
                sums[key] = sum(((p if flows else 0) if c == 'water' else scs(p, R(c, g, b)[w]))*x[y] for c, g, b, x in land[s] if x[y])//T if T else -1
            return sums[key]
        areas = [[sum(x[j] for (k, _, _), x in lands[z].items() if k == g) for g in [*range(1, 14), 0]] for j in range(years)]
        for name, flows in (('on', True), ('off', False)):
            q = [runoff(d, flows) for d in range(5, 5 + m)]
            same(o[name]['daily'], q); same(sum(o[name]['balance'], []), balance(P[5:5+m], q, et[z])); same(o[name]['no_data'], [x[13] for x in areas])
        same(sum(o['crops'], []), crops(areas)); V = [w[:, :, z].tolist() for w in W]; assert len(o['drought']) == years
        for j in range(years):
            g = o['drought'][j]; same([g['onset'], g['spell']] + g['labels'] + g['windows'], sum(drought(areas, j, V, seasons[z][j][:2]), [])); same(o['compared'][j], seasons[z][j])
            missing_pixel += seasons[z][j][2] < seasons[z][j][3]; compared += 0 < seasons[z][j][2] < seasons[z][j][3]
    return Z, figures, missing, bad, missing_pixel, compared
if __name__ == '__main__':
    run = str(pathlib.Path(sys.argv[1]).resolve()); n = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    print('the built program: ', end=''); wrong = area_sown.examples(built(run))
    with ProcessPoolExecutor(2) as pool: Z, figures, missing, bad, part, some = map(sum, zip(*pool.map(one, [(run, s) for s in range(n)])))
    print(f'{n} random inputs, {Z} watersheds, {figures} figures, {missing} of them missing, {bad} differ. '
          f'{part} seasons have less common land than land, and {some} of these have some'); sys.exit(bad + wrong > 0)
