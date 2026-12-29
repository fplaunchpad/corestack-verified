"""Compares the way from files to figures with other programs. Needs build.sh first, and the inputs of
native/build/india and native/build/inputs. Asks no server. Usage: test.py [MADE-UP INPUTS] [PROCESSES]

1. The 114 watersheds of Chintamani: every figure of the finished pipeline (native/build/chain.json), and the
   weekly drought classes and the sown land of the published layer.
2. Made-up input with holes, several parts, places outside the maps, missing data and other grids for soil and
   slope: which pixels, cells and bins, in fractions, and then the figures with native/join/second.py and native/whole/area_sown.py."""
import json, math, pathlib, subprocess, sys, tempfile, time; sys.dont_write_bytecode = True
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import numpy as np
native = pathlib.Path(__file__).resolve().parents[2]; built = native/'build/source_whole'; run = built/'run'; data = built/'data'
sys.path[:0] = [str(native/'join'), str(native/'whole'), str(pathlib.Path(__file__).resolve().parent)]
import area_sown, prepare
from second import GRP, R, balance, binof, cover, crops, drought, scs, ys
india, inputs = native/'build/india', native/'build/inputs'; YEARS = ','.join(map(str, range(2017, 2026)))

# {1 Chintamani}
def chintamani(workers):
    subprocess.run([sys.executable, prepare.__file__, data], check=True); bad = 0
    print(subprocess.run([run, 'figures', india, india/'watersheds.json', india/'layer.zip', YEARS, data/'sources.json', inputs,
        str(workers), data/'out.json'],
                         check=True, capture_output=True, text=True).stdout.strip())
    r = subprocess.run([sys.executable, native/'whole/compare.py', inputs, native/'build/chain.json', data/'out.json'],
        capture_output=True, text=True)
    print(r.stdout.strip(), r.stderr.strip()); bad += r.returncode != 0
    out = json.loads((data/'out.json').read_text()); uids = json.loads((inputs/'manifest.json').read_text())['watersheds']; assert list(out) == uids
    rd = lambda n: np.fromfile(inputs/f'{n}.bin', '<i4').reshape(9, -1,
        114) if n != 'published_labels' else np.fromfile(inputs/f'{n}.bin', '<i4').reshape(9, 114, -1)
    labels, sown = rd('published_labels'), rd('published_sown')[:, 0]; weeks = other = 0; off = {}; gaps = []
    for z, u in enumerate(uids):
        sown_ = [y[0]+y[2]+y[3] for y in out[u]['years']]; share = [800*k/sum(sown_[:8]) for k in sown_]
        for j, d in enumerate(out[u]['drought']):
            p = [int(v) for v in labels[j, z] if v >= 0]; mine = d['labels'][d['onset']:] if d['onset'] >= 0 else []
            n = min(len(p), len(mine)); weeks += n; differ = [(j+2017, a, b) for a,
                b in zip(mine, p) if a != b]; other += len(differ)
            for k in differ: off[k] = off.get(k, 0)+1
            gaps.append(abs(share[j]-sown[j, z]/100))
    print(f'published drought classes: {weeks} weeks, {other} differ', off)
    print(f'published sown land in percent of the usual: median gap {np.median(gaps):.2f} points, largest {max(gaps):.2f}')
    bad += int(other != 25 or max(gaps) > 5)
    return bad

# {1 The table and the soil map}
def table(path=native/'runoff/table.ml'):
    """All 7,272 retentions of runoff/table.ml against the curve numbers and the formula in join/second.py."""
    text = path.read_text().split('[:')[1].split(':]')[0]; have = [int(v) for v in text.split(';') if v.strip()]
    want = [v for c in ('trees', 'grass', 'shrub', 'bare', 'crops', 'built') for g in range(4) for b in range(101)
            for v in (R(c, g, b) if c != 'grass' else [None]*3)]
    differ = sum(a != b for a, b in zip(have, want, strict=True) if b is not None)
    print(f'table: {sum(b is not None for b in want)} of {len(have)} retentions compared, {differ} differ'); return differ
def no_soil():
    """A cell of the soil map without a code has to stay one, and then there is no runoff: prepare.py on a map with one such cell."""
    keep = prepare.raw
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); prepare.raw = t; (t/'soil-7-9.json').write_text(json.dumps(dict(b=[[2, -128], [0, 3]])))
        prepare.table('soil', prepare.SOIL, t); prepare.raw = keep; got = np.fromfile(t/'soil.bin', '<i4').tolist()
    print('a soil cell without a code:', got); return got != [2, -1, 0, 3]

# {1 Made-up input}
def number(g, v):
    """The same number as a float or as a fraction."""
    v = F(v); assert F(float(v)) == v; return float(v) if g.random() < .5 else f'{v.numerator*3}/{v.denominator*3}'
def inside(outline, x, y):
    """The centre moved a little to the east, and very much less to the north, is on no edge and level with no corner.
    It is in a part when an odd number of its edges lie west of it."""
    e = F(1, 2**60); x += e; y += e*e
    def part(p):
        odd = False
        for r in p:
            for (ax, ay), (bx, by) in zip(r, r[1:]+r[:1]):
                if (ay < y) != (by < y): odd ^= ax+(y-ay)*(bx-ax)/(by-ay) < x
        return odd
    return any(map(part, outline))
def made(seed):
    g = np.random.default_rng(seed); pick = lambda *a: int(g.integers(*a)); step = lambda: F(pick(1, 65), 2**pick(4, 9))
    dx, dy = step(), step(); west, north = F(pick(-9000, 9000), 64), F(pick(-5000, 5000), 64); w, h = pick(2, 15), pick(2,
        15); years = pick(8, 17) if g.random() < .85 else pick(1, 8)
    fine = 2 if g.random() < .5 else 8
    within = g.random() < .75; over = 0 if within else 2      # most outlines stay on the maps
    def corner(a, b, s): cx, cy = pick(-over*s, (w+over)*s), pick(-over*s, (h+over)*s); return west+F(cx, s)*dx, north-F(cy, s)*dy
    def ring(): return [corner(0, 0, fine) for _ in range(pick(3, 8))]
    outline = [[ring() for _ in range(pick(1, 4))] for _ in range(pick(1, 4))]
    if not within and g.random() < .5: outline.append([[(west-dx, north+dy), (west+(w-1)*dx, north+dy), (west+(w-1)*dx, north-(h-1)*dy),
        (west-dx, north-(h-1)*dy)]])
    kinds = g.integers(1, 14, pick(1, 6)); holes = g.random() < (.1 if within else .4)
    shares = [g.dirichlet(np.ones(len(kinds))) for _ in range(years)]   # some years have less sown land than others
    maps = [np.where(g.random((h, w)) < (.1 if holes else 0), g.choice([0, 14, 77, 254, 255], (h, w)),
        g.choice(kinds, (h, w), p=shares[j])) for j in range(years)]
    def sheet(values, small):
        """A part of a grid that has all pixels of the window, or with [small] perhaps not."""
        sx, sy = step(), step(); row, col = pick(-50, 50), pick(-50, 50); m = 0 if small else 3
        x0 = west-m*dx-F(pick(0, 9), 8)*sx if not small else west+F(pick(0, 9), 8)*dx; y0 = north+m*dy+F(pick(0, 9),
            8)*sy if not small else north
        across = math.ceil((west+(w+m)*dx-x0)/sx)+1; down = math.ceil((y0-(north-(h+m)*dy))/sy)+1
        across, down = (min(across, 200), min(down, 200))
        return dict(x=x0-col*sx, y=y0+row*sy, sx=sx, sy=sy, row=row, col=col, across=across, down=down,
            cells=g.choice(values, (down, across)))
    small = g.random() < .15
    soil = sheet(g.choice([0, 1, 2, 3, 4, 11, 12, 13, 14] if g.random() < .95 else [5, 99, -1], 3),
        small); slope = sheet(g.integers(0, 3000 if g.random() < .8 else 9002, 6), small)
    first = -3 if g.random() < .9 else pick(-3, 3); cm2 = g.integers(1, 2*10**9 if g.random() < .2 else 10**7,
        h+6 if g.random() < .9 else h); f = pick(0, 26*years)
    n = lambda *v: [number(g, x) for x in v]
    def table(s): return dict(frame=n(s['x'], s['y'], s['sx'], s['sy']), row=s['row'], col=s['col'], across=s['across'],
        cells=s['cells'].tolist())
    q = (years, 22); normal = g.integers(1, 30000, (years, 52)); D = 5+14*f+pick(0, 12)
    weather = dict(rain=np.where(g.random(normal.shape) < .02, -1,
        normal*g.random(normal.shape)*g.choice([.5, 1, 2], (years, 1))).astype(int), normal=normal,
        spi=g.integers(-40000, 40000, q), spi_known=(g.random(q) < .8).astype(int),
        vci=np.where(g.random(q) < .1, -1, g.integers(0, 10001, q)),
        mai=np.where(g.random(q) < .1, -1, g.integers(0, 12000, q)), onset=g.integers(-1, 53, years))
    rain = np.where(g.random(D) < .004, -1, np.where(g.random(D) < .4, g.integers(0, 90000, D),
        0)); et = np.where(g.random(f) < .01, -1, g.integers(0, 70000, f))
    case = dict(name='a', outline=[[[n(*c) for c in r] for r in p] for p in outline],
        covers=[dict(year=2017+j, frame=n(west, north, dx, dy), across=w, down=h,
        bytes=m.ravel().tolist()) for j, m in enumerate(maps)], soil=table(soil), slope=table(slope), **BINS,
        ground=dict(frame=n(west, north, dx, dy), first=first, cm2=cm2.tolist()),
        climate=dict(name='a', rain=rain.tolist(), et=et.tolist(), weather={k: v.ravel().tolist() for k, v in weather.items()}))
    return case, (west, north, dx, dy, w, h, outline, maps, soil, slope, first, cm2, weather, rain.tolist(), et.tolist(), years)
BINS = prepare.bins()
def under(s, x, y):
    c, r = math.floor((x-s['x'])/s['sx'])-s['col'], math.floor((s['y']-y)/s['sy'])-s['row']
    return int(s['cells'][r, c]) if 0 <= r < s['down'] and 0 <= c < s['across'] else -1
def wanted(facts):
    """The answer by other means."""
    west, north, dx, dy, w, h, outline, maps, soil, slope, first, cm2, weather, P, et, years = facts
    corners = [c for p in outline for r in p for c in r]
    top = [r for r in range(-20, 40) if min(y for _,
        y in corners) < north-(r+F(1, 2))*dy+(F(1, 2**60)) and north-(r+F(1, 2))*dy < max(y for _, y in corners)]
    lack = [r for r in top if not 0 <= r-first < len(cm2)]
    if lack: return {'refused': 'no area'}, None
    land = {}; lacks = set(); count = beyond = 0; values = [{} for _ in range(years)]
    for r in top:
        for c in range(-20, 40):
            x, y = west+(c+F(1, 2))*dx, north-(r+F(1, 2))*dy
            if not inside(outline, x, y): continue
            count += 1; s, d = under(soil, x, y), under(slope, x,
                y); b = -1 if not 0 <= d <= 9000 else max(k for k in range(50) if BINS['starts'][k] <= d)
            lacks |= ({'soil'} if s not in GRP else set())|({'slope'} if b < 0 else set()); here = 0 <= r < h and 0 <= c < w; beyond += not here
            for j in range(years):
                v = int(maps[j][r, c]) if here else 255; values[j][r, c] = v; land.setdefault((v if 1 <= v <= 13 else 0, s, b),
                    [0]*years)[j] += int(cm2[r-first])
    areas = [[sum(x[j] for (k, _, _), x in land.items() if k == g) for g in [*range(1, 14),
        0]] for j in range(years)]; o = dict(no_data=[x[13] for x in areas]); f = len(et); m = 14*f
    o['ok'] = years >= 8
    if o['ok']:
        W = [weather[k].reshape(years, -1).tolist() for k in ('rain', 'normal', 'spi', 'spi_known', 'vci', 'mai', 'onset')]
        o['years'] = [[x[7], x[8], x[9], x[10], x[13],
            sum(x)] for x in areas]; o['crops'] = crops(areas); o['compared'] = area_sown.seasons(values, lambda p: int(cm2[p[0]-first]))
        o['drought'] = [sum(drought(areas, j, W, o['compared'][j][:2]), []) for j in range(years)]
    o['lacks'] = lacks
    if not lacks:
        parts = [[(cover(c, s), GRP[g], binof(BINS['middles'][b]), x) for (c, g, b),
            x in land.items() if c] for s in range(3)]; sums = {}
        def runoff(d, flows):
            five = P[d-5:d]
            if min(P[d-5:d+1]) < 0: return -1
            wet = 0 if sum(five) <= 35000 else 1 if sum(five) <= 52500 else 2; y, s = ys(d); key = (y, s, wet, P[d], flows)
            if key not in sums:
                T = sum(x[y] for *_, x in parts[s])
                sums[key] = sum(((P[d] if flows else 0) if c == 'water' else scs(P[d], R(c, g, b)[wet]))*x[y] for c, g, b,
                    x in parts[s] if x[y])//T if T else -1
            return sums[key]
        for name, flows in (('on', True), ('off', False)):
            q = [runoff(d, flows) for d in range(5, 5+m)]; o[name] = dict(daily=q, balance=balance(P[5:5+m], q, et))
    return o, (count, beyond)
def example(maps, size):
    """The seasons of the built program for the maps of an example of ../AREA_SOWN.md: each pixel is a row of one degree."""
    places = sorted(maps[0]); h = len(places); n = len(maps); per = lambda k: [1]*(k*n); frame = [10.0, 20.0, 1.0, 1.0]
    sheet = lambda v: dict(frame=[0.0, 40.0, 1.0, 1.0], row=0, col=0, across=40, cells=[[v]*40]*40)
    case = dict(name='a', outline=[[[[10.0, 20.0], [11.0, 20.0], [11.0, 20.0-h], [10.0, 20.0-h]]]], covers=[dict(year=2017+j, frame=frame, across=1, down=h, bytes=[m[p] for p in places])
        for j, m in enumerate(maps)], soil=sheet(2), slope=sheet(0), **BINS, ground=dict(frame=frame, first=0, cm2=[size(p) for p in places]), climate=dict(name='a', rain=[0]*5, et=[],
        weather=dict(rain=per(52), normal=per(52), spi=per(22), spi_known=per(22), vci=per(22), mai=per(22), onset=per(1))))
    with tempfile.TemporaryDirectory() as t:
        p = pathlib.Path(t)/'cases.json'; p.write_text(json.dumps([case])); o = json.loads(subprocess.run([run, 'cases', p], check=True, capture_output=True, text=True).stdout)
    return o['compared']
def one(seeds):
    made_ = [made(s) for s in seeds]; seen = {k: 0 for k in ('inputs', 'no area', 'no crops', 'no water', 'pixels',
        'beyond the map', 'figures', 'missing', 'seasons with less common land than land', *[f'weeks of class {c}' for c in range(4)], 'WRONG')}
    with tempfile.TemporaryDirectory() as t:
        p = pathlib.Path(t)/'cases.json'; p.write_text(json.dumps([c for c, _ in made_]))
        lines = subprocess.run([run, 'cases', p], check=True, capture_output=True, text=True).stdout.splitlines()
    assert len(lines) == len(seeds)
    def same(a, b, what):
        a, b = list(a), list(b); seen['figures'] += len(b); seen['missing'] += sum(x == -1 for x in b)
        if a != b: seen['WRONG'] += 1; print('WRONG', s, what, a[:8], b[:8])
    for s, (_, facts), line in zip(seeds, made_, lines):
        o, (w, n) = json.loads(line), wanted(facts); seen['inputs'] += 1
        if 'refused' in w or 'refused' in o:
            seen['no area'] += 1
            if 'refused' not in w or not o.get('refused', '').startswith('no area'): seen['WRONG'] += 1; print('WRONG', s,
                o.get('refused'), w.get('refused'))
            continue
        seen['pixels'] += n[0]; seen['beyond the map'] += n[1]; same([o['ok']], [w['ok']],
            'crops accepted'); seen['no crops'] += not w['ok']; same([o.get('why', '')], ['' if w['ok'] else 'weather'], 'reason')
        if w['ok'] and o['ok']:
            same(sum(o['years'], []), sum(w['years'], []), 'years'); same(sum(o['crops'], []), w['crops'], 'crops')
            same(sum(o['compared'], []), sum(w['compared'], []), 'area sown')
            for sown, usual, common, all_ in w['compared']: seen['seasons with less common land than land'] += 0 < common < all_
            for a, b in zip(o['drought'], w['drought'], strict=True):
                same([a['onset'], a['spell']]+a['labels']+a['windows'], b, 'drought')
                for k in b[2:27]: seen[f'weeks of class {k}'] += 1
        seen['no water'] += 'on' not in w
        for k in ('on', 'off'):
            same([o[k]['ok']], [k in w], k+' accepted')
            if k not in w: same([o[k]['why'].split(' ')[0] in w['lacks']], [True], 'reason')
            if k in w and o[k]['ok']: same(o[k]['daily'], w[k]['daily'], k); same(sum(o[k]['balance'], []), w[k]['balance'],
                k); same(o[k]['no_data'], w['no_data'], k)
    return seen

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 600; workers = int(sys.argv[2]) if len(sys.argv) > 2 else 3; t = time.time()
    print('../AREA_SOWN.md, the built program: ', end=''); bad = area_sown.examples(example)+table()+no_soil()+chintamani(workers); print(f'{time.time()-t:.0f} s'); t = time.time()
    with ProcessPoolExecutor(workers) as pool: parts = list(pool.map(one, [range(k, min(k+20, n)) for k in range(0, n, 20)]))
    seen = {k: sum(p[k] for p in parts) for k in parts[0]}; print('made-up input:',
        ', '.join(f'{v} {k}' for k, v in seen.items()), f'in {time.time()-t:.0f} s')
    if not all(seen[k] for k in seen if k != 'WRONG'): print('WRONG a kind of input does not occur'); bad += 1
    sys.exit(int(bad+seen['WRONG'] > 0))
