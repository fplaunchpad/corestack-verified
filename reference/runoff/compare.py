"""Compare the implementations with the definition in Runoff.lean.

Usage: python compare.py BACKEND_GIT WORKDIR [--gee KEY.json]"""
import collections, json, pathlib, random, subprocess, sys
from fractions import Fraction
import numpy as np
import source

LEAN = ['lean', '+leanprover/lean4:v4.32.2', '--run', str(pathlib.Path(__file__).with_name('Runoff.lean'))]

def definition(cases, work):
    f = pathlib.Path(work)/'cases.txt'
    f.write_text(''.join(' '.join('%d/%d' % Fraction(v).as_integer_ratio() for v in c)+'\n' for c in cases))
    out = subprocess.run([*LEAN, str(f)], capture_output=True, text=True, check=True).stdout.split('\n')
    vals = [float(Fraction(l)) for l in out if '/' in l and 'axioms' not in l]
    assert len(vals) == len(cases)
    return vals

def inputs(n, seed=1):
    rng = random.Random(seed)
    for _ in range(n):
        cn = sorted(rng.uniform(30, 100) for _ in range(3))
        s = [25400/c-254 for c in cn]
        P5 = rng.choice([0., 35., 35.000001, 52.5, 52.500001, rng.uniform(0, 35), rng.uniform(35, 52.5), rng.uniform(52.5, 300)])
        P = rng.choice([0., s[0]/5, s[1]/5, s[2]/5, rng.uniform(0, 20), rng.uniform(0, 100), rng.uniform(0, 400)])
        yield (P, P5, *s)

def band(P5): return 'dry' if P5 <= 35 else 'average' if P5 <= 52.5 else 'very wet'

def on_earth_engine(key, ex, daily, chain):
    import ee
    info = json.load(open(key))
    ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
    img = lambda **kw: {k: ee.Image.constant(float(v)) for k, v in kw.items()}
    ev = lambda e, **kw: ee.Image(0).expression(e, kw)
    out = []
    for P, P5, s1, s2, s3 in daily:
        b = img(P=P, P5=P5, sr1=s1, sr2=s2, sr3=s3)
        m = {f'm{i}': ev(ex['m'], sr=b[f'sr{i}'], p=b['P5']) for i in (1, 2, 3)}
        out.append(ev(ex['runoff'], **b, **m).toDouble().unmask(-9999).rename(f'v{len(out)}'))
    for soil, lulc, slope in chain:
        cn2 = ee.Image.cat([ee.Image.constant(soil).rename('soil'), ee.Image.constant(lulc).rename('lulc')]).expression(ex['CN2'])
        cn3 = ev(ex['CN3'], CN2=cn2)
        cn2a = ev(ex['CN2a'], p1=cn3.subtract(cn2).divide(3), p2=ev(ex['p2'], slope=ee.Image.constant(slope)), CN2=cn2)
        for s in (ev(ex['sr1'], CN1a=ev(ex['CN1a'], CN2a=cn2a)), ev(ex['sr2'], CN2a=cn2a), ev(ex['sr3'], CN3a=ev(ex['CN3a'], CN2a=cn2a))):
            out.append(s.toDouble().unmask(-9999).rename(f'v{len(out)}'))
    r = ee.Image.cat(out).reduceRegion(ee.Reducer.first(), ee.Geometry.Point([78.1, 13.4]), 30).getInfo()
    v = [r[f'v{i}'] for i in range(len(out))]
    k = len(daily)
    return v[:k], [tuple(v[k+3*i:k+3*i+3]) for i in range(len(chain))]

def main():
    repo, work = sys.argv[1:3]
    ex = source.gee_expressions(repo); gee = source.gee_local(ex); gpu = source.gpu_function(repo); chain = source.chain_local(ex)
    cases = list(inputs(20000)); want = definition(cases, work)
    got = gpu(*(np.array(c, dtype=float) for c in zip(*cases)))
    print('GPU code against Lean: %d cases, largest difference %.2g mm' % (len(cases), max(abs(got-want))))
    rows = collections.defaultdict(list)
    for c, w in zip(cases, want): rows[band(c[1])].append((c, w, gee(*c)))
    for b in ('dry', 'average', 'very wet'):
        wet = [r for r in rows[b] if r[1] > 1]
        rel = sorted((g-w)/w for _, w, g in wet)
        print(f'Earth Engine formula, {b}: {len(wet)} cases with runoff above 1 mm, relative difference median {rel[len(rel)//2]:+.0%}, range {rel[0]:+.0%} to {rel[-1]:+.0%}')
    far = [(c[0], c[1], *c[2:4], v) for c, w, _ in rows['very wet'] for v in [gee(*c)] if c[0] >= c[3]/5 and gee(*c[:4], 1.0) != v]
    print('Very wet cases above the average threshold where changing S3 changes the Earth Engine formula (all are rounding at the threshold, see reachable.py):', len(far))
    print('\nCropland on group C, slope 0.03, rain 100 mm')
    s = chain(3, 4, 0.03); print('retentions %.1f %.1f %.1f mm' % s)
    trio = [(100., p, *s) for p in (0., 40., 80.)]
    for c, w in zip(trio, definition(trio, work)): print(f'  antecedent {c[1]:.0f} mm: definition {w:.1f}, Earth Engine formula {gee(*c):.1f}')
    print('Formula in isolation only. The pipeline cannot reach these, see reachable.py. Water, slope 0.03, retentions', ['%.1f' % v for v in chain(0, 0, 0.03)])
    w = chain(3, 0, 0.03)
    for P in (20., 60., 100., 200.): print(f'  rain {P:.0f} mm, dry: Earth Engine formula {gee(P, 0., *w):.1f} mm')
    if '--gee' in sys.argv:
        daily = [*trio, *((P, P5, *w) for P in (20., 60., 100., 200.) for P5 in (0., 40., 80.)), *cases[:25]]
        grid = [(s, l, 0.03) for s in range(5) for l in (0, 1, 4, 6)]
        a, b = on_earth_engine(sys.argv[sys.argv.index('--gee')+1], ex, daily, grid)
        # NaN from a square root of a negative number is reported as masked, -9999.
        loc = [gee(*c) for c in daily]
        d = [abs(x-y) for x, y in zip(a, loc)]
        e = [abs(x-y) for p, q in zip(b, (chain(*g) for g in grid)) for x, y in zip(p, q)]
        print(f'\nEarth Engine itself: {len(daily)} daily cases, largest difference from local evaluation {max(d):.2g} mm; {len(grid)} land cases, {max(e):.2g} mm')
        for c, x, y in zip(daily, a, loc):
            if not abs(x-y) < 1e-6: print('  differs', [round(v, 2) for v in c], 'server', x, 'local', y)
        for c, x in list(zip(daily, a))[:15]: print('  server', [round(v, 1) for v in c], '->', round(x, 2))
if __name__ == "__main__": main()
