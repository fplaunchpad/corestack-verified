"""The project's own functions on Earth Engine, on made-up pixels in a row of cells, against rule.py."""
from made import *
import ast, random
sys.dont_write_bytecode = True
import rule as r
from rule import F, M, RED, NIR
begin(); rng = random.Random(5); part = lambda k: True   # all parts, as each takes its made-up numbers from the same row
worst = {}
def compare(name, got, want, unit=10**6, far=2):
    """answers of Earth Engine times `unit` against whole numbers; the largest distance is beyond the half that the rounding takes"""
    if isinstance(got, str): print(name, got); return
    bad = [(k, g, w) for k, (g, w) in enumerate(zip(got, want)) if (g is None) != (w is None) or (w is not None and abs(g * unit - w) > far)]
    print(f'{name}: {len(want)} cells, {sum(w is None for w in want)} masked, different {len(bad)} {bad[:3]}, largest distance {max([abs(g * unit - w) for g, w in zip(got, want) if g is not None and w is not None], default=0):.3f}')
def nested(path, names, where):
    """functions and constants from inside a function of a file, by their names, run in `where`"""
    tree = ast.parse((project.CODE / path).read_text()); found = {}
    for n in ast.walk(tree):
        if isinstance(n, ast.FunctionDef) and n.name in names: found[n.name] = n
        if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) and n.targets[0].id in names: found[n.targets[0].id] = n
    for k in names: exec(compile(ast.Module([found[k]], []), path, 'exec'), where)
    return where

if part('indices'):   # 33
    n = 150; b = {f'SR_B{k}': [rng.randint(7000, 45000) for _ in range(n)] for k in range(1, 8)}; b['ST_B10'] = [rng.randint(0, 65535) for _ in range(n)]
    for k, (x, y) in enumerate([(1, 1), (65455, 1), (1, 65455), (20000, 20000), (9000, 9001)]): b['SR_B5'][k], b['SR_B4'][k] = x, y
    project.module('computing/et_downscale/helper.py'); m = project.module('computing/et_downscale/aet.py')
    names = ['NDVI', 'SAVI', 'MSAVI', 'NDBI', 'NDWI', 'NDMI', 'NDIIB7', 'Albedo', 'LST']
    got = ask_row('33 on stored numbers', lambda: m.calc_landsat_indices(ee.Image.cat([row(v, k, 'Uint16') for k, v in b.items()])).select(names), n, names)
    pair = {'NDVI': (5, 4), 'NDBI': (6, 5), 'NDWI': (3, 5), 'NDMI': (5, 6), 'NDIIB7': (5, 7), 'SAVI': (5, 4), 'MSAVI': (5, 4)}
    for k, g in zip(names, got):
        if k in pair: w = [r.index({'SAVI': 'soil', 'MSAVI': 'modified'}.get(k, 'difference'), [], (b[f'SR_B{pair[k][0]}'][i],), (b[f'SR_B{pair[k][1]}'][i],), below='use')[0] for i in range(n)]
        elif k == 'Albedo': w = [r.mixture([], [(b[f'SR_B{j}'][i],) for j in range(1, 6)], [356, 130, 373, 85, 72], -18, 1016, below='use')[0] for i in range(n)]
        else: w = [r.nearest(10**6 * r.value(x, [('forth', *r.HEAT)])[0]) for x in b['ST_B10']]
        compare('33 ' + k, g, w)

if part('gpp'):   # 43
    project.module('computing/et_downscale/helper.py'); m = project.module('computing/et_downscale/gpp.py')
    c = [(rng.randint(7000, 45000), rng.randint(7000, 45000), 64, 0) for _ in range(60)] + [(20000, 9000, 1 << k, 0) for k in range(16)] + [(20000, 9000, 64, 1 << k) for k in range(12)]
    c += [(x, y, 64, 0) for x in (7272, 7273, 43636, 43637) for y in (7272, 7273, 43636, 43637)] + [(M, 9000, 64, 0), (20000, 9000, M, 0), (20000, 9000, 64, M)]; n = len(c)
    got = ask_row('43', lambda: m._landsat_ndvi(ee.Image.cat([row([x[j] for x in c], k, 'Uint16') for j, k in enumerate(['SR_B5', 'SR_B4', 'QA_PIXEL', 'QA_RADSAT'])])), n, ['NDVI'])
    line = [('forth', *r.SR)]; compare('43', got[0], [r.index('difference', [(q, 63, [0]), (s, 2072, [0])], (x, line, (0, 1, 1)), (y, line, (0, 1, 1)))[0] for x, y, q, s in c])

toa = [round(rng.uniform(0, .6), 4) for _ in range(12)]
if part('chastain'):   # 78, 79, 226, 80
    n = 70; bn = ['BLUE', 'GREEN', 'RED', 'NIR', 'SWIR1', 'SWIR2']
    x = [[rng.randint(0, 6000) for _ in range(n)] for _ in range(6)]; x[RED][0] = x[NIR][0] = 0; x[RED][1] = 5000; x[NIR][2] = 0
    qa = {'L': [0] * 20 + [1 << k for k in range(16)] + [8 + 16] * 4 + [M] * 2 + [0] * (n - 42), 'S': [0] * 20 + [1 << k for k in range(16)] + [3072] * 4 + [M] * 2 + [0] * (n - 42)}
    for f in ('computing/lulc/utils/cropping_frequency.py', 'computing/plantation/utils/harmonized_ndvi.py'):
        m = code(f, {}); short = f.split('/')[-1]
        for s, fn, sensor, bands, q, mask in (('L7', 'maskL7cloud', None, 'B1 B2 B3 B4 B5 B7', 'L', 16), ('L8', 'maskL8cloud', 'OLI', 'B2 B3 B4 B5 B6 B7', 'L', 16), ('S2', 'maskS2cloudTOA', 'MSI', 'B2 B3 B4 B8 B11 B12', 'S', 3072)):
            unit = 1 if s == 'S2' else 10**4
            def make():
                i = ee.Image.cat([row([v / unit for v in x[j]], k, 'Double') for j, k in enumerate(bands.split())] + [row(qa[q], 'QA60' if s == 'S2' else 'QA_PIXEL', 'Uint16')]); i = getattr(m, fn)(i)
                return m.addNDVI(ee.Image(m.harmonizationChastain(i, sensor, 'ETM')) if sensor else i)
            got = ask_row(f'{short} {s}', make, n, bn + ['NDVI'])
            line = lambda j: ([r.forth(1, 0, unit)] if unit > 1 else []) + ([r.to_etm(sensor, j)] if sensor else [])
            for j, k in enumerate(bn):
                if k in ('BLUE', 'NIR', 'RED'): compare(f'{short} {s} {k}', got[j], [M if r.clear([(qa[q][i], mask, [0])])[0] else r.nearest(10**6 * r.value(x[j][i], line(j))[0]) for i in range(n)], far=2 if unit > 1 else 400)
            compare(f'{short} {s} NDVI', got[6], [r.index('difference', [(qa[q][i], mask, [0])], (x[NIR][i], line(NIR)), (x[RED][i], line(RED)))[0] for i in range(n)])

if part('others'):   # 78, 80, 61
    n = 60; a = [rng.randint(0, 6000) for _ in range(n)]; b = [rng.randint(0, 6000) for _ in range(n)]; a[0] = b[0] = 0; q = [0] * 20 + [1 << k for k in range(16)] + [31, 32, 64] + [0] * (n - 39); s = [0] * (n - 12) + [1 << k for k in range(12)]
    m = code('computing/lulc/misc.py', {}); got = ask_row('78 mask_s2cloud', lambda: (lambda i: i.addBands(i.normalizedDifference(['B8', 'B4']).rename('NDVI')))(m.mask_s2cloud(ee.Image.cat([row(a, 'B8', 'Uint16'), row(b, 'B4', 'Uint16'), row(q, 'QA60', 'Uint16')]))), n, ['B8', 'NDVI'])
    t = lambda i: [(q[i], 3072, [0])]; ten = [r.forth(1, 0, 10**4)]
    compare('78 misc.py B8', got[0], [M if r.clear(t(i))[0] else a[i] * 100 for i in range(n)]); compare('80 misc.py NDVI', got[1], [r.index('difference', t(i), (a[i], ten), (b[i], ten))[0] for i in range(n)])
    for k in ('celery', 'geoadmin', 'geoadmin.models', 'geoadmin.utils', 'projects', 'projects.models', 'waterrejuvenation', 'waterrejuvenation.models', 'waterrejuvenation.utils', 'geoserver', 'django', 'django.utils', 'plantations'): project.stub(k)
    U = project.module('gee_computing/utils.py')
    W = nested('computing/water_rejuvenation/water_rejuventation.py', ['calculate_elevation'], {'ee': ee, 'LulcClass': type('L', (), dict(SINGLE_KHARIF=8, SINGLE_NON_KHARIF=9, DOUBLE_CROPPING=10, TRIPLE_ANNUAL_PERENNIAL=11)), 'SRTM_DIGITAL_ELEVATION': 'USGS/SRTMGL1_003'})
    a2 = [rng.randint(0, 6000) for _ in range(n)]; b2 = [rng.randint(0, 6000) for _ in range(n)]
    scene = lambda x, y, q, s: ee.Image.cat([row([v / 1e4 for v in x], 'B5'), row([v / 1e4 for v in y], 'B6'), row(q, 'QA_PIXEL', 'Uint16'), row(s, 'QA_RADSAT', 'Uint16')])
    got = ask_row('80 NDMI of a mean', lambda: W['calculate_elevation'](ee.ImageCollection([scene(a, b, q, s), scene(a2, b2, [0] * n, [0] * n)]).map(U.mask_landsat_clouds), 'USGS/SRTMGL1_003')[2], n, ['NDMI'])
    want = []
    for i in range(n):
        ok = not r.clear([(q[i], 31, [0]), (s[i], 65535, [0])])[0]; k = 1 + ok; want.append(r.index('difference', [], (a2[i] + ok * a[i], [r.forth(1, 0, 10**4 * k)]), (b2[i] + ok * b[i], [r.forth(1, 0, 10**4 * k)]))[0])
    compare('80 NDMI', got[0], want)
    T = nested('computing/drought/generate_layers.py', ['modis_ndvi_ndwi'], {'MODIS_TERRA_SURFACE_REFLECTANCE': 'MOD09', 'ee': Library({'MOD09': ee.ImageCollection([ee.Image.cat([row(v, f'sur_refl_b0{k}', 'Int16') for k, v in ((1, [-100, -1, 0, 0] + a[4:]), (2, [5, 5, 0, 5] + b[4:]), (4, [9, -9, 0, 0] + a2[4:]))])])})})
    got = ask_row('61', lambda: T['modis_ndvi_ndwi']().first().select(['NDVI', 'NDWI']), n, ['NDVI', 'NDWI']); R_, N_, G_ = [-100, -1, 0, 0] + a[4:], [5, 5, 0, 5] + b[4:], [9, -9, 0, 0] + a2[4:]
    compare('61 NDVI', got[0], [r.index('difference', [], (x,), (y,))[0] for x, y in zip(N_, R_)]); compare('61 NDWI', got[1], [r.index('difference', [], (x,), (y,))[0] for x, y in zip(G_, N_)])
    band = lambda v, k: row([x / 1e4 for x in v], k, 'Float')
    H = code('computing/misc/hls_interpolated_ndvi.py', {'L30': ee.ImageCollection([ee.Image.cat([band(a, 'B5'), band(b, 'B4'), band(a2, 'B3')]).set('system:time_start', 0)]), 'S30': ee.ImageCollection([ee.Image.cat([band(b2, 'B8'), band(b, 'B4'), band(a2, 'B3')]).set('system:time_start', 1)])}); H.HARMONIZED_LANDSAT_SENTINEL, H.NBAR_MSI = 'L30', 'S30'
    for j, nir in ((0, a), (1, b2)):
        got = ask_row(f'80 HLS {j}', lambda: ee.Image(H.get_hls_collection('1970-01-01', '1971-01-01', ee.Geometry.Point([77.1, 13.5]).buffer(1e5)).toList(2).get(j)).select(['NDVI', 'NDWI']), n, ['NDVI', 'NDWI'])
        compare(f'80 HLS {j} NDVI', got[0], [r.index('difference', [], (x,), (y,))[0] for x, y in zip(nir, b)]); compare(f'80 HLS {j} NDWI', got[1], [r.index('difference', [], (x,), (y,))[0] for x, y in zip(a2, nir)])

if part('hazards'):   # 174, 175
    n = 90; bn = ['BLUE', 'GREEN', 'RED', 'NIR', 'SWIR1', 'SWIR2']; x = [[rng.randint(7000, 30000) for _ in range(n)] for _ in range(6)]; qa = [0] * 40 + [1 << k for k in range(16)] + [24] + [M] + [64] * (n - 58)
    x[RED][:6] = [7200, 7270, 7280, 7340, 7345, 7350]
    for f in ('rainfall_sensitivity/rainfall', 'forestfire_sensitivity/forest_fire', 'high_wind_sensitivity/highwind', 'drought_sensitivity/drought'):
        path = f'computing/hazards/{f}_resistance_resilience.py'
        l8 = lambda t: ee.Image.cat([row(x[j], f'SR_B{j + 2}', 'Uint16') for j in range(6)] + [row(qa, 'QA_PIXEL', 'Uint16')]).set('system:time_start', t)
        l7 = lambda t: ee.Image.cat([row(x[j], k, 'Uint16') for j, k in enumerate(['SR_B1', 'SR_B2', 'SR_B3', 'SR_B4', 'SR_B5', 'SR_B7'])] + [row(qa, 'QA_PIXEL', 'Uint16')]).set('system:time_start', t)
        empty = ee.ImageCollection([]); t0 = 1593000000000; aoi = ee.Geometry.Point([77.1, 13.5]).buffer(1e5)
        w = {'ee': Library({'LANDSAT/LC08/C02/T1_L2': ee.ImageCollection([l8(1600000000000)]), 'LANDSAT/LC09/C02/T1_L2': empty, 'LANDSAT/LT05/C02/T1_L2': empty, 'LANDSAT/LE07/C02/T1_L2': ee.ImageCollection([l7(1700000000000)])}), 'aoi': aoi}
        nested(path, ['chastainBandNames', 'oliETMSlopes', 'oliETMIntercepts', 'prepL57', 'prepL89', 'getAnnualKNDVI'], w)
        kind = f.split('/')[1]; both = lambda: ee.Image.cat([ee.Image(w['prepL57'](l7(0))).select(['RED', 'NIR']).rename(['r7', 'n7']), ee.Image(w['prepL89'](l8(0))).rename(bn), w['getAnnualKNDVI'](2020).rename('k8'), w['getAnnualKNDVI'](2023).rename('k7')])
        got = ask_row('174, 175 ' + kind, both, n, ['r7', 'n7'] + bn + ['k8', 'k7'])
        line = [('forth', *r.SR)]; oli = lambda j: line + [('forth', r.SLOPE['OLI'][j], r.OFFSET['OLI'][j], 10**5)]; t = lambda i: [(qa[i], 24, [0])]; ok = lambda i, v: M if r.clear(t(i))[0] else r.nearest(v * 10**6)
        compare(kind + ' red of 7', got[0], [ok(i, r.value(x[RED][i], line)[0]) for i in range(n)])
        for j in range(6): compare(f'{kind} {bn[j]} of 8', got[2 + j], [ok(i, r.value(x[j][i], oli(j))[0]) for i in range(n)])
        for k, g, l in (('8', got[8], oli), ('7', got[9], lambda j: line)): compare(f'{kind} kNDVI of {k}', g, [r.index('kernel', t(i), (x[NIR][i], l(NIR)), (x[RED][i], l(RED)))[0] for i in range(n)])
print('requests', total())
