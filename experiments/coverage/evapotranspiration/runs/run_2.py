"""CoRE Stack's 30 m code on the stand-in, against rule_2.py. Prints the largest differences."""
import random
import sys
sys.dont_write_bytecode = True
import datetime as dt
import numpy as np
import rule_2 as Q
import stand_in as S

H, G, MA, RW, W, C = S.install('/Users/kc/corestack-verified/.tools/core-stack-backend')
M = Q.M
rng = random.Random(7)


def stack(prefix, rows, unit):
    """rows: one list of months for each pixel."""
    b = {}
    for k in range(len(rows[0])):
        v = [r[k] for r in rows]
        b[f'{prefix}_{k + 1:02d}'] = (np.array([0 if x == M else x / unit for x in v], float).astype(np.float32), np.array([x != M for x in v]))
    return S.Image(b)


def back(img, names, unit):
    c = [img.b[n] for n in names]
    return [[M if not m[i] else v[i] * unit for v, m in c] for i in range(S.SHAPE[0])]


def month(y, i): return dt.datetime(y + (6 + i) // 12, (6 + i) % 12 + 1, 1)   # i = 0 is July


def gpp_sources(y, ndvi, weather, kind):
    ls, gl = [], []
    for k in range(14):
        t = month(y, k - 1) if k else dt.datetime(y, 6, 1)
        s = (t - dt.datetime(1970, 1, 1)).total_seconds() * 1000
        nd = np.array([r[k] / 1e6 if r[k] != M else 0 for r in ndvi]); ok = np.array([r[k] != M for r in ndvi])
        red = 0.5 * (1 - np.abs(nd)) / 1; nir = np.where(nd >= 0, red * (1 + nd) / (1 - nd + 1e-300), red); red = np.where(nd >= 0, red, nir * (1 - nd) / (1 + nd + 1e-300))
        big = np.maximum(nir, red); nir, red = nir / big * .9, red / big * .9
        one = np.ones(S.SHAPE, bool)
        i = S.Image({'SR_B5': ((nir + .2) / .0000275, one), 'SR_B4': ((red + .2) / .0000275, one), 'QA_PIXEL': (np.where(ok, 64., 8.), one), 'QA_RADSAT': (np.zeros(S.SHAPE), one)})
        i.p['system:time_start'] = s + 5 * 864e5; ls.append(i)
        w = np.array([r[k] for r in weather], float)
        for d in (-1, 1):
            i = S.Image({'SWdown_f_tavg': (w[:, 0] / 1000 * (1 + .3 * d), one), 'Tair_f_inst': (np.where(True, w[:, 1] + d * (w[:, 1] - w[:, 2]), 0) / 1000, one),
                         'Qair_f_inst': (w[:, 3] / 1e8 * (1 + .1 * d), one), 'Psurf_f_inst': (w[:, 4] + 50. * d, one)})
            i.p['system:time_start'] = s + (10 + d) * 864e5; gl.append(i)
    lc = S.Image.of('LC_Type1', kind); lc.p['system:time_start'] = S.Date(f'{y}-01-01').millis().v
    S.DATA.update({G.LANDSAT_COLLECTION: ls, G.GLDAS_COLLECTION: gl, G.MCD12Q1_COL: [lc]})


def compare(n=300, years=6):
    S.SHAPE = (n,)
    kind = [rng.choice(list(range(1, 18)) + [255]) for _ in range(n)]
    gap = [rng.choice([0, .1, .4, .8]) for _ in range(n)]
    worst = {}
    asked = 0
    def look(name, project, rule):
        nonlocal asked
        for i, (p, q) in enumerate(zip(project, rule)):
            for a, b in zip(p, q):
                asked += 1
                assert (a == M) == (b == M), (name, i, p, q)
                if a != M: worst[name] = max(worst.get(name, 0), abs(a - b) / max(1, abs(b)) if name[-1] == '%' else abs(a - b))
    mais = []
    for y in range(2018, 2018 + years):
        some = lambda i, lo, hi: M if rng.random() < gap[i] else rng.randint(lo, hi)
        aet = [[some(i, 0, 9000) for _ in range(12)] for i in range(n)]
        pet = [[rng.choice([some(i, 500, 12000)] * 9 + [0]) for _ in range(12)] for i in range(n)]
        ndvi = [[some(i, -300000, 950000) for _ in range(14)] for i in range(n)]
        weather = []
        for i in range(n):
            r = []
            for _ in range(14):
                t = rng.randint(268000, 312000)
                r.append((rng.randint(50000, 320000), t, t - rng.randint(0, 15000), rng.randint(200000, 2200000), rng.randint(60000, 101000)))
            weather.append(r)
        gpp_sources(y, ndvi, weather, kind)
        g = G.build_gpp_stack(None, y, None)
        a, p = stack('ET', aet, 1000), stack('PET', pet, 1000)
        mai = H.interpolate_monthly_stack(MA.build_mai_image(a, p), 'MAI', None, y)
        wue = H.interpolate_monthly_stack(W.build_wue_image(g, a), 'WUE', None, y)
        rw = RW.build_rwdi_image(mai)
        rule = [Q.year(y, aet[i], pet[i], ndvi[i], weather[i], kind[i]) for i in range(n)]
        pre = lambda x: [f'{x}_{k:02d}' for k in range(1, 13)]
        look('gpp', back(g, pre('GPP'), 1e6), [r['gpp'] for r in rule])
        look('mai', back(mai, pre('MAI'), 1e6), [r['mai'] for r in rule])
        look('rwdi', back(rw, pre('RWDI'), 1e4), [r['rwdi'] for r in rule])
        look('wue, relative %', back(wue, pre('WUE'), 1e6), [r['wue'] for r in rule])
        for nm, st, u in (('GPP', g, 1e6), ('MAI', mai, 1e6), ('RWDI', rw, 1e4)):
            look('mean ' + nm, back(H.ee_annual_mean_band(st, nm), ['annual'], u), [[r[nm.lower() + '_mean']] for r in rule])
        look('total', back(H.ee_annual_total_band(a, 'ET', y), ['annual'], 1000), [[r['aet_total']] for r in rule])
        S.DATA[f'x/mai_t_{y}'] = H.finalize_export_image(mai, H.ee_annual_mean_band(mai, 'MAI'), None, {}, [])
        mais.append([r['mai'] for r in rule])
    cfg = C._normalise_cfg(dict(asset_root='x', asset_suffix='t', start_year=2018, end_year=2018 + years - 1))
    out = C.build_cwsi_image(cfg, None)
    got = [[M if v == -9999 else v * 1000 for v in out.b['b1'][0]], [M if v == -9999 else v * 1e6 for v in out.b['b2'][0]]]
    res = [Q.drought([m[i] for m in mais]) for i in range(n)]
    look('return period', [[x] for x in got[0]], [[r[0]] for r in res]); look('intensity', [[x] for x in got[1]], [[r[1]] for r in res])
    print(asked, 'figures; largest difference, in units of the rule:')
    for k, v in worst.items(): print(f'  {k}: {v:.3g}')
    print('pixels with a return period', sum(r[0] != M for r in res))


if __name__ == '__main__':
    compare()
