"""Runs behind faults.md for the 30 m pipeline: gaps that are filled more than once."""
import sys
sys.dont_write_bytecode = True
import numpy as np
import run_2 as T
import rule_2 as Q
S, H, G, MA, W, C, M = T.S, T.H, T.G, T.MA, T.W, T.C, T.M
S.SHAPE = (1,)
NAMES = 'Jun Jul Aug Sep Oct Nov Dec Jan Feb Mar Apr May Jun Jul'.split()
pre = lambda x: [f'{x}_{k:02d}' for k in range(1, 13)]
show = lambda v, u, d: ' '.join('   -' if x == M else f'{x / u:.{d}f}' for x in v)

y = 2020
weather = [(200000, 300000, 296000, 1500000, 93000)] * 14
ndvi = [300000, M, M, M, M, 700000, 650000, 500000, 400000, 300000, 300000, 300000, 300000, 300000]
aet = [3000] * 12
T.gpp_sources(y, [ndvi], [weather], [12])
g = G.build_gpp_stack(None, y, None)
wue = H.interpolate_monthly_stack(W.build_wue_image(g, T.stack('ET', [aet], 1000)), 'WUE', None, y)
print('1. NDVI is known in June and from November on, the weather is the same in all months')
print('   month ', ' '.join(f'{m:>4}' for m in NAMES[1:13]))
print('   NDVI  ', show(ndvi[1:13], 1e6, 2)); print('   GPP   ', show(T.back(g, pre('GPP'), 1e6)[0], 1e6, 2)); print('   WUE   ', show(T.back(wue, pre('WUE'), 1e6)[0], 1e6, 2))
r = Q.year(y, aet, aet, ndvi, weather, 12, again=0)
print('   rule, again = 0, GPP', show(r['gpp'], 1e6, 2))

print('2. AET has no data from July to October')
rows = {}
for y in (2020, 2021, 2022):
    gap = y == 2021
    a14 = [1500] + ([M] * 4 if gap else [3000, 3500, 3500, 3000]) + [2500, 2000, 1500, 1500, 1500, 1500, 1500, 1500, 1500]
    p = [5000, 4500, 4200, 4000, 3500, 3300, 3500, 4200, 5500, 6500, 6800, 6000]
    ims = [S.Image({k: v for k, v in [('ET_daily', T.stack('E', [[v]], 1000).b['E_01'])]}).set('month', i).set('calendar_month', 0).set('source_count', 1).set('is_placeholder', False)
           .set('system:time_start', S.Date.fromYMD(y, 6, 1).advance(i, 'month').advance(15, 'day').millis()) for i, v in enumerate(a14)]
    a = H.monthly_collection_to_stack(H.fill_monthly_collection(S.ImageCollection(ims), 'ET_daily'), 'ET_daily', 'ET_', None)
    mai = H.interpolate_monthly_stack(MA.build_mai_image(a, T.stack('PET', [p], 1000)), 'MAI', None, y)
    S.DATA[f'x/mai_t_{y}'] = H.finalize_export_image(mai, H.ee_annual_mean_band(mai, 'MAI'), None, {}, [])
    print('  ', y, 'AET stored', show(T.back(a, pre('ET'), 1000)[0][:5], 1000, 2), '  MAI stored', show(T.back(mai, pre('MAI'), 1e6)[0][:5], 1e6, 2))
for a, b in ((2020, 2022), (2021, 2021)):
    o = C.build_cwsi_image(C._normalise_cfg(dict(asset_root='x', asset_suffix='t', start_year=a, end_year=b)), None)
    print('   CWSI', a, 'to', b, [float(o.b[k][0][0]) for k in ('b1', 'b2')])
print('3. a month twice in kharif_months:', [float(C.build_cwsi_image(C._normalise_cfg(dict(asset_root='x', asset_suffix='t', start_year=2021, end_year=2021, kharif_months=k)), None).b['b2'][0][0]) for k in ('7,8', '7,7,8')])
