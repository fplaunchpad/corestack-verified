"""The 26 features of the rule against what Earth Engine gave at the 25 points of found.json: features_found.py FOUND"""
import json, sys
from math import sqrt
from fractions import Fraction as F
import importlib.util, pathlib
s = importlib.util.spec_from_file_location('own', pathlib.Path(__file__).with_name('own.py')); own = importlib.util.module_from_spec(s); s.loader.exec_module(own)
N = "MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst".split()
d = json.load(open(sys.argv[1]))['the forest of zone 8 at 25 points']; cells = d['mean on its own grid']; worst = {}
bands = ['SR_B1','SR_B2','SR_B3','SR_B4','SR_B5','SR_B6','SR_B7','ST_B10']; n = 0
for p in d['pixels']:
    b = [p[x] for x in bands]
    if None in b: print('without', sum(v is None for v in b), 'of 8; smallest', None); continue
    n += 1; f = own.simple([F(v) for v in b]); f = {k: float(v) for k, v in f.items()}; f[0] = float((2*b[4]+1 - F(own.isqrt(((2*b[4]+1)**2 - 8*(b[4]-b[3])) * 10**40), 10**20)) / 2)
    place = [F(v) for v in ('77.5','78.5','12.5','13.5')]
    for k in range(17): f[9+k] = float(own.quantity([F(c[N[9+k]]) for c in cells], place, F(p['longitude']), F(p['latitude']), 1))
    for i in range(26): worst[N[i]] = max(worst.get(N[i], 0), abs(f[i] - p[N[i]]) / max(1e-9, abs(p[N[i]])))
print(n, {k: f'{v:.0e}' for k, v in worst.items()})
