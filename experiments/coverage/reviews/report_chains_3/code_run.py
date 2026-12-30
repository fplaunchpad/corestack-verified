"""CoRE Stack's own get_terrain_data (800ff992) on made-up sheets, beside mine.py with whole, zero, kharif."""
import ast, random, subprocess, sys, signal, math
import numpy as np, pandas as pd
from scipy.spatial.distance import jensenshannon
sys.path.insert(0, sys.argv[1]); import mine
from fractions import Fraction as F
signal.alarm(500)
src = subprocess.run(['git', '-C', '/Users/kc/corestack-verified/.tools/core-stack-backend', 'show', '800ff992:dpr/gen_mws_report.py'], capture_output=True, text=True, check=True).stdout
fn = next(n for n in ast.parse(src).body if getattr(n, 'name', '') == 'get_terrain_data')
class L:
    def info(self, *a): raise
sheets = {}
class X: sheet_names = property(lambda s: list(sheets))
env = dict(pd=pd, np=np, jensenshannon=jensenshannon, DATA_DIR_TEMP='', _get_excel_file=lambda p: X(), read_excel_sheet=lambda p, s: sheets[s].copy(), logger=L())
exec(compile(ast.Module([fn], []), 'f', 'exec'), env)
C = ['shrub_scrubs_area_percent', 'barren_area_percent', 'forests_area_percent', 'single_kharif_area_percent', 'single_non_kharif_area_percent', 'double_cropping_area_percent', 'triple_cropping_area_percent']
def code(rows, area2=None):
    """rows: (area ha, plains %, slopes %, 7 or None, 7 or None)"""
    sheets.clear()
    sheets['terrain'] = pd.DataFrame([dict(UID=str(i), area_in_ha=a, hill_slope_area_percent=0., plain_area_percent=p, ridge_area_percent=0., slopy_area_percent=s, valley_area_percent=max(0, 100-p-s), terrain_description='Mostly Plains') for i, (a, p, s, _, _) in enumerate(rows)])
    for name, k in (('terrain_lulc_slope', 3), ('terrain_lulc_plain', 4)):
        sheets[name] = pd.DataFrame([dict(UID=str(i), area_in_ha=(area2 or {}).get(i, r[0]), **dict(zip(C, r[k]))) for i, r in enumerate(rows) if r[k] is not None], columns=['UID', 'area_in_ha'] + C)
    r = env['get_terrain_data']('s', 'd', 'b', '0'); return [*r[6], *r[8]]
r = random.Random(3); worst = 0
for t in range(1500):
    rows = []
    for _ in range(r.choice([1, 2, 5, 40])):
        h = lambda: round(r.uniform(0, 14), 2); p = round(r.uniform(0, 100), 2)
        rows.append((round(r.uniform(1, 3000), 2), p, round(r.uniform(0, 100-p), 2), [h() for _ in C] if r.random() < .6 else None, [h() for _ in C] if r.random() < .8 else None))
    q = lambda v, f: (round(v*f), 0)
    mine_rows = [[q(a, 10**8), q(p, 10**4), q(s, 10**4)] + ([q(v, 10**4) for v in S] if S else [(None, 2)]*7) + ([q(v, 10**4) for v in P] if P else [(None, 2)]*7) for a, p, s, S, P in rows]
    m = mine.answer((1, 1, 1, 1, mine_rows)).split()[1:17:2]
    worst = max(worst, *(abs(float(x) - y*10**4) for x, y in zip(m, code(rows))))
print('1500 tehsils, largest difference in ten-thousandths of a percent:', worst)
O = [0.]*7; T = [0, 0, 50.] + [0.]*4; B = [math.nan] + [0.]*6
print('2.9 whole:', code([(100., 10., 10., T, O), (100., 60., 20., O, O)]))
print('no line for slopes:', code([(100., 10., 10., T, O), (100., 60., 20., None, None)]))
print('a blank share:', code([(100., 10., 10., T, O), (100., 60., 20., B, O)]))
print('blank area in terrain alone:', code([(100., 10., 10., T, O), (math.nan, 60., 20., T, O)], {1: 100.}))
print('blank area in both:', code([(100., 10., 10., T, O), (math.nan, 60., 20., T, O)]))
print('no plains, no slopes:', code([(100., 0., 0., O, O), (100., 60., 20., T, O)]))
print('blank plains and slopes:', end=' ')
try: print(code([(100., 10., 10., T, O), (100., math.nan, math.nan, T, O)]))
except Exception as e: print(type(e), e)
