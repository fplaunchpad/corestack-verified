"""Entry 171: the project's generate_hybrid_tree_mask on made-up products, against rule.py. The masks of each year are taken from inside, where the function puts them into a list of images. One cell for each combination of a year."""
from made import *
import datetime, itertools, rule as r
begin(); N = None; Y = range(2004, 2026)
def day(y, m, d): return int(datetime.datetime(y, m, d, tzinfo=datetime.timezone.utc).timestamp() * 1000)
case = list(itertools.product([51, 92, 50, 93, N], [70, 0, N], [1, 0, N], [6, 13, 8, N])); n = len(case)
# the class of GLC of an even calendar year is the first figure and of an odd one the second
glc = ee.Image.cat([row([c[(y % 2)] for c in case], f'b{y - 1999}', 'Int') for y in range(2000, 2023)])
dw = ee.ImageCollection([row([c[2] for c in case], 'label', 'Int').set('system:time_start', day(y, 12, 1)) for y in range(2015, 2026) if y != 2024])
lulc = {f'lulc{y}_{y + 1}': row([c[3] for c in case], 'predicted_label', 'Int') for y in range(2017, 2026)}
m = code('computing/hazards/hybrid_tree_mask.py', {'projects/sat-io/open-datasets/GLC-FCS30D/annual': ee.ImageCollection([glc]), DW: dw, 'zones': region(), **lulc}); m.AEZ = 'zones'; m.PAN_INDIA_LULC_V4_DATASET = 'lulc'
m.ee_initialize = lambda *a: None; m.is_gee_asset_exists = lambda a: False; m.export_raster_asset_to_gee = lambda i, *a, **k: i; m.date = type('D', (), {'today': staticmethod(lambda: datetime.date(2026, 12, 29)), '__new__': lambda c, *a: datetime.date(*a)})
m.generate_hybrid_tree_mask(1, end_year=2025); masks = m.ee.seen[3]
got = ask_row('171, the vote of 22 years', lambda: ee.Image.cat([masks.filter(ee.Filter.eq('year', y)).first().rename(f'y{y}') for y in Y]), n, [f'y{y}' for y in Y])
if isinstance(got, str): sys.exit(got)
bad = []
for y, g in zip(Y, got):
    for k, c in enumerate(case):
        w = r.trees(y, c[y % 2], c[1 - y % 2], N if y == 2024 else c[2], c[3])
        if w[0] != g[k]: bad.append((y, c, g[k], w))
print(n * len(Y), 'answers, different', len(bad), bad[:5]); print(total())
