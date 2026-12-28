"""The rule against the project's Earth Engine functions, on made-up maps and a small stand-in for Earth Engine.

An image is an array and a mask, a region is a set of pixels, and all images share one grid. A sum over no pixel is 0
(EMPTY). This is our reading of Earth Engine, not a check of it."""
import types
from unittest.mock import MagicMock, patch
import numpy as np
import load, rule, tables
from rule import M

SHAPE, W, EMPTY, STORE = (40, 40), 4, 0, {}
rng = np.random.default_rng(11)
AREA = np.repeat(rng.integers(8 * 10**6, 9 * 10**6, SHAPE[0])[:, None], SHAPE[1], 1)
IDS = np.repeat(np.repeat([[1, 2], [3, 4]], 20, 0), 20, 1)
un = lambda x: x.v if isinstance(x, Number) else x


class Number:
    def __init__(self, v): self.v = un(v)
    def op(self, o, f):
        o = un(o); return Number(None if self.v is None or o is None else f(self.v, o))
    def multiply(self, o): return self.op(o, lambda a, b: a * b)
    def add(self, o): return self.op(o, lambda a, b: a + b)
    def divide(self, o): return self.op(o, lambda a, b: a / b if b else None)
    def eq(self, o): return self.op(o, lambda a, b: int(a == b))
    def gt(self, o): return self.op(o, lambda a, b: int(a > b))


class Region:
    def __init__(self, m): self.m = m
    def area(self, *_): return Number(float((AREA * self.m).sum()) / 1e4)
    def buffer(self, *_): return self
    def geometry(self): return self
    def intersection(self, o, *_): return Region(self.m & o.m)


class Image:
    def __init__(self, v, m=True):
        if isinstance(v, str): v = STORE[v]
        if isinstance(v, Image): v, m = v.v, v.m
        self.v, self.m = np.broadcast_to(np.asarray(v, float), SHAPE), np.broadcast_to(np.asarray(m, bool), SHAPE)
    constant = staticmethod(lambda c: Image(c))
    pixelArea = staticmethod(lambda: Image(AREA / 1e4))
    def two(self, o, f): o = Image(un(o)); return Image(f(self.v, o.v), self.m & o.m)
    def eq(self, o): return self.two(o, np.equal)
    def Or(self, o): return self.two(o, lambda a, b: (a != 0) | (b != 0))
    def And(self, o): return self.two(o, lambda a, b: (a != 0) & (b != 0))
    def updateMask(self, o): return Image(self.v, self.m & o.m & (o.v != 0))
    def selfMask(self): return self.updateMask(self)
    def clip(self, g): return Image(self.v, self.m & g.geometry().m)
    def paint(self, *_): return self
    def select(self, *_): return self
    def projection(self): return None
    def sum(self, g):
        m = self.m & g.geometry().m; return float((self.v * m).sum()) if m.any() else EMPTY
    def reduceRegion(self, reducer, g, *_, **__): return {'area': self.sum(g)}
    def reduceRegions(self, collection, *_, **__): return collection.map(lambda f: f.set('sum', self.sum(f)))
    def reduceToVectors(self, **_): return Collection([Feature(Region(FRINGE))])


class Feature:
    def __init__(self, g, p=None): self.g, self.p = g, dict(p or {})
    def geometry(self): return self.g
    def get(self, k): return self.p.get(k)
    def set(self, k, v=None): return Feature(self.g, {**self.p, **({a: un(b) for a, b in k.items()} if isinstance(k, dict) else {k: un(v)})})
    def select(self, propertySelectors=None, retainGeometry=True): return self
    def propertyNames(self): return MagicMock()


class Collection:
    def __init__(self, f): self.f = f.f if isinstance(f, Collection) else f
    def map(self, f): return Collection([f(x) for x in self.f])
    def filter(self, *_): return self
    def geometry(self): return Region(np.any([x.geometry().m for x in self.f], 0))
    def select(self, names):
        return Collection([Feature(x.g, {n: x.p[n] for n in names if n in x.p}) for x in self.f])
    def reduce(self, *_):                         # the most frequent, a tie to the smallest
        v = np.ma.array([i.v for i in self.f], mask=[~i.m for i in self.f]); codes = np.arange(-5, 14)
        n = np.stack([(v == c).sum(0).filled(0) if np.ma.isMA((v == c).sum(0)) else (v == c).sum(0) for c in codes])
        return Image(codes[n.argmax(0)], n.max(0) > 0)


ee = types.ModuleType('ee')
ee.Image, ee.Feature, ee.FeatureCollection, ee.ImageCollection, ee.Number = Image, Feature, Collection, Collection, Number
ee.Reducer = ee.Filter = MagicMock()
ee.Algorithms = types.SimpleNamespace(If=lambda c, a, b: a if un(c) else b)
ee.List = lambda x: types.SimpleNamespace(get=lambda i: x[i])
load.ready(ee)
A = load.module('computing.cropping_intensity.cropping_intensity')
O = load.module('computing.misc.stream_order')
T = load.module('computing.tree_in_grassland.tree_in_grassland')
R = load.module('computing.forest_fringe.forest_fringe')
ROI = Collection([Feature(Region(IDS == i), {'uid': i}) for i in range(1, W + 1)])
def image(a): return Image(np.where(a == M, 0, a), a != M)
def mine(maps, table): return rule.fast(W, AREA, IDS, maps, table)
def draw(codes, gap=0.0): a = rng.choice(np.array(codes), SHAPE); a[rng.random(SHAPE) < gap] = M; return a
def show(name, pairs, unit):
    pairs = list(pairs); bad = sum((a is None) != (b is None) for a, b in pairs)
    print(f'{name}: {len(pairs)} figures, largest difference {max(abs(a - b) for a, b in pairs if None not in (a, b)):.2g} {unit}, missing in one only: {bad}')
val = lambda x, s: None if x == M else x / s


def crop_layer(maps, first, last):
    images = {2017 + j: image(m) for j, m in enumerate(maps)}; kept = []
    with patch.object(A, 'is_gee_asset_exists', lambda a: False), patch.object(A, '_pan_india_lulc_asset_id', lambda y: images[y]), \
         patch.object(A, 'export_vector_asset_to_gee', lambda fc, *_: kept.append(fc)), patch('builtins.print'):
        A.generate_gee_asset(ROI, 'x', 'x', 'x', [], 'MWS', first, last, zoi=True)
    return [f.p for f in kept[0].f]


NAMES = 'single_kharif_cropped_area_', 'single_non_kharif_cropped_area_', 'doubly_cropped_area_', 'triply_cropped_area_', 'single_cropped_area_', 'cropping_intensity_'
def crop_pairs(maps):
    got, us = crop_layer(maps, 2017, 2016 + len(maps)), mine(maps, tables.crops(len(maps)))
    cols = ['total_cropable_area_ever_hydroyear_2017_%d' % (2016 + len(maps))] + [n + str(2017 + j) for j in range(len(maps)) for n in NAMES]
    ci = lambda c: c.startswith('cropping')
    return ([(val(us[i][1][k][0], 1e8), got[i][c]) for i in range(W) for k, c in enumerate(cols) if not ci(c)],
            [(val(us[i][1][k][3], 1e6), got[i][c]) for i in range(W) for k, c in enumerate(cols) if ci(c)])


if __name__ == '__main__':
    # 117 and 118 without gaps, one watershed without crops
    maps = [np.where(IDS == 2, 6, draw(range(1, 14))) for _ in range(4)]
    a, c = crop_pairs(maps); show('117, 118 areas', a, 'ha'); show('118 intensity', c, '')

    # 31
    s = draw(range(12)); got = O.calculate_pixel_area_percentage([{'value': k, 'label': str(k)} for k in range(1, 12)], ROI, image(np.where(s == 0, M, s)))
    us = mine([np.where(s == 0, M, s)], tables.STREAMS)
    show('31', ((us[i][1][k][3] / 1e4, got.f[i].p[str(k + 1)]) for i in range(W) for k in range(11)), 'percent')

    # 211, with the contexts given
    ctx = [draw([0, 1, 2]), draw([0, 1, 2])]; lc = [draw(range(14)) for _ in range(5)]; kept = []
    with patch.object(T, 'is_gee_asset_exists', lambda a: False), patch.object(T, 'load_pan_india_lulc', lambda y: image(lc[y - 2018])), \
         patch.object(T, 'temporal_context', lambda *a: tuple(image(x) for x in ctx)), patch.object(T, 'GEE_PATHS', {'MWS': {'GEE_ASSET_PATH': ''}}), \
         patch.object(T, 'get_gee_dir_path', lambda *a, **k: ''), patch.object(T, 'export_vector_asset_to_gee', lambda fc, *_: kept.append(fc)), \
         patch.object(T, '_save_to_db_and_sync_to_geoserver', lambda **k: None), patch('builtins.print'):
        T.generate_tree_in_grassland_layer(None, roi=ROI, asset_suffix='x', asset_folder_list=[], start_year=2018, end_year=2022)
    m = [Collection([image(x) for x in y]).reduce().v.astype(int) for y in (lc[:3], lc[2:])]
    us = mine(ctx + m, tables.SHRUBS); p = 'tree_in_tree_in_shrub_to_'
    cols = ['shrubland_area_in_ha', 'isolated_shrub_area_in_ha', 'shrubs_trees_area_in_ha', 'tree_in_shrubs_trees_area_in_ha', 'tree_loss_in_tree_in_shrub_area_in_ha',
            p + 'barren_area_in_ha', p + 'built_area_in_ha', p + 'kharif_water_area_in_ha', p + 'kharif_rabi_water_area_in_ha', p + 'kharif_rabi_zaid_water_area_in_ha',
            p + 'crops_area_in_ha', p + 'shrubs_area_in_ha', p + 'trees_area_in_ha']
    show('211', ((us[i][1][k][0] / 1e8, kept[0].f[i].p[c]) for i in range(W) for k, c in enumerate(cols)), 'ha')
    print('   loss', [round(us[i][1][4][0] / 1e8, 4) for i in range(W)], ' its eight destinations in the code', [round(sum(kept[0].f[i].p[c] for c in cols[5:]), 4) for i in range(W)],
          ' with "other"', [round(sum(us[i][1][k][0] for k in range(5, 14)) / 1e8, 4) for i in range(W)])

    # 208, with the fringe given as pixels
    ltp, over, tree = draw([0, 1, 3, 5, 6, 7], .2), draw([-2, -1, 0, 1], .2), draw([0, 1]); FRINGE = (draw([0, 1]) == 1) & (IDS != 4); kept = []; full = []
    keep = Collection.select
    with patch.object(R, 'is_gee_asset_exists', lambda a: False), patch.object(R, 'load_tree_mode', lambda: image(tree).selfMask()), patch.object(R, 'load_ltp_change', lambda: image(ltp)), \
         patch.object(R, 'load_overall_change', lambda: image(over)), patch.object(R, 'make_fringe', lambda x: x), patch.object(R, 'GEE_PATHS', {'MWS': {'GEE_ASSET_PATH': ''}}), \
         patch.object(R, 'get_gee_dir_path', lambda *a, **k: ''), patch.object(R, 'export_vector_asset_to_gee', lambda fc, *_: kept.append(fc)), \
         patch.object(R, '_save_to_db_and_sync_to_geoserver', lambda **k: None), patch.object(Collection, 'select', lambda s, n: (full.append(s), keep(s, n))[1]), patch('builtins.print'):
        R.generate_forest_fringe_degradation(None, roi=ROI, asset_suffix='x', asset_folder_list=[])
    us = mine([ltp, over, np.where(tree == 0, M, 1), np.where(FRINGE, 1, M)], tables.FRINGE)
    cols = ['forest_fringe_area_in_ha', 'tree_deforestation_area_in_ha', 'tree_degradation_area_in_ha', 'tree_deforestation_fringe_area_in_ha', 'tree_degradation_fringe_area_in_ha']
    show('208', ((us[i][1][k][0] / 1e8, full[0].f[i].p[c]) for i in range(W) for k, c in enumerate(cols)), 'ha')
    print('   exported columns:', sorted(kept[0].f[0].p), ' watershed 4, no fringe, share:', us[3][1][3][3])

    # 214
    for file, function, layer, tab, codes, labels in (
            ('ccd_vector', 'ccd_vector', 'ccd_raster_x_2020', tables.DENSITY, [0, 1, 2], ['Low_Density_2020', 'High_Density_2020', 'Missing_Data_2020']),
            ('canopy_height_vector', 'ch_vector', 'ch_raster_x_2020', tables.HEIGHT, [0, 1, 2, 3], ['Short_Trees_2020', 'Medium_Height_Trees_2020', 'Tall_Trees_2020', 'Missing_Data_2020']),
            ('overall_change_vector', 'overall_change_vector', 'overall_change_raster_x', tables.CHANGE, range(-2, 6), ['Deforestation', 'Degradation', 'No_Change', 'Improvement', 'Afforestation', 'Partially_Degraded', 'Missing Data'])):
        V = load.module('computing.tree_health.gee.' + file); a = draw(codes, .3); STORE[layer] = image(a)
        with patch.object(V, 'GEE_PATHS', {'MWS': {'GEE_ASSET_PATH': ''}}), patch.object(V, 'get_gee_dir_path', lambda *a, **k: ''):
            got = getattr(V, function)(ROI, *([2020] if '2020' in layer else []), [], 'x', 'MWS')
        us = mine([a], tab); show('214 ' + file, ((us[i][1][k][0] / 1e8, got.f[i].p[c]) for i in range(W) for k, c in enumerate(labels)), 'ha')

    # A pixel that is masked in one year
    maps = [np.full(SHAPE, 11) for _ in range(3)]; maps[1][:, ::2] = M
    a, c = crop_pairs(maps); us = mine(maps, tables.crops(3))[0][1]
    print('gap in 2018 on half of the land, three crops everywhere else. Ever cropped, ha: rule', us[0][0] / 1e8, ' code', round(a[0][1], 6))
    print('   intensity of 2017 to 2019: rule', [us[k][3] / 1e6 for k in (6, 12, 18)], ' code', [round(x[1], 6) for x in c[:3]], '; open area of 2018, ha', us[12][1] / 1e8)
