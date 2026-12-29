"""Request 2: how Earth Engine joins trees, at a limit and with missing features, and the order of the classes of a trained forest. All in memory, at one point."""
import pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from earth import *
def tree(name, limit, low, high): return f'1) root 10 9999 9999 (1.0)\n  2) {name} <= {limit} 5 0.1 {low} *\n  3) {name} > {limit} 5 0.1 {high} *\n'
def ask():
    P = ee.Geometry.Point([78.05, 13.4]); D = ee.Dictionary
    def at(i): return ee.Image(i).reduceRegion(ee.Reducer.first(), P, 30)
    def img(x, y=1, hide=()): return ee.Image.cat([ee.Image(v).double().rename(n).updateMask(0 if n in hide else 1) for n, v in (('x', x), ('y', y))])
    def go(i, *t): return at(i.classify(ee.Classifier.decisionTreeEnsemble(ee.List(list(t)))))
    a, b, c = tree('x', '0.500000', 1.0, 2.25), tree('x', '0.600000', 1.0, 7.0), tree('x', '0.700000', 10.0, 0.0); uses_y = tree('y', '0.500000', 1.0, 2.25)
    def table(order): return ee.FeatureCollection([ee.Feature(None, {'x': .1 + .4 * k + .001 * n, 'y': 0, 'class': k}) for k in order for n in range(20)])
    def train(order): return ee.Classifier.smileRandomForest(numberOfTrees=100, seed=42).setOutputMode('MULTIPROBABILITY').train(features=table(order), classProperty='class', inputProperties=['x', 'y'])
    def label(x, m): i = img(x, 0).classify(m); return D({'probabilities': at(i), 'label': at(i.select(['classification']).arrayArgmax().arrayFlatten([['predicted_label']]).add(5).toInt8())})
    out = {'leaves 1 1 10': go(img(.4), a, b, c), 'leaves 1 1 10 with the mode REGRESSION': at(img(.4).classify(ee.Classifier.decisionTreeEnsemble([a, b, c]).setOutputMode('REGRESSION'))), 'one leaf 2.25': go(img(.9), a), 'at the limit 0.5': go(img(.5), a), 'just above it': go(img(.5000001), a), '32 bits, 0.6 at the limit 0.6': go(img(.6).float(), b), '64 bits, 0.6 at the limit 0.6': go(img(.6), b),
           'y missing, no tree asks': go(img(.4, hide=('y',)), a), 'y missing, all 2 bands, one tree asks for it': go(img(.4, hide=('y',)), a, uses_y), 'x missing': go(img(.4, hide=('x',)), a)}
    for order in ((0, 1, 2), (2, 0, 1), (1, 2, 0)): m = train(order); out[f'table in the order {order}'] = D({f'pixel like class {k}': label(.11 + .4 * k, m) for k in range(3)})
    e = train((0, 1, 2)).explain(); out['explain, names'] = e.keys(); out['explain, a tree'] = ee.String(ee.List(e.get('trees')).get(0)).slice(0, 500)
    return D(out)
a = once('joining, limit, missing, classes', ask)
for k, v in a.items(): print(k, '|', v)
