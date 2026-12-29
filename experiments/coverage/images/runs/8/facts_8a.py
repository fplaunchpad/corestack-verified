"""Request 1: can the stored trees of one zone (8, in Karnataka) be read, and what do they look like."""
import pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from earth import *
def ask():
    t = ee.FeatureCollection('projects/corestack-datasets-beta/assets/models_downscaling_et/rf_aez8_final'); s = t.aggregate_array('tree'); one = ee.String(s.get(0))
    return ee.Dictionary({'rows': t.size(), 'names': t.first().propertyNames(), 'lengths': s.map(lambda x: ee.String(x).length()), 'lines': one.split('\n').length(), 'pieces between #': one.split('#').length()})
a = once('trees of zone 8', ask); print(a if 'error' in a else {**a, 'lengths': (min(a['lengths']), max(a['lengths']), sum(a['lengths']))})
