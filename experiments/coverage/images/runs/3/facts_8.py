"""Where the stored ET images reach, and what they hold."""
from region import *
begin(); AL = 'projects/corestack-datasets-alpha/assets/datasets/ET_FLDAS/'; D = ee.Dictionary
I = {'annual 2017': 'ET_annual/ET_2017_2018_Hydroyear', 'annual 2020': 'ET_annual/ET_2020_2021_Hydroyear', 'fortnight': 'ET_fortnight/Hydro_20200111_20200124'}
def f(p):
    i = ee.Image(AL + p); g = i.geometry()
    return D({'bounds': g.bounds().coordinates(), 'pixels': i.getInfo()['bands'][0]['dimensions'], 'values': i.multiply(86400).reduceRegion(ee.Reducer.minMax().combine(ee.Reducer.count(), sharedInputs=True), g, 11131.949)})
for k, p in I.items(): print(k, once('reach ' + k, lambda: f(p)))
print(total())
