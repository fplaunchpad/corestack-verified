# 16-day NDVI series (project's code up to mask_low_QA) at 500 cropland points
from common import *
from concurrent.futures import ThreadPoolExecutor as T
import os
kind,y=sys.argv[1],int(sys.argv[2]); setmask(kind)
pub=dict(json.load(open('s1.json'))['pub'][f'v2_{y}']); ix=[k for k in sorted(pub) if pub[k] in(8,9,10,11,12)][:500]
s,e=f'{y}-07-01',f'{y+1}-06-30'
H=CF.Harmonize_L7_L8_S2(*CF.Get_L7_L8_S2_ImageCollections(s,e,ROI)).map(CF.addNDVI)
L=CF.Get_LS_16Day_NDVI_TimeSeries(s,e,H,ROI)
im=ee.ImageCollection(CF.Combine_LS_Modis(L,ROI).map(CF.mask_low_QA)).select(['gapfilled_NDVI_lsc']).toBands()
def go(b):
    fn=f'ser_{kind}_{y}_{b}.json'
    if os.path.exists(fn): return 0
    o=[]
    with prof(o): r=im.reduceRegions(collection=fc(ix[b:b+125]),reducer=ee.Reducer.first(),scale=10,tileScale=4).getInfo()['features']
    json.dump([f['properties'] for f in r],open(fn,'w')); return o[0]
with T(2) as t: q=list(t.map(go,range(0,len(ix),125)))
print(kind,y,len(ix),'points EECU-h',round(sum(q)/3600,2))
