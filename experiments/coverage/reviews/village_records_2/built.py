import os
import json,rasterio,numpy as np,warnings; warnings.filterwarnings('ignore')
from rasterio.features import geometry_mask
from rasterio.warp import transform_geom
P=os.environ['REPO']+'/native/build/pipelines/'; D=json.load(open(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']
with rasterio.open(P+'D/glc_2020.tif') as r:
    a=r.read(1); print(r.crs,r.res,a.shape,np.unique(a)[:40]); n=[[0,0,0],[0,0,0]]
    for f in D:
        m=geometry_mask([transform_geom('EPSG:4326',r.crs,f['geometry'])],a.shape,r.transform,invert=True); c=int((a[m]==190).sum()); g=int(f['properties']['vill_ID']==0); n[g][0]+=1; n[g][1]+=c>0; n[g][2]+=c
    print('with number: shapes, with built-up pixel, pixels',n[0],' without number',n[1])
