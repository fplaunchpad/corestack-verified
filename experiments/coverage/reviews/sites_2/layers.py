import os
import rasterio, numpy as np, glob, os
E=os.environ['REPO']+'/native/build/pipelines/E/'
for f in sorted(glob.glob(E+'*.tif')):
    with rasterio.open(f) as d:
        a=d.read(1,masked=True); v,c=np.unique(a.compressed(),return_counts=True)
        t=d.transform; lat=d.bounds.bottom
        print(os.path.basename(f), a.shape, d.crs, 'px %.6f'%t.a, 'm~%.0f'%(t.a*111320*np.cos(np.radians(lat))) , d.dtypes[0], 'nodata',d.nodata,'masked',int(np.ma.count_masked(a)), 'min/mean/max',a.min(),round(float(a.mean()),3),a.max(), 'n vals',len(v), dict(zip(v[:8].tolist(),c[:8].tolist())) if len(v)<20 else '')
