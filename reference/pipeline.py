"""Input directory contains watersheds.geojson with uid and one YYYY.tif from 2017 per year."""
from contextlib import ExitStack
from pathlib import Path
import json, subprocess, sys, tempfile
import numpy as np
import geopandas as gpd
import pandas as pd
import rasterio as rio
from rasterio.features import geometry_mask
from shapely.geometry import box

KEYS=['single_kharif','single_non_kharif','doubly','triply']
def run_kernel(history, engine='crop'):
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/'history'
        p.write_bytes(history.tobytes())
        raw=subprocess.check_output(['./'+engine,p,str(history.shape[1])],text=True)
        return np.array([list(map(int,line.split())) for line in raw.splitlines()],dtype=np.int64)

def run(root,out):
    root,out=Path(root),Path(out)
    out.mkdir(exist_ok=True,parents=True)
    files=sorted(root.glob('????.tif'))
    years=[int(x.stem) for x in files]
    if not years or years!=list(range(2017,years[-1]+1)): raise ValueError('missing year since 2017')
    regions=gpd.read_file(root/'watersheds.geojson')
    if regions.empty or not regions.uid.is_unique or regions.uid.isna().any() or not regions.is_valid.all():
        raise ValueError('invalid regions or UID')
    with ExitStack() as ctx:
        sources=[ctx.enter_context(rio.open(p)) for p in files]
        s=sources[0]
        if not s.crs or not s.crs.is_projected or s.crs.linear_units_factor[1]!=1 or s.transform.b or s.transform.d:
            raise ValueError('expected axis-aligned projected metre grid')
        for r in sources:
            if (s.crs,s.shape,s.transform)!=(r.crs,r.shape,r.transform): raise ValueError('different grids')
            if r.count!=1 or r.dtypes!=('uint8',) or r.nodata not in (None,255):
                raise ValueError('expected one byte band with optional nodata 255')
        cell=abs(s.transform.a*s.transform.e)/10000
        regions=regions.to_crs(s.crs)
        stack=np.stack([r.read(1,masked=True).filled(255) for r in sources],axis=2)
        if ((stack>13)&(stack!=255)).any(): raise ValueError('unknown class')
        records=[]; audit=[]
        for obj in regions.itertuples():
            inside=geometry_mask([obj.geometry],s.shape,s.transform,invert=True)
            if not inside.any(): raise ValueError('watershed contains no pixel centres')
            pixels=stack[inside]
            totals=run_kernel(pixels)
            np.testing.assert_array_equal(totals,run_kernel(pixels,'fast'))
            row={'uid':obj.uid,'area_in_ha':obj.geometry.area/10000,
                 f'total_cropable_area_ever_hydroyear_2017_{years[-1]}':int(totals[0,4])*cell}
            for y,(k,n,d,t,ever,missing,num) in zip(years,totals,strict=True):
                for key,count in zip(KEYS+[ 'single'],[k,n,d,t,k+n],strict=True):
                    row[f'{key}_cropped_area_{y}']=int(count)*cell
                row[f'cropping_intensity_{y}']=int(num)/int(ever) if ever else 0.0
                status=('no observations' if missing==len(pixels) else
                        'zero denominator' if not ever else 'partial' if missing else 'observed')
                audit.append(dict(uid=obj.uid,year=y,weighted=int(num),ever=int(ever),
                                  missing=int(missing),status=status,
                                  intensity=None if not ever or missing==len(pixels) else int(num)/int(ever)))
            records.append(row)
    result=gpd.GeoDataFrame(records,geometry=regions.geometry.reset_index(drop=True),crs=regions.crs)
    result.to_file(out/'intensity.gpkg',driver='GPKG',layer='intensity')
    # Mirror the worksheet's two-decimal compatibility representation.
    frame=pd.DataFrame({'UID':result.uid,'area_in_ha':result.area_in_ha})
    for y in years:
        frame[f'cropping_intensity_unit_less_{y}-{y+1}']=result[f'cropping_intensity_{y}']
        for k in ['single']+KEYS:
            frame[f'{k}_cropped_area_in_ha_{y}-{y+1}']=result[f'{k}_cropped_area_{y}']
    frame['sum_area_in_ha']=result[f'total_cropable_area_ever_hydroyear_2017_{years[-1]}']
    frame.sort_values('UID').round(2).to_excel(out/'annual.xlsx',sheet_name='croppingIntensity_annual',index=False)
    (out/'audit.json').write_text(json.dumps(audit,indent=2)+'\n')
    return result

def fixture(root,shift=False):
    root.mkdir(exist_ok=True,parents=True)
    # Four strips: changing crops, uncropped, no observations, newly brought into use.
    crs='EPSG:32643'
    g=gpd.GeoDataFrame({'uid':list('ABCD')},geometry=[
        box(500000,1500000-i*10-10,500060,1500000-i*10) for i in range(4)],crs=crs)
    g.to_file(root/'watersheds.geojson',driver='GeoJSON')
    for j in range(8):
        a=np.array([[8,9,10,11,255 if j==0 else 7,10 if j==7 else 7],
                    [1,2,3,4,6,7],[255]*6,[7]*5+[8 if j>3 else 7]],dtype=np.uint8)
        dx=1 if shift and j==7 else 0
        with rio.open(root/f'{2017+j}.tif','w',width=6,height=4,count=1,dtype='uint8',nodata=255,
                      crs=crs,transform=rio.transform.from_origin(500000+dx,1500000,10,10),driver='GTiff') as f:
            f.write(a,1)

if __name__=='__main__':
    if len(sys.argv)==3: run(*sys.argv[1:])
    else:
        fixture(Path('fixture'))
        print(run('fixture','example')[['uid','cropping_intensity_2017','cropping_intensity_2024']])
