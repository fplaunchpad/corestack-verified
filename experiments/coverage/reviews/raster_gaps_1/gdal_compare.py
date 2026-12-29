"""The project's own fill, through files, against a plain float reading of rule 8 section 2, with a model of the four differences.
usage: gdal_compare.py ET_DOWNLOAD.py FOLDER_FOR_RASTERS [TRIALS]"""
import ast,sys,pathlib,random,math,time,collections,warnings
import numpy as np, rasterio
from rasterio.fill import fillnodata
from rasterio.transform import from_origin
warnings.simplefilter('ignore')
t=ast.parse(pathlib.Path(sys.argv[1]).read_text()); W={'np':np,'fillnodata':fillnodata,'rasterio':rasterio,'time':time,'Path':pathlib.Path}
exec(compile(ast.fix_missing_locations(ast.Module([ast.ImportFrom('__future__',[ast.alias('annotations')],0)]+[n for n in t.body if isinstance(n,ast.FunctionDef) and n.name in('_invalid_pixel_mask','_fill_raster_band','_patch_fill_raster')],[])),'et','exec'),W)
d=pathlib.Path(sys.argv[2]); d.mkdir(exist_ok=True)
def through_file(v,reach=None):
    a,b=d/'a.tif',d/'b.tif'
    with rasterio.open(a,'w',driver='GTiff',height=v.shape[0],width=v.shape[1],count=1,dtype='float32',nodata=-9999.0,crs='EPSG:4326',transform=from_origin(68,38,.1,.1)) as f: f.write(v,1)
    W['_patch_fill_raster'](a,b,overwrite=True,max_search_distance=reach,smoothing_iterations=0)
    with rasterio.open(b) as f: return f.read(1)
def later(n): r=math.sqrt(n); return n<r*r
def model(v,R):
    """GDAL: ties by rounding, the own column twice in the last column, 0 out of reach."""
    H,Wd=v.shape; ok=np.isfinite(v)&(v>=0); out=np.where(ok,v,0).astype(float); ys,xs=np.nonzero(ok); vals=v[ok].astype(float); kind={}
    for j in range(H):
        for i in range(Wd):
            if ok[j,i]: continue
            n=(xs-i)**2+(ys-j)**2; s=w=0; tied=False
            for right in(0,1):
                for low in(0,1):
                    side=(xs>i) if right else (xs<=i)
                    if right and i==Wd-1 and Wd>1: side=xs==i
                    q=side&((ys>j) if low else (ys<=j))
                    if not q.any(): continue
                    m=n[q].min()
                    if m>R*R: continue
                    c=np.nonzero(q&(n==m))[0]; tied|=len(c)>1
                    c=(max if later(int(m)) else min)(c,key=lambda k:abs(xs[k]-i)); s+=vals[c]/math.sqrt(m); w+=1/math.sqrt(m)
            if w: out[j,i]=s/w
            kind[j,i]=('last column' if i==Wd-1 else 'other')+(', tie' if tied else '')+('' if w else ', none in reach')
    return out,kind
if __name__=='__main__':
    rng=random.Random(11); c=collections.Counter(); worst=0
    for k in range(int(sys.argv[3]) if len(sys.argv)>3 else 300):
        big=k%10==0; H,Wd=(rng.randint(1,60),rng.randint(1,60)) if big else (rng.randint(1,16),rng.randint(1,16)); p=rng.choice([.02,.1,.4,.8]); scale=rng.choice([1e-5,1,9000])
        v=np.array([[rng.random()*scale if rng.random()<p else rng.choice([-9999,-9999,float('nan'),float('inf'),-float('inf'),-1e-7]) for _ in range(Wd)] for _ in range(H)],'float32')
        if not (np.isfinite(v)&(v>=0)).any(): c['no valid']+=1; continue
        reach=rng.choice([None,None,1,2,5,9]); g=through_file(v,reach); m,kind=model(v,max(H,Wd) if reach is None else reach)
        for (j,i),t in kind.items():
            e=abs(float(g[j,i])-m[j,i])/scale; good=e<2e-6; c[t+(' equal' if good else ' DIFFERENT')]+=1
            if not good and c[t+' DIFFERENT']<3: print(H,Wd,reach,j,i,g[j,i],m[j,i],t)
    for k,n in sorted(c.items()): print(n,k)
