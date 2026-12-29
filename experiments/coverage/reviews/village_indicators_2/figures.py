"""Figures 8 to 12 of section 8, on the real layers of Chintamani. Real: outlines, watersheds, SRTM heights. Made up: distances (straight line to the town)."""
import os
import geopandas as g, pandas as pd, numpy as np, json, sys
P=os.environ['REPO']+'/native/build/pipelines/'
v=g.read_file(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json').to_crs(32643); w=g.read_file(P+'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json').to_crs(32643)
v.geometry=v.buffer(0); w.geometry=w.buffer(0)
print('outlines',len(v),'number 0',(v.vill_ID==0).sum(),'missing',v.vill_ID.isna().sum(),'different numbers',v.vill_ID[v.vill_ID>0].nunique(),'outlines with a number',(v.vill_ID>0).sum())
d=v[v.vill_ID>0].vill_ID.value_counts(); print('numbers with 2+ outlines',(d>1).sum(), d[d>1].to_dict())
z=v[v.vill_ID==0]; print('no number: km2',z.area.sum()/1e6,'of',v.area.sum()/1e6,'names',z.vill_name.nunique(),'with people',(z.TOT_P>0).sum(), 'names alike to numbered', z.vill_name.isin(v[v.vill_ID>0].vill_name).sum())
print('tehsil names',v.tehsil.unique()); print('uids',w.uid.nunique(),len(w))
from shapely.ops import unary_union
n=v[v.vill_ID>0]; U=unary_union(n.geometry.values); A=unary_union(v.geometry.values)
c=np.array([x.intersection(U).area/x.area for x in w.geometry]); a=np.array([x.intersection(A).area/x.area for x in w.geometry])
print('8. watersheds with <10% of land in numbered villages',(c<.1).sum(),'of',len(w),'; none at all',(c==0).sum(),'; <50%',(c<.5).sum(), '; <10% by all outlines',(a<.1).sum(), 'zero-number outlines matter: (a-c>.1)',((a-c)>.1).sum())
low=(c<.1); has=[len(n[n.intersects(x)]) for x in w.geometry]; print('  of the <10%: have at least one numbered village', sum(1 for l,h in zip(low,has) if l and h))
i=g.overlay(n[['vill_ID','geometry']],w[['uid','geometry']],how='intersection',keep_geom_type=True); i['a']=i.area
t=i.groupby(['uid','vill_ID']).a.sum().reset_index(); W=w.set_index('uid').area; t['s']=t.a/t.uid.map(W)
print('villages per watershed: median',t.groupby('uid').size().median(),'watersheds with one',t.uid.nunique()); k=t.groupby('vill_ID').size(); print('villages in 2+',(k>1).sum(),'in 3+',(k>2).sum(),'of',len(k),'sum over watersheds',len(t))
from shapely.geometry import Point
for name,(lon,lat) in {'town 78.0561 13.4004':(78.0561,13.4004)}.items():
    q=g.GeoSeries([Point(lon,lat)],crs=4326).to_crs(32643)[0]
    for how in ('centroid of village (union)','farthest outline centroid'):
        u=n.dissolve('vill_ID'); D=(u.centroid if how[0]=='c' else u.representative_point()).distance(q); t['d']=t.vill_ID.map(D)
        m=t.loc[t.groupby('uid').d.idxmax()]; print('9.',name,how,'largest from <1% sliver:',(m.s<.01).sum(),'of',len(m),'(watersheds with any village); <0.1%:',(m.s<.001).sum())
        far=[]
        for uid,h in t.groupby('uid'):
            b=h[h.s>=.01]; far.append((h.d.max()-(b.d.max() if len(b) else np.nan))/1000)
        far=np.array(far); print('   how much farther, km: median of the changed',np.nanmedian(far[far>0]),'max',np.nanmax(far))
print(' slivers <1%: pairs',(t.s<.01).sum(),'of',len(t),'; area < 1 ha',(t.a<1e4).sum(), '; first village by number sliver', None)
import rasterio, rasterio.mask
for f in ('elevation.tif','fabdem.tif'):
    r=rasterio.open(P+'E/'+f); ww=w.to_crs(r.crs); rows=[]
    for uid,x in zip(ww.uid,ww.geometry):
        m,_=rasterio.mask.mask(r,[x],crop=True,filled=False); h=m[0].compressed().astype(float); rows.append((h.min(),h.max(),*np.percentile(h,[2.5,97.5]),len(h), np.sort(h)[1], np.sort(h)[-2]))
    e=np.array(rows); rel=e[:,1]-e[:,0]; mid=e[:,3]-e[:,2]; print('10.',f,r.nodata,'relief > 2x middle 95%:',(rel>2*mid).sum(),'of',len(e),'min height',e[:,0].min(),'median relief',np.median(rel),'median mid',np.median(mid),'; relief without the single extreme pixel at each end changes by >10%:',((rel-(e[:,6]-e[:,5]))/rel>.1).sum())
t.to_csv(sys.argv[1]+'/pairs.csv',index=False)
