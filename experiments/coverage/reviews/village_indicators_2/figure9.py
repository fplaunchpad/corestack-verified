import os
import geopandas as g, numpy as np
from shapely.geometry import Point
P=os.environ['REPO']+'/native/build/pipelines/'
v=g.read_file(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json').to_crs(32643); w=g.read_file(P+'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json').to_crs(32643)
v.geometry=v.buffer(0); w.geometry=w.buffer(0); v['k']=range(len(v)); W=w.set_index('uid').area
town=v[v.vill_ID==803231].iloc[0].geometry.centroid
for name,o in {'numbered':v[v.vill_ID>0],'all outlines':v}.items():
    i=g.overlay(o[['vill_ID','k','geometry']],w[['uid','geometry']],how='intersection',keep_geom_type=True); i['a']=i.area; i['s']=i.a/i.uid.map(W); i['sv']=i.a/i.k.map(v.set_index('k').area)
    tot=i.drop_duplicates(['uid','vill_ID']).groupby('uid').a.sum()
    for dn,D in {'centroid':v.set_index('k').centroid.distance(town),'near edge':v.set_index('k').distance(town),'far edge':v.set_index('k').hausdorff_distance(town),'point in':v.set_index('k').representative_point().distance(town)}.items():
        i['d']=i.k.map(D); m=i.loc[i.groupby('uid').d.idxmax()]
        print(name,dn,'<1% of watershed',(m.s<.01).sum(),'<1% of village',(m.sv<.01).sum(),'<1% of the covered part',(m.a/m.uid.map(tot)<.01).sum(),'of',len(m))
        a=i[i.a>0]; 
    x=i.groupby('uid').s.apply(lambda s:(s<.01).any()); print(' watersheds with any sliver',x.sum())
print('stacked: overlap of the 32', v[v.vill_ID==803231].geometry.area.round(0).unique()[:5]); r=v.geometry
s=g.sjoin(v[['k','vill_ID','geometry']],v[['k','vill_ID','geometry']],predicate='overlaps'); print('different numbers', len(s))
p=v[v.vill_ID>0].groupby('vill_ID').TOT_P.nunique(); print('numbers whose outlines have different people',(p>1).sum())
print('area without stacking', v.union_all().area/1e6)
