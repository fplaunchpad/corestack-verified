import os
"""What the outline of Chintamani means for fields at its border: real outline (published drought layer), real panchayat borders, made-up square fields."""
import geopandas as g, numpy as np, shapely
P=os.environ['REPO']+'/native/build/pipelines/'
w=g.read_file(P+'B/drought.chik_ballapur_chintamani_drought.json').to_crs(32643); u=shapely.union_all(shapely.make_valid(w.geometry.values)); print('watersheds km2',u.area/1e6, 'parts',len(getattr(u,'geoms',[u])))
hs=[shapely.Polygon(r).area for q in getattr(u,'geoms',[u]) for r in q.interiors]; print('holes in the union',len(hs),'areas m2',sorted(hs)[-8:])
a=g.read_file(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json'); print(a.crs,len(a),list(a.columns)[:12]); a=a.set_crs(4326,allow_override=True).to_crs(32643) if a.crs is None else a.to_crs(32643)
v=shapely.union_all(shapely.make_valid(a.geometry.values)); print('panchayats km2',v.area/1e6,'in both',v.intersection(u).area/1e6,'only panchayats',v.difference(u).area/1e6,'only watersheds',u.difference(v).area/1e6)
for side in (45,64,100):
    x0,y0,x1,y1=u.bounds; X,Y=np.meshgrid(np.arange(x0-side,x1+side,side),np.arange(y0-side,y1+side,side)); b=shapely.box(X.ravel(),Y.ravel(),X.ravel()+side,Y.ravel()+side); shapely.prepare(u)
    t=shapely.intersects(u,b); c=shapely.contains_properly(u,b); n=t.sum(); m=(t&~c).sum(); print(side,'m fields: with a part inside',n,'of these cut by the border',m,round(100*m/n,2),'% whole area',n*side*side/1e6,'outline',u.area/1e6)
