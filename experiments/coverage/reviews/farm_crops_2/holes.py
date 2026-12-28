import os
"""Fields in the holes of the outline of Chintamani, asked of the proved program."""
import geopandas as g, shapely, subprocess, json
from ask import land, line
P=os.environ['REPO']+'/native/build/pipelines/'
w=g.read_file(P+'B/drought.chik_ballapur_chintamani_drought.json'); u=shapely.union_all(shapely.make_valid(w.geometry.values)); q=getattr(u,'geoms',[u])
h=[shapely.Polygon(r) for p in q for r in p.interiors]; s=g.GeoSeries(h,crs=4326).to_crs(32643); A=s.area.values
a=g.read_file(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json').to_crs(4326); v=shapely.union_all(shapely.make_valid(a.geometry.values))
print(len(h),'holes',A.sum()/1e6,'km2; above 1 ha',(A>1e4).sum(),A[A>1e4].sum()/1e6,'; within the panchayats km2',g.GeoSeries([shapely.union_all(h).intersection(v)],crs=4326).to_crs(32643).area.iloc[0]/1e6)
big=sorted(zip(A,h),key=lambda x:-x[0])[:5]; pts=[(round(p.representative_point().x*10**8)*10**7,round(p.representative_point().y*10**8)*10**7) for _,p in big]
open('h','w').write(line(10**10,land(),pts)+'\n'); subprocess.run(['./fc','h','h.o']); print(pts,open('h.o').read())
print('hole',[round(x[0]) for x in big],[len(v.intersection(x[1]).geoms) if hasattr(v.intersection(x[1]),'geoms') else 1 for x in big],[round(v.intersection(x[1]).area/x[1].area,2) for x in big])
