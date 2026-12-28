# How much of the 114 watersheds of Chintamani lies in the tehsil's own panchayats, and the holes between them.
import geopandas as g, shapely, os
P=os.environ['REPO']+'/native/build/pipelines/'
w=g.read_file(P+'B/drought.chik_ballapur_chintamani_drought.json').to_crs(6933); a=g.read_file(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json').to_crs(6933)
w.geometry=shapely.make_valid(w.geometry.values); u=w.union_all(); t=shapely.union_all(shapely.make_valid(a.geometry.values)); k=1e6
print('watersheds %.0f km2, panchayats %.0f (%d shapes), shared %.0f, outside %.0f = %.1f%%, panchayats not in a watershed %.1f'%(u.area/k,t.area/k,len(a),u.intersection(t).area/k,u.difference(t).area/k,100*u.difference(t).area/u.area,t.difference(u).area/k))
s=w.geometry.intersection(t).area/w.geometry.area; print('watersheds less than half in the tehsil %d, less than a tenth %d, of %d'%((s<.5).sum(),(s<.1).sum(),len(w)))
h=[shapely.Polygon(r) for p in getattr(u,'geoms',[u]) if p.geom_type=='Polygon' for r in p.interiors]; b=[x for x in h if x.area>1e4]; print('holes above 1 ha %d, %.1f km2; of all holes in the panchayats %.1f km2; largest %.0f ha'%(len(b),sum(x.area for x in b)/k,shapely.union_all(h).intersection(t).area/k,max(x.area for x in h)/1e4))
