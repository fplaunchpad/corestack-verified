"""How much of its watershed does the first village of the list cover, with the list made from a Python set as in stats_generator/utils.py:2313? Chintamani."""
import os, geopandas as g
P=os.environ['REPO']+'/native/build/pipelines/'
v=g.read_file(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json').to_crs(32643); w=g.read_file(P+'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json').to_crs(32643)
v.geometry=v.buffer(0); w.geometry=w.buffer(0); v=v[v.vill_ID!=0]
n={'set order':0,'smallest number':0,'order of the layer':0}; T=0
for _,m in w.iterrows():
    seen=set(); order=[]; part={}
    for _,o in v[v.intersects(m.geometry)].iterrows():
        a=o.geometry.intersection(m.geometry).area
        if a>0:
            seen.add(int(o.vill_ID)); order.append(int(o.vill_ID)); part[int(o.vill_ID)]=max(a,part.get(int(o.vill_ID),0))
    if not seen: continue
    T+=1
    for k,f in (('set order',list(seen)[0]),('smallest number',min(seen)),('order of the layer',order[0])): n[k]+=part[f]/m.geometry.area<.01
print('watersheds with a village',T,'first village below 1%:',n)
