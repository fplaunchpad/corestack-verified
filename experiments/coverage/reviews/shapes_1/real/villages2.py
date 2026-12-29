"""Who are the 32 villages of one body, and where does the published column differ."""
from real_common import *
from shapely.geometry import shape
from shapely.strtree import STRtree
import collections
B,V,W=load(SWB),load(VIL),load(MWS)
SB=[shape(f['geometry']).buffer(0) for f in B]; SV=[shape(f['geometry']) for f in V]; SW=[shape(f['geometry']) for f in W]
tr=STRtree(SV); met=[[j for j in tr.query(s,predicate='intersects')] for s in SB]
i=next(i for i in range(len(B)) if len(met[i])>=32)
print('names',collections.Counter(V[j]['properties']['vill_name'] for j in met[i]).most_common(6)); print({k:v for k,v in V[met[i][0]]['properties'].items() if isinstance(v,str) or 'vill' in k or 'pan' in k.lower()})
print('distinct outlines among them',len({SV[j].wkb for j in met[i]}),'areas ha',sorted({round(SV[j].area*1.17e6,1) for j in met[i]})[-5:]); print('published',B[i]['properties']['intersecting_villages'],B[i]['properties']['intersecting_villages_count'])
dup=collections.Counter(s.wkb for s in SV); print('villages with an outline that another line has too',sum(c for c in dup.values() if c>1),'groups',[c for c in dup.values() if c>1])
pub=[set(json.loads(f['properties']['intersecting_villages'] or '[]')) for f in B]; our=[{V[j]['properties']['vill_name'] for j in m} for m in met]
print('ours empty',sum(not o for o in our),'published empty',sum(not p for p in pub),'both empty',sum(not o and not p for o,p in zip(our,pub)))
d=[(o,p) for o,p in zip(our,pub) if o!=p]; print('differ',len(d),'ours empty in',sum(not o for o,p in d),'others',[x for x in d if x[0]][:4])
mw=STRtree(SW); mm=[set(W[j]['properties']['uid'] for j in mw.query(s,predicate='intersects')) for s in SB]; print('watersheds as published',sum(m==set(str(f['properties']['mws_uid_list']).replace(' ','').split(',')) for m,f in zip(mm,B)),B[1]['properties']['mws_uid_list'],[f['properties']['mws_uid_list'] for f,m in zip(B,mm) if len(m)>1][:3])
# the largest village share, and how small the others are
sh=[]
for s,m in zip(SB,met):
    a=sorted((s.intersection(SV[j]).area/s.area for j in {SV[j].wkb:j for j in m}.values()),reverse=True); 
    if len(a)>1: sh.append((a[-1],a[-1]*s.area*1.17e10))
print('bodies in two or more different outlines',len(sh),'with a piece under 1% of the body',sum(x[0]<.01 for x in sh),'under 100 m2',sum(x[1]<100 for x in sh))
c=[f for f in B if f['properties']['census_id'] not in('NA',None,'')]; print('with a census record',len(c)); 
r=[]
for f in c:
    try: r.append((float(f['properties']['water_spread_area_of_water_body']),f['properties']['area_ored']))
    except Exception as e: pass
print('census spread ha, ours ha',len(r),r[:8]); q=[max(a,b)/min(a,b) for a,b in r if a>0 and b>0]; print('ratio above 2',sum(x>2 for x in q),'above 10',sum(x>10 for x in q),'above 100',sum(x>100 for x in q),'of',len(q),'median',sorted(q)[len(q)//2] if q else None, 'zero or blank spread',len(c)-len(q))
st=[f['properties'] for f in B]; print('max_stream_order',collections.Counter(p['max_stream_order'] for p in st)); 
sm=[p for p in st if p['area_ored']<0.09]; big=[p for p in st if p['area_ored']>=.09]; print('order 0/none: small',sum(not p['max_stream_order'] for p in sm),len(sm),'large',sum(not p['max_stream_order'] for p in big),len(big))
cat=sorted(p['max_catchment_area'] or 0 for p in sm); print('catchment of small bodies: median, 90%, max',cat[len(cat)//2],cat[int(.9*len(cat))],cat[-1],'order>=4',sum((p['max_stream_order'] or 0)>=4 for p in sm),'of these not on_drainage_line',sum((p['max_stream_order'] or 0)>=4 and not p['on_drainage_line'] for p in sm))
