"""Real input: works (stamps, kinds, coordinates counted only) and census of Chintamani, run through the proved program. python -I works_census.py"""
import json,re,subprocess,collections,datetime,os,pathlib
O=pathlib.Path(os.environ['OUT']); P=os.environ['REPO']+'/native/build/pipelines/'; RUN=str(O/'base/native/build/village_texts/village_texts'); M=-10**12
def ask(k,a,*t):
    w=[k,*a,*[0]*(5-len(a))]
    for x in (*t,*[None]*(3-len(t))):
        if x is None: w.append(0); continue
        w+=[1,len(x)]
        for l in x:
            for v in l:
                if isinstance(v,(str,list)): w+=[len(v),*(map(ord,v) if isinstance(v,str) else v)]
                else: w.append(v)
    return ' '.join(map(str,w))
def run(*q):
    (O/'tmp/in').write_text('\n'.join(q)+'\n'); subprocess.run([RUN,O/'tmp/in',O/'tmp/out'],check=True,capture_output=True); return [list(map(int,l.split())) for l in (O/'tmp/out').read_text().split('\n')[:-1]]
if __name__=='__main__':
    w=[f['properties'] for f in json.load(open(P+'C/nrega_assets.chik_ballapur_chintamani.json'))['features']]
    st=[x['creation_t'] for x in w]; ki=[x['WorkCatego'] for x in w]
    shape=lambda s:re.sub('[A-Za-z]+','A',re.sub(r'\d','9',s)) if s is not None else None
    print('stamp shapes',collections.Counter(map(shape,st)).most_common(12)); print('kinds',collections.Counter(ki).most_common())
    a=run(ask(3,[],[[M if s is None else s, M if k is None else k] for s,k in zip(st,ki)]))[0][1:]
    y=collections.Counter(zip(a[0::3],a[1::3])); print('years',sorted(y.items())); print('kinds by program',sorted(collections.Counter(a[2::3]).items()))
    days=collections.Counter(s[:10] for s in st if s); print('busiest days',days.most_common(5),'top10 share',sum(c for _,c in days.most_common(10))/len(st))
    near=[s for s in st if re.search(r'(31-12-|12-31|31-Dec|Dec-31|-12-31)',s)]; print('on 31 Dec',len(near),'evening after 18:30',sum(1 for s in near if (m:=re.search(r'(\d\d):(\d\d)',s)) and (int(m[1]),int(m[2]))>=(18,30)))
    hours=collections.Counter(m[1] for s in st if s and (m:=re.search(r'(\d\d):\d\d',s))); print('hours',sorted(hours.items()))
    lon=[x['lon'] for x in w]; lat=[x['lat'] for x in w]; print('lon',min(lon),max(lon),'lat',min(lat),max(lat))
    c=[f['properties'] for f in json.load(open(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']]
    rows=[[x['vill_ID']] for x in c]; cen=[[x['vill_ID'],x['TOT_P'],x['P_SC'],x['P_ST']] for x in c if x['vill_ID']>=1]
    print('shapes',len(c),'without number',sum(r[0]<1 for r in rows),'of them with people',sum(x['TOT_P']>0 for x in c if x['vill_ID']<1),'0 people with number',sum(x['TOT_P']==0 for x in c if x['vill_ID']>=1))
    n=collections.Counter(r[0] for r in rows if r[0]>0); print('numbers with several rows',[(k,v,sorted({(t[1]) for t in cen if t[0]==k})[-3:]) for k,v in n.items() if v>1])
    for need in (0,1):
        r=run(ask(5,[1700,3300,need,1],rows,cen))[0]; print('need',need,r[:14],'levels',collections.Counter((r[i+1],r[i+2]) for i in range(14,len(r),3)))
    good={}
    for t in cen: good.setdefault(t[0],set()).add(tuple(t[1:]))
    v={k:list(s)[0] for k,s in good.items() if len(s)==1}; tot=[sum(x[i] for x in v.values()) for i in range(3)]; print('villages known',len(v),'totals p a b',tot)
    print('all rows incl. the town once',max(max(s) for k,s in good.items() if len(s)>1))
    pt=lambda x:(100*x[1]/x[0],100*x[2]/x[0]); vv=[x for x in v.values() if x[0]]
    print('fewer than 100 people',sum(x[0]<100 for x in v.values()),'within 1 point of a limit',sum(abs(pt(x)[0]-17)<=1 or abs(pt(x)[1]-33)<=1 for x in vv))
    A=[x for x in vv if pt(x)[0]>17]; B=[x for x in vv if pt(x)[1]>33]; print('above a only-or-both',len(A),'above b',len(B),'SC majority villages not marked by both',sum(pt(x)[0]>50 and pt(x)[1]<=33 for x in vv))
    print('SC share of tehsil',100*tot[1]/tot[0],'ST',100*tot[2]/tot[0])
