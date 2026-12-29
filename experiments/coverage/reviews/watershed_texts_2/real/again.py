import json,math
B='native/build/'; load=lambda p:{f['properties']['uid']:f['properties'] for f in json.load(open(B+p))['features']}
g=load('pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'); d=load('pipelines/B/drought.chik_ballapur_chintamani_drought.json'); df=load('change-data/published/Deforestation.json')
num=lambda x:0 if x is None else float(x)
rec=lambda u,y:json.loads(g[u][f'{y}_{y+1}'])
print(len(g),len(d),len(df), rec(next(iter(g)),2020))
neg=pos=both=fall=fallpos=0; more=n=wet_med=0
for u in g:
    ch=[float(rec(u,y)['DeltaG']) for y in range(2017,2025)]; s=sum(ch); l3=ch[5]+ch[6]+ch[7]
    pos+=s>0; neg+=l3<0; both+=s>0 and l3<0
    lev=[]; t=0
    for c in ch: t+=c; lev.append(t)
    k=sum((lev[j]>lev[i])-(lev[j]<lev[i]) for i in range(8) for j in range(i)) *-1
    z=(abs(k)-1)/math.sqrt(8*7*21/18); f=k!=0 and z>1.96
    # sign: later minus earlier
    late=sum((lev[j]>lev[i])-(lev[j]<lev[i]) for j in range(8) for i in range(j))
    if f and late<0: fall+=1; fallpos+=s>0
    dry=[y for y in range(2017,2025) if num(d[u].get(f'number_of_weeks_in_moderate_drought_{y}'))+num(d[u].get(f'number_of_weeks_in_severe_drought_{y}'))>=5]
    if dry:
        R={y:float(rec(u,y)['Precipitation']) for y in range(2017,2025)}; o=[R[y] for y in R if y not in dry]; n+=1; more+=sum(R[y] for y in dry)/len(dry)>sum(o)/len(o)
print('sum>0',pos,'last three<0',neg,'both',both,'| falling level',fall,'of them sum>0',fallpos,'| dry years',n,'wetter',more)
print('alert >=20 ha',sum(df[u]['total_def']>=20 for u in df),'>20',sum(df[u]['total_def']>20 for u in df),'of',len(df))
