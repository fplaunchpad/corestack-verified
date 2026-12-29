"""Real input: fortnights of 114 watersheds, water bodies. Run through the proved program. python seasons_water.py (needs places_env for shapely)"""
import os
import sys,json,struct,datetime,collections,pathlib,statistics as S,math
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent)); from works_census import ask,run,M,P
I=os.environ['REPO']+'/native/build/inputs/'
v=struct.unpack('<%di'%(114*234*5),open(I+'published_fortnight.bin','rb').read()); at=lambda w,f,q:v[(w*234+f)*5+q]
day0=datetime.date(2017,7,1); D=[day0+datetime.timedelta(14*f) for f in range(234)]
def season(q,put,take):
    r=run(*[ask(4,[2017,2025,put,take,1],[[D[f].year,D[f].month,D[f].day,14,at(w,f,q)] for f in range(234)]) for w in range(114)]); assert all(x[0]==0 for x in r)
    return [[x[1+6*k:7+6*k] for k in range(27)] for x in r]
N=['kharif','rabi','zaid']; mean=lambda l:sum(l)/len(l)/1000
a=season(0,0,0); b=season(0,1,0)
for k in range(27): print(2017+k//3,N[k%3],'start %.1f'%mean([x[k][0] for x in a]),'days %.1f'%mean([x[k][0] for x in b]),'k n days',a[0][k][2:],b[0][k][2:])
c=[abs(a[w][k][0]-b[w][k][0]) for w in range(114) for k in range(0,27,3)]; print('kharif rain differs start/days: mean %.1f max %.1f mm'%(mean(c),max(c)/1000))
# G: last and sum, and where the last fortnight of a season ends
g=season(4,0,1); gs=season(4,0,0); print('G kharif 2024: last %.1f sum %.1f mm'%(mean([x[21][0] for x in g]),mean([x[21][0] for x in gs])))
ends=[(2017+y, (max(d for d in D if d<datetime.date(2017+y,11,1))+datetime.timedelta(13)).isoformat()) for y in range(9)]; print('last fortnight of kharif ends',ends)
G=lambda w,f:at(w,f,4)
diff=[]
for y in range(9):
    f=max(f for f in range(234) if D[f]<datetime.date(2017+y,11,1)); over=(D[f]+datetime.timedelta(14)-datetime.date(2017+y,11,1)).days
    for w in range(114): diff.append(abs(G(w,f)-(G(w,f-1)+(G(w,f)-G(w,f-1))*(14-over)/14))/1000)
print('storage "at the end of kharif" against the share of days: mean %.1f max %.1f mm'%(S.mean(diff),max(diff)))
# water bodies: areas of a watershed as stats_generator makes them, shares by year, mean of years, then trend by Mann-Kendall
Y=['%d-%d'%(y,y+1) for y in range(17,26)]; T=collections.defaultdict(lambda:[[0,0,0] for _ in Y]); num=collections.Counter()
for f in json.load(open(P+'A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features']:
    p=f['properties']; u=(p['mws_uid_list'] or '').split('|')
    for x in u:
        num[x]+=1
        for i,y in enumerate(Y):
            t=T[x][i]; o=p['area_ored'] or 0; t[0]+=(p['area_'+y] or 0)/len(u); t[1]+=o*(p['kr_'+y] or 0)/100/len(u); t[2]+=o*(p['krz_'+y] or 0)/100/len(u)
def trend(l):
    n=len(l); s=sum((l[j]>l[i])-(l[j]<l[i]) for i in range(n) for j in range(i+1,n)); var=(n*(n-1)*(2*n+5)-sum(c*(c-1)*(2*c+5) for c in collections.Counter(l).values()))/18
    z=0 if s==0 or var==0 else (abs(s)-1)/math.sqrt(var); return 0 if z<=1.959964 else (1 if s>0 else -1)
rows=[];name=[];over=0
for u,t in sorted(T.items()):
    r=[x[1]/x[0] for x in t if x[0]>0]; z=[x[2]/x[0] for x in t if x[0]>0]
    f=lambda l:M if not l else math.floor(1e6*sum(l)/len(l)+.5)
    over+=(f(r)>10**6); rows.append([min(f(r),10**6),min(f(z),10**6),trend([round(x[0],2) for x in t])]); name.append(u)
q=run(ask(7,[300000],rows))[0]; s=[(q[1+4*i],q[3+4*i]) for i in range(len(rows))]; print('watersheds with water',len(rows),'scores',collections.Counter(s),'shares above 1 cut:',over)
fish=[i for i,x in enumerate(s) if x[1]==1]; print('good for fish: mean water area ha',[(name[i],round(sum(x[0] for x in T[name[i]])/9,2),num[name[i]]) for i in fish][:20]); print('below 1 ha',sum(sum(x[0] for x in T[name[i]])/9<1 for i in fish),'dry years in zaid (share<=0.05) in the good ones',sum(any(x[2]<=.05*x[0] for x in T[name[i]]) for i in fish),'of',len(fish))
print('trends',collections.Counter(r[2] for r in rows))
