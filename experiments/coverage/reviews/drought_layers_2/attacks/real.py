import os
import json,math,subprocess,sys,os,tempfile
R=6371007.181; S=463312716527777750; X0=-20015109354*10**12; Y0=10007554677*10**12
def flat(lon,lat): f=math.radians(lat); return (round(R*math.radians(lon)*math.cos(f)*10**6)*10**9, round(R*f*10**6)*10**9)
def outline(g):
    ps=g['coordinates'] if g['type']=='MultiPolygon' else [g['coordinates']]
    return [[[flat(*c[:2]) for c in (r[:-1] if r[0]==r[-1] else r)] for r in p] for p in ps]
def nums(o): return [len(o)]+[v for p in o for v in [len(p)]+[w for r in p for w in [len(r)]+[c for q in r for c in q]]]
def ask(*qs):
    with tempfile.TemporaryDirectory() as t:
        open(t+'/i','w').write(''.join(' '.join(map(str,q))+'\n' for q in qs)); subprocess.run([P,t+'/i',t+'/o'],check=True,stdout=subprocess.DEVNULL); return [list(map(int,l.split())) for l in open(t+'/o')]
P=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../w/base/dl')
def grid(os_):
    E=[c for o in os_ for p in o for r in p for c in r]; c0=(min(c[0] for c in E)-X0)//S-2; c1=(max(c[0] for c in E)-X0)//S+3; r0=(Y0-max(c[1] for c in E))//S-2; r1=(Y0-min(c[1] for c in E))//S+3
    return X0+c0*S,Y0-r0*S,r1-r0,c1-c0
def pixels(os_,claim=0):
    x,y,d,a=grid(os_); r=ask([2,claim,S,x,y,d,a,len(os_)]+[v for o in os_ for v in nums(o)])[0]; assert r[0]==0,r; out=[];i=1
    for _ in os_: n=r[i+1]; out.append((r[i],r[i+2:i+2+n])); i+=2+n
    return out,(x,y,d,a)
def areas(os_): return [v/100 for v in ask([1,len(os_)]+[v for o in os_ for v in nums(o)])[0][1:]]
if __name__=='__main__':
    B=os.environ['REPO']+'/native/build/pipelines/B/'
    fs=json.load(open(B+'drought.chik_ballapur_chintamani_drought.json'))['features']; o=[outline(f['geometry']) for f in fs]
    a=areas(o); px,g=pixels(o); last,_=pixels(o,1); pa=(S/1e15)**2
    print(len(o),'watersheds; touched only',sum(t for t,_ in px),'; each and last differ for',sum(p!=q for p,q in zip(px,last)))
    print('MODIS area / area_in_ha: ',*[round(f(v/1e4/f_['properties']['area_in_ha'] for v,f_ in zip(a,fs)),4) for f in (min,max)])
    rows=sorted((len(p),round(v/1e4,1),round(len(p)*pa/v-1,3),f['properties']['uid'],t) for (t,p),v,f in zip(px,a,fs)); print(rows[:12],rows[-2:])
    dev=sorted(abs(r[2]) for r in rows); print('pixels times their area against the area: median',dev[57],'worst',dev[-1]); print('pixels in two watersheds',sum(len(p) for _,p in px)-len({q for _,p in px for q in p}))
