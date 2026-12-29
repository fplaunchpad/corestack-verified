"""my_rule.py and my own drought classes against the built programs. compare_mine.py [WHOLE_RUN] [SOURCE_RUN] [WATERSHEDS]"""
import sys,os,json,random,subprocess,tempfile,pathlib,collections; from fractions import Fraction as F
import numpy as np
from my_rule import season
O=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(O/'base/native/source/whole'))
def classes(rain,nor,spi,kn,vci,mai,on,sown,usual):
    """From the words of drought_spec: one year; weeks 19..43."""
    def dry(w): return rain[w-1]>=0 and nor[w-1]>=0 and 2*rain[w-1]<nor[w-1]
    land=0
    if sown is not None and usual: 
        q=F(sown,usual); land=2 if q<=F(3,4) else 1 if q<F(17,20) else 0
    start=None if on<0 or on>43 else max(19,on); win=[]
    for w in range(19,41):
        k=w-19; r=rain[w-1:w+3]; n=nor[w-1:w+3]
        fire=all(dry(x) for x in range(w,w+4)) or (min(r)>=0 and min(n)>=0 and sum(n)>0 and 10*sum(r)<=4*sum(n)) or (kn[k]==1 and spi[k]<-15000)
        g=0 if vci[k]<0 else 2 if vci[k]<4000 else 1 if vci[k]<6000 else 0
        m=0 if mai[k]<0 else 2 if mai[k]<=5000 else 1 if mai[k]<=7500 else 0
        s=[g,m,land]
        c=0 if start is None or w<start or not fire else 3 if s.count(2)>=2 and 0 not in s else 2 if 3-s.count(0)>=2 else 1
        win.append(c)
    return win,[max([win[x-19] for x in range(w-3,w+1) if 19<=x<=40] or [0]) for w in range(19,44)]
def weather(g):
    n=22
    nor=[g.choice([-1,1000,2000,3000]) if g.random()<.02 else g.randint(1000,3000) for _ in range(52)]; d=g.choice([.2,.5,1])
    rain=[-1 if g.random()<.01 else int(x*d*g.random()*1.3) if x>0 else 0 for x in nor]
    lv=lambda a: [g.choice(a) for _ in range(n)]
    return dict(rain=rain,normal=nor,spi=lv([-20000,-15001,-15000,0]),spi_known=lv([0,1,1]),vci=lv([-1,3999,4000,5999,6000]),mai=lv([-1,5000,5001,7500,7501]),onset=g.choice([-1,10,19,22,30,43,44]))
def make(g):
    """1 to 3 pixels in a small window (sometimes more), 8 to 16 years, many gaps. A value of None is a place beyond the map."""
    years=g.randint(8,16); h,w=g.randint(1,3),g.randint(1,3); all_=[(r,c) for r in range(h) for c in range(w)]
    px=g.sample(all_,min(len(all_),g.choice([1,1,2,2,3,3,6]))); gap=g.choice([0,.02,.05,.1,.3]); late=g.choice([0,0,.3])
    ground=[g.choice([1,2,10**6,g.randint(1,10**7),2*10**9]) for _ in range(h)]
    crop=g.choice([.3,.8,.97]); v={}
    for p in px: v[p]=[g.choice([0,14,77,253,255]) if g.random()<(late if j>7 and late else gap) else g.choice([8,10,11]) if g.random()<crop else g.choice([1,2,3,4,5,6,7,9,12,13]) for j in range(years)]
    return years,h,w,ground,v,[weather(g) for _ in range(years)]
def expect(case):
    years,h,w,ground,v,W=case; px=[(ground[p[0]],x) for p,x in v.items()]; out=[]
    for j in range(years):
        s,u,l,e=season(px,j); out.append(([-1 if s is None else s,-1 if u is None else u,l,e],*classes(*(W[j][k] for k in KEYS),s,u)))
    return out
KEYS=('rain','normal','spi','spi_known','vci','mai','onset')
seen=collections.Counter(); wrong=[]
def check(tag,case,o,i):
    want=expect(case); seen[tag+' watersheds']+=1
    assert o['ok'],(tag,i)
    for j,(a,win,lab) in enumerate(want):
        seen[tag+' seasons']+=1; seen['part common']+=0<a[2]<a[3]; seen['no common']+=a[2]==0; seen['usual 0']+=a[1]==0; seen['after 2024']+=j>7
        for c in lab: seen[f'class {c}']+=1
        got=(o['compared'][j],o['drought'][j]['windows'],o['drought'][j]['labels'])
        if got!=(a,win,lab): wrong.append((tag,i,2017+j,got[0],a,got[1:]!=(win,lab)))
def whole(run,cases):
    by=collections.defaultdict(list)
    for i,c in enumerate(cases): by[c[0]].append((i,c))
    for years,l in by.items():
        with tempfile.TemporaryDirectory(dir=O) as t:
            d=pathlib.Path(t); at=0; W=[]; ids=[]
            with open(d/'px.bin','wb') as f:
                for i,(y,h,w,ground,v,_) in l:
                    for j in range(y): f.write(bytes(v[r,c][j] if (r,c) in v else 254 for r in range(h) for c in range(w)))
                    ids.append(f'{i:05}'); W.append(dict(uid=ids[-1],row=0,col=0,width=w,at=at,ground=ground)); at+=y*h*w
            (d/'manifest.json').write_text(json.dumps(dict(watersheds=ids)))
            (d/'px.json').write_text(json.dumps(dict(x=0,y=0,dx=1,dy=1,w=1,h=1,years=list(range(2017,2017+years)),windows=W),separators=(',',':')))
            for k in KEYS:
                a=np.array([[np.atleast_1d(c[5][j][k]) for _,c in l] for j in range(years)],dtype='<i4') # year, zone, week
                a.transpose(0,2,1).tofile(d/{'rain':'week_rain.bin','normal':'week_normal.bin','onset':'onset_week.bin'}.get(k,k+'.bin'))
            subprocess.run([run,d/'px','-',d,'1',d/'out.json'],check=True,stdout=subprocess.DEVNULL); out=json.loads((d/'out.json').read_text())
        for i,c in l: check('whole',c,out[f'{i:05}'],i)
def source(run,cases):
    """The outline is the ring round each pixel. The maps may end before the last row or column: those places are beyond the map."""
    js=[]; used=[]
    for i,(years,h,w,ground,v,W) in enumerate(cases):
        cut=random.Random(i); H=h if cut.random()<.7 else max(1,h-1); X=w if cut.random()<.7 else max(1,w-1)
        v={p:(x if p[0]<H and p[1]<X else [None]*years) for p,x in v.items()}
        box=lambda r,c:[[[f'{c}/1',f'{9-r}/1'],[f'{c+1}/1',f'{9-r}/1'],[f'{c+1}/1',f'{8-r}/1'],[f'{c}/1',f'{8-r}/1']]]
        fr=['0/1','9/1','1/1','1/1']; sheet=dict(frame=['0/1','9/1','9/1','9/1'],row=0,col=0,across=1,cells=[[2]])
        fill=lambda r,c,j: v[r,c][j] if (r,c) in v else cut.choice([0,8,9])
        js.append(dict(name='a',outline=[box(*p) for p in v],covers=[dict(year=2017+j,frame=fr,across=X,down=H,bytes=[fill(r,c,j) for r in range(H) for c in range(X)]) for j in range(years)],
          soil=sheet,slope=sheet,starts=[0],middles=[10000],ground=dict(frame=fr,first=0,cm2=ground),
          climate=dict(name='a',rain=[0]*19,et=[0],weather={k:sum([list(np.atleast_1d(W[j][k]).tolist()) for j in range(years)],[]) for k in KEYS})))
        used.append((years,h,w,ground,v,W))
    with tempfile.TemporaryDirectory(dir=O) as t:
        p=pathlib.Path(t)/'c.json'; p.write_text(json.dumps(js)); r=subprocess.run([run,'cases',p],capture_output=True,text=True,check=True).stdout.splitlines()
    assert len(r)==len(js)
    for i,(c,l) in enumerate(zip(used,r)): check('source',c,json.loads(l),i)
if __name__=='__main__':
    a=sys.argv; n=int(a[3]) if len(a)>3 else 1500; g=random.Random(7); cases=[make(g) for _ in range(n)]
    if a[1]!='-': whole(a[1],cases)
    if a[2]!='-': source(a[2],cases)
    print(dict(seen)); print(len(wrong),'seasons differ',wrong[:3]); sys.exit(bool(wrong))
