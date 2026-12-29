"""compare.py PROGRAM SEED N : own.py against the program. Base questions, then none, one or two arguments set to a value at or over an end of its range."""
import random,sys,subprocess,tempfile,pathlib,collections,copy
from own import *
def base(r):
    w=r.choice(['one','months','year','steps']); start=r.choice([0,r.randint(0,60),r.randint(0,84005),83900])
    if w=='one': a=start; wy=('one',a,min(84005,a+r.randint(0,40)))
    elif w=='months': y=r.choice([1970,1972,2000,2100,2199]); wy=('months',y,r.randint(1,10),r.choice([1,1,2])); start=first(y,wy[2])
    elif w=='year': y=r.choice([1970,1999,2099,2198]); wy=('year',y); start=first(y,7)
    else: wy=('steps',start,min(84005,start+r.randint(0,60)),r.randint(1,30),r.randint(1,40),r.choice(['cut','whole','fit']))
    if w=='steps' and wy[5]=='whole' and start>83800: wy=('steps',start-400,start-350,9,12,'whole')
    M=lambda v:None if r.random()<.2 else v
    size=r.choice([2,10,1000,40000]); near0=max(0,start-10)
    if r.random()<.6:
        st=r.choice([('nothing',),('difference',r.choice(['none','zero'])),('speed',),('valid',-3,size//2)]); z=r.choice([0,330,-300,840,-720])
        two=st[0] in('difference','speed'); im=[]
        for _ in range(r.choice([0,1,2,3,5,9])):
            t=max(0,min(10**13,(near0+r.randint(0,45))*D-z*60000+r.choice([0,-1,1,D//2]))); im.append((t,M(r.randint(-2,size)),M(r.randint(-2,size))) if two else (t,M(r.randint(-size,size))))
        other=None
        if r.random()<.4: other=dict(zip(('from','to'),sorted((near0,min(84005,near0+r.randint(0,60)))))); other.update(what=r.choice(W[2:]),p=r.choice([0,50,95,100,r.randint(0,100)]),limit2=r.choice([None,r.randint(-5,size)]))
        return dict(kind=10,way=wy,zone=z,step=st,what=r.choice(W),p=r.choice([0,50,95,100,r.randint(0,100)]),limit2=None if other else r.choice([None,r.randint(-size,size)]),other=other,empty=[r.choice(['none','zero']) for _ in range(3)],a=r.choice([1,2,100000]),b=r.choice([1,10,7,100000]),images=im)
    m=r.choice([1,1,2,3]); im=[]; d=near0
    for _ in range(r.choice([0,1,2,4,6])):
        s=r.randint(1,8)
        if d>84005: break
        im.append((d,s,[M(r.randint(-size,size)) for _ in range(m)])); d+=s+r.choice([0,0,1,5])
    return dict(kind=11,way=wy,step=r.choice([('nothing',),('valid',-3,size//2)]),by=r.choice(['start','days']),what=r.choice(['total','mean']),least=r.choice([1,2,20,366]),a=r.choice([1,2,1000]),b=r.choice([1,10,7]),a2=r.choice([1,3,1000]),b2=r.choice([1,10,9]),weights=[r.choice([1,3,10**12,r.randint(1,99)]) for _ in range(m)],images=im)
def ends(r,lo,hi): return r.choice([lo,lo-1,hi,hi+1])
def fault(q,r):
    """one argument at an end of its range or one over it"""
    k=q['kind']; c=['way']*4+['a','b','step','image','image','v','v']+(['zone','limit','p','other','otherl','otherp'] if k==10 else ['a2','b2','least','weight','order'])
    x=r.choice(c); im=q['images']; w=list(q['way'])
    if x=='way':
        if w[0]=='one': i=r.choice([1,2]); w[i]=ends(r,0,84005) if r.random()<.7 else w[3-i]+(1 if i==1 else -1)
        elif w[0]=='months':
            i=r.choice([1,2,3]); w[i]=ends(r,*[(1970,2199),(1,12),(1,1000)][i-1])
            if i==1 and r.random()<.5: w[1]=2199; w[2]=r.choice([11,12,10]); w[3]=r.choice([1,2])
        elif w[0]=='year': w[1]=r.choice([1969,1970,2198,2199,2200])
        else:
            i=r.choice([1,2,3,4,5])
            if i<3: w[i]=r.choice([ends(r,0,84005),w[3-i]+(1 if i==1 else -1)])
            elif i<5: w[i]=ends(r,1,366)
            else: w[3]=1; w[2]=w[1]+r.choice([998,999,1000]); w[5]=r.choice(['fit','cut','whole'])
        q['way']=tuple(w)
    elif x in('a','b','a2','b2'): q[x]=ends(r,1,100000)
    elif x=='least': q[x]=ends(r,1,366)
    elif x=='zone': q[x]=ends(r,-720,840)
    elif x=='p': q['p']=ends(r,0,100)
    elif x=='limit' and not q['other']: q['limit2']=ends(r,-2*BIG,2*BIG)
    elif x=='step' and q['step'][0]=='valid': q['step']=('valid',*r.choice([(-BIG,BIG),(-BIG-1,0),(0,BIG+1),(1,0),(0,0),(BIG,BIG),(BIG+1,BIG+2),(-BIG,-BIG)]))
    elif x.startswith('other') and q['other']:
        o=q['other']
        if x=='other': i=r.choice(['from','to']); o[i]=ends(r,0,84005) if r.random()<.6 else (o['to']+1 if i=='from' else o['from']-1)
        elif x=='otherl': o['limit2']=ends(r,-2*BIG,2*BIG)
        else: o['p']=ends(r,0,100)
    elif x=='weight': q['weights'][r.randrange(len(q['weights']))]=ends(r,1,10**12)
    elif im:
        i=r.randrange(len(im)); j=list(im[i])
        if k==10:
            if x=='image': j[0]=ends(r,0,10**13)
            elif x=='v': n=r.randint(1,len(j)-1); m=5*10**8 if q['step'][0]=='speed' else BIG; j[n]=ends(r,-m,m)
        else:
            if x=='image': n=r.choice([0,1]); j[n]=ends(r,*[(0,84005),(1,8)][n])
            elif x=='v': n=r.randrange(len(j[2])); j[2]=list(j[2]); j[2][n]=ends(r,-10**6,10**6)
            elif x=='order' and i: j[0]=im[i-1][0]+im[i-1][1]-r.choice([0,1])
        im[i]=tuple(j)
def questions(seed,n):
    r=random.Random(seed)
    for _ in range(n):
        q=base(r)
        for _ in range(r.choice([0,0,1,1,2,2,3])): fault(q,r)
        yield q
def edges():
    """lists at the ends of their sizes, and scale-sized cases"""
    b=dict(kind=10,way=('steps',0,4,2,2,'cut'),zone=0,step=('nothing',),what='count',p=0,limit2=None,other=None,empty=['none']*3,a=1,b=1)
    for n in (10_000,10_001): 
        for o in (None,dict(what='mean',p=0,limit2=None)):
            for day in (0,3,4,9):
                q=dict(b,images=[(day*D+i,1) for i in range(n)]); 
                if o: q['other']=dict(o,**{'from':3,'to':10})
                yield q
    for end in('cut','whole','fit'): yield dict(b,way=('steps',0,3,2,3,end),images=[(2*D+i,1) for i in range(10_001)])   # the crowded window is left out by fit
    for n in (99_999,100_000,100_001): yield dict(b,images=[(500*D+i,1) for i in range(n)])
    m=dict(kind=11,way=('one',0,31),step=('nothing',),by='days',what='mean',least=1,a=1,b=1,a2=1,b2=1)
    for n in (999,1000,1001): yield dict(m,weights=[1],images=[(i,1,[i]) for i in range(n)])
    for n in (0,1,999,1000,1001): yield dict(m,weights=[1]*n,images=[(0,8,[8]*n)])
    for n in (999,1000,1001): yield dict(m,way=('months',1970,1,n),weights=[1],images=[(0,8,[8])]); yield dict(b,way=('months',1970,1,n),images=[])
def run(prog,qs,show=5):
    with tempfile.TemporaryDirectory() as d:
        a,b=pathlib.Path(d)/'i',pathlib.Path(d)/'o'; a.write_text(''.join(text(line(q))+'\n' for q in qs)); subprocess.run([prog,a,b],check=True,capture_output=True); got=b.read_text().split('\n')[:-1]
    assert len(got)==len(qs); cnt=collections.Counter(); bad=[]
    for q,g in zip(qs,got):
        w=text(answer(q)); cnt[q['kind'],w if ' ' not in w else 'answered']+=1
        if w!=g: bad.append((len(text(line(q))),text(line(q)),w,g))
    bad.sort(); return cnt,bad
if __name__=='__main__':
    qs=list(edges())+list(questions(int(sys.argv[2]),int(sys.argv[3]))); cnt,bad=run(sys.argv[1],qs)
    if len(sys.argv)<5: print(sorted(cnt.items()))
    print(len(bad),'of',len(qs),'differ')
    for n,l,w,g in bad[:3]: print('  in   ',l[:260],'\n  right',w[:160],'\n  got  ',g[:160])
