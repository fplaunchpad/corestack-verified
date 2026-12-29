"""grid.py EXE...: refusals and reasons, each fault with each choice of the other arguments, each pair of faults in both orders, against third.py"""
import sys,itertools,random,subprocess,pathlib,tempfile
sys.path.insert(0,str(pathlib.Path(__file__).parent)); import third as t
M=None;E9,E12=10**9,10**12
def flat(q):
    o=[q['k']]
    def ts(): return [len(q['t'])]+[z for v,m,a in q['t'] for z in (v,m,len(a),*a)]
    def bd(b): x,l,n=b; return [x,len(l)]+[z for k in l for z in k]+([0] if n is None else [1,*n])
    if q['k']==1: return o+ts()
    if q['k']==2: return o+list(q['ab'])+bd(q['b'][0])
    if q['k']==3: return o+[q['kind'],q['below'],q['zero'],*q['ab']]+ts()+bd(q['b'][0])+bd(q['b'][1])
    return o+[q['below'],*q['ab'],*q['po']]+ts()+[len(q['b'])]+[z for w,b in zip(q['w'],q['b']) for z in (w,*bd(b))]
T=lambda **k:k
# a fault: (name, function on a question; returns None when it does not fit)
def deep(q): return {**q,'t':[(v,m,list(a)) for v,m,a in q['t']],'b':[(x,list(l),None if n is None else list(n)) for x,l,n in q['b']],'w':list(q['w'])}
F=[]
def fault(name):
    def d(f): F.append((name,f)); return f
    return d
for bad in (-1,65536):
    for i in range(4):
        def fv(q,i=i,bad=bad):
            if i>=len(q['t']): return
            v,m,a=q['t'][i]; q['t'][i]=(bad,m,a); return q
        def fm(q,i=i,bad=bad):
            if i>=len(q['t']): return
            v,m,a=q['t'][i]; q['t'][i]=(v,bad,a); return q
        def fa(q,i=i,bad=bad):
            if i>=len(q['t']) : return
            v,m,a=q['t'][i]; q['t'][i]=(v,m,(a+[bad])[-16:]); return q
        F+=[(f'v{i}={bad}',fv),(f'mask{i}={bad}',fm),(f'allowed{i}={bad}',fa)]
for i in range(4):
    for n in (0,17):
        def fl(q,i=i,n=n):
            if i>=len(q['t']): return
            v,m,a=q['t'][i]; q['t'][i]=(v,m,[0]*n); return q
        F.append((f'allowed{i} has {n}',fl))
@fault('five tests')
def _(q): 
    if q['k']==2: return
    q['t']=(q['t']+[(0,1,[0])]*5)[:5]; return q
for j in (0,1,-1):
    def lines4(q,j=j):
        if not q['b'] or j>=len(q['b']): return
        x,l,n=q['b'][j]; q['b'][j]=(x,(l+[(0,1,0,1)]*4)[:4],n); return q
    F.append((f'4 lines, band {j}',lines4))
    for bad in (-E9-1,E9+1):
        def fx(q,j=j,bad=bad):
            if not q['b'] or j>=len(q['b']): return
            x,l,n=q['b'][j]; q['b'][j]=(bad,l,n); return q
        F.append((f'x={bad}, band {j}',fx))
    for pos,bad in ((1,0),(1,E9+1),(2,-E12-1),(2,E12+1),(3,0),(3,E9+1)):
        for w in (0,-1):
            def fk(q,j=j,pos=pos,bad=bad,w=w):
                if not q['b'] or j>=len(q['b']) or not q['b'][j][1]: return
                x,l,n=q['b'][j]; k=list(l[w]); k[pos]=bad; l[w]=tuple(k); q['b'][j]=(x,l,n); return q
            F.append((f'line {w} [{pos}]={bad}, band {j}',fk))
    for n_ in ((-E12-1,0,1),(0,E12+1,1),(0,1,0),(0,1,E9+1),(1,0,1),(E12+1,E12+1,1),(-E12-1,-E12-1,1)):
        def fn(q,j=j,n_=n_):
            if not q['b'] or j>=len(q['b']): return
            x,l,n=q['b'][j]; q['b'][j]=(x,l,list(n_)); return q
        F.append((f'limits {n_}, band {j}',fn))
for i,bad in ((0,0),(0,E9+1),(1,0),(1,E9+1)):
    def fs(q,i=i,bad=bad):
        if q['ab'] is None: return
        s=list(q['ab']); s[i]=bad; q['ab']=tuple(s); return q
    F.append((f'scale{i}={bad}',fs))
for n in (0,9):
    def fb(q,n=n):
        if q['k']!=4: return
        q['b']=(q['b']*9)[:n]; q['w']=(q['w']*9)[:n]; return q
    F.append((f'{n} bands',fb))
for i,bad in ((0,-E12-1),(0,E12+1),(1,0),(1,E9+1)):
    def fp(q,i=i,bad=bad):
        if q['k']!=4: return
        s=list(q['po']); s[i]=bad; q['po']=tuple(s); return q
    F.append((f'plus/over{i}={bad}',fp))
for j in (0,-1):
    for bad in (-E9-1,E9+1):
        def fw(q,j=j,bad=bad):
            if not q['w']: return
            q['w'][j]=bad; return q
        F.append((f'w{j}={bad}',fw))
def bases():
    TS=([],[(0,1,[0])],[(M,1,[0])],[(1,1,[0])],[(M,0,[0]),(1,1,[0])],[(5,65535,[5,0]),(0,0,[0]),(M,63,[0]),(8,24,[0])],[(65535,65535,[65535]*16)]*4)
    BS=[(5,[],None),(M,[],None),(M,[(0,1,0,1)],[0,1,1]),(M,[(1,2,3,4),(0,1,0,7)],None),(-3,[(1,2,3,4)],None),(7,[(0,1,0,2)],[0,1,1]),(E9,[(1,1,-E12,E9)]*3,[-E12,E12,1]),(-E9,[(0,E9,E12,E9)]*3,[-E12,E12,E9]),(0,[],[0,0,1])]
    for ts in TS: yield dict(k=1,t=ts,b=[],w=[],ab=None)
    for b in BS:
        for ab in ((1,1),(10**6,1),(1,E9),(E9,E9)): yield dict(k=2,t=[],b=[b],w=[],ab=ab)
    for ts in TS:
        for b1,b2 in itertools.product(BS,repeat=2):
            for kind in (1,2,3,4):
                for use in (0,1): yield dict(k=3,kind=kind,below=use,zero=(kind+use)%2,ab=(10**6,1),t=ts,b=[b1,b2],w=[])
        for bs in [[b] for b in BS]+[[b,BS[0]] for b in BS]+[[BS[4],b] for b in BS]+[BS[:8]]:
            for use in (0,1):
                for w0 in (0,-1,E9): yield dict(k=4,below=use,ab=(1,1),po=(0,1),t=ts,b=bs,w=[w0]*len(bs))
def questions(seed=1,pairs=60000):
    r=random.Random(seed); B=list(bases()); out=[]
    for b in B: out.append(('none',flat(deep(b))))
    for b in B:
        fs=F if b['k'] in (1,2) else r.sample(F,14)
        for n,f in fs:
            q=f(deep(b))
            if q: out.append((n,flat(q)))
    # each single fault on every kind once at least, and pairs in both orders
    byk={k:[b for b in B if b['k']==k] for k in (1,2,3,4)}
    for k in byk:
        for n,f in F:
            for b in r.sample(byk[k],min(40,len(byk[k]))):
                q=f(deep(b)); 
                if q: out.append((n,flat(q)))
    for _ in range(pairs):
        b=r.choice(byk[r.choice((1,2,3,4,4))]); f,g=r.sample(F,2); q=f[1](deep(b)); q=q and g[1](q)
        if q: out.append((f[0]+' + '+g[0],flat(q)))
    return out
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def run(exe,qs):
    with tempfile.TemporaryDirectory() as d:
        a,b=pathlib.Path(d,'a'),pathlib.Path(d,'b'); a.write_text(''.join(text(q)+'\n' for q in qs)); subprocess.run([exe,a,b],check=True,capture_output=True); return b.read_text().split('\n')[:-1]
if __name__=='__main__':
    qs=questions(); want=[t.ans(q) for _,q in qs]; near=[len(w)==4 and q[0]!=1 for (_,q),w in zip(qs,want)]; want=[w[:3] if x else w for w,x in zip(want,near)]
    import collections; c=collections.Counter(w[0] for w in want); print(len(qs),'questions; first word',dict(sorted(c.items())))
    for exe in sys.argv[1:]:
        got=run(exe,[q for _,q in qs]); bad=[(n,text(q),g,text(w)) for (n,q),w,g,x in zip(qs,want,got,near) if g!=text(w) and not (x and g=='0 M 8')]
        bad.sort(key=lambda b:len(b[1])); print(exe.split('/')[-1],len(bad),'differ'); [print('  ',b) for b in bad[:3]]
