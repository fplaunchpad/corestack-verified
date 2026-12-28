"""Changes one number of a valid input at a time and says for which numbers no valid change ever changed the output."""
import struct, subprocess, random, collections, pathlib, sys, itertools
P=pathlib.Path(sys.argv[1]); M=-1000000; T=pathlib.Path(sys.argv[0]).parent/'tmp'; T.mkdir(exist_ok=True); rng=random.Random(5)
def run(b):
    (T/'i').write_bytes(b); (T/'o').unlink(missing_ok=True); r=subprocess.run([P,T/'i',T/'o'],capture_output=True); return r.returncode, r.stdout, (T/'o').read_bytes() if (T/'o').exists() else None
def pack(e,h,d,a,g,ms): return struct.pack('<8q',e,h,d,*a)+b''.join(struct.pack('<3q',*x) for x in g)+b''.join(struct.pack(f'<{len(m)}i',*m) for m in ms)
cls=list(range(14))+[M]; tr=[0,1,M]
dom={182:[[0,10,51,52,61,120,185,200,220,300,M,-5]],206:[cls]*3,207:[tr],209:[cls],210:[[0,1,2,M]]*3,212:[[0,1,2,M],tr],213:[[0,1,2,3,4,5,M]]*2+[[-2,-1,0,1,2,3,4,5,M]],216:[cls],217:[tr],218:[[0,1,2,M]]*2}
def args(e):
    b=lambda:rng.randint(0,1)
    v=b()
    return {182:[0]*5,206:[v,v and b(),0,0,0],207:[rng.choice((4,8)),b(),b(),rng.choice((1,300,600)),rng.choice((10,20,45))*1000],209:[0,b(),b(),0,rng.choice((30,45,60))*1000],210:[v,0,0,0,0],212:[b(),b(),b(),0,0],213:[b(),b(),b(),0,0],216:[v,0,0,0,0],217:[rng.choice((4,8)),b(),b(),rng.choice((1,300,600)),0],218:[0]*5}[e]
avals={206:[[0,1],[0,1],[0],[0],[0]],207:[[4,8],[0,1],[0,1],[1,200,400,900,10**16],[1000,10000,30000,60000]],209:[[0],[0,1],[0,1],[0],[1000,20000,31000,70000]],210:[[0,1]]+[[0]]*4,212:[[0,1]]*3+[[0]]*2,213:[[0,1]]*3+[[0]]*2,216:[[0,1],[0,1]]+[[0]]*3,217:[[4,8],[0,1],[0,1],[1,200,400,900,10**16],[0]],218:[[0]]*5,182:[[0]]*5}
for e in dom:
    st=collections.defaultdict(collections.Counter)
    for n in range(12):
        h,d=rng.choice(((3,4),(4,3),(2,6),(5,5))); a=args(e); ground=e in(207,209,217)
        g=[[rng.choice((15000,20000,30000)),rng.choice((15000,20000,30000)),rng.choice((90,100,110))] for _ in range(h)] if ground else []
        w={207:[1,1,1,1,1,0,M],217:[1,1,1,0,M],209:[12]*8+[6,13,6,7,M,0]}.get(e)
        ms=[[rng.choice(w or v) for _ in range(h*d)] for v in dom[e]]; base=run(pack(e,h,d,a,g,ms)); assert base[0]==0,(e,a,base)
        def rec(k,b):
            r=run(b); st[k]['refused' if r[0]==2 else 'same' if r==base else 'changed' if r[0]==0 else 'ERROR']+=1
        for x in dom:
            if x!=e: rec('entry',pack(x,h,d,a,g,ms))
        for hh,dd in ((d,h),(h+1,d),(h,d+1),(1,h*d),(h*d,1)):
            if (hh,dd)!=(h,d): rec('H,D',pack(e,hh,dd,a,g,ms))
        for k in range(5):
            for v in sorted(set(avals[e][k]+[-1,2,3,10**17,2**60])):
                if v!=a[k]: aa=a[:]; aa[k]=v; rec(f'arg{k+1} '+('valid' if v in avals[e][k] else 'other'),pack(e,h,d,aa,g,ms))
        for r in range(len(g)):
            for k in range(3):
                for v in ((1000,12000,47000,1000000) if k<2 else (1,50,400,10**11)): gg=[x[:] for x in g]; gg[r][k]=v; rec('row '+'wha'[k],pack(e,h,d,a,gg,ms))
        for m,v in enumerate(dom[e]):
            for p in rng.sample(range(h*d),4):
                for x in v+[77777]:
                    if x!=ms[m][p]: mm=[q[:] for q in ms]; mm[m][p]=x; rec(f'map{m} '+('valid' if x!=77777 else '77777'),pack(e,h,d,a,g,mm))
    for k in sorted(st): print(e,k,dict(st[k]), '<-- never changes' if not st[k]['changed'] and not st[k]['refused'] else '')
