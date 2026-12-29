"""chance.py N EXE...: model.py's own random questions replaced by mine, small numbers, against third.py; prints the shortest difference"""
import sys,random; import pathlib; sys.path.insert(0,str(pathlib.Path(__file__).parent)); import third as t, grid as g
r=random.Random(77); M=None; E9,E12=10**9,10**12
def band():
    l=[(r.randint(0,1),*r.choice([(1,0,r.choice([1,2,4,10,10**4])),(275,-2*10**6,10**7),(r.randint(1,4),r.randint(-5,5),r.randint(1,4)),(r.randint(1,E9),r.randint(-E12,E12),r.randint(1,E9)),(104011,861,10**5)])) for _ in range(r.choice([0,0,1,1,2,3]))]
    x=r.choice([r.randint(-4,4)]*4+[r.randint(-E9,E9),r.randint(0,65535),M if r.random()<.2 else 3]); lo=r.randint(-4,2)
    return x,l,r.choice([None,None,None,[lo,lo+r.randint(0,6),r.randint(1,3)],[0,1,1]])
def test():
    v=r.choice([r.randint(0,65535),1<<r.randint(0,15),r.randint(0,40),M if r.random()<.15 else 0]); m=r.choice([1<<r.randint(0,15),63,2072,3072,31,65535,1031,r.randint(0,65535),0]); a=[0] if r.random()<.6 else [r.choice([0,3,(v or 0)&m,r.randint(0,65535)]) for _ in range(r.choice([1,2,3,15,16]))]
    return v,m,a
def q():
    k=r.choice([1,2,3,3,3,4,4]); ts=[test() for _ in range(r.choice([0,0,0,0,1,1,2,3,4]))]; ab=r.choice([(1,1),(1,2),(2,1),(10**6,1),(3,2),(r.randint(1,E9),r.randint(1,E9))])
    if k==1: return dict(k=1,t=ts or [test()],b=[],w=[],ab=None)
    if k==2: return dict(k=2,t=[],b=[band()],w=[],ab=ab)
    if k==3: return dict(k=3,kind=r.randint(1,4),below=r.choice([0,1,1]),zero=r.randint(0,1),ab=ab,t=ts,b=[band(),band()],w=[])
    n=r.choice([1,1,2,3,8]); return dict(k=4,below=r.choice([0,1,1]),ab=ab,po=(r.choice([0,r.randint(-9,9),r.randint(-E12,E12)]),r.choice([1,2,3,1016,r.randint(1,E9)])),t=ts,b=[band() for _ in range(n)],w=[r.choice([0,1,-1,2,r.randint(-E9,E9)]) for _ in range(n)])
if __name__=='__main__':
    qs=[g.flat(q()) for _ in range(int(sys.argv[1]))]; want=[t.ans(x) for x in qs]; import collections; print(len(qs),dict(sorted(collections.Counter(str(w[0]) if len(w)==1 else 'clear '+str(w[1]) if x[0]==1 else 'reason '+str(w[2]) for x,w in zip(qs,want)).items())))
    for exe in sys.argv[2:]:
        got=g.run(exe,qs); bad=sorted(((g.text(a),b,g.text(w[:3] if x4 else w)) for a,w,b in zip(qs,want,got) for x4 in [a[0]!=1] if b!=g.text(w[:3] if x4 else w) and not(len(w)==4 and b=='0 M 8')),key=lambda b:len(b[0])); print(exe.split('/')[-1],len(bad),'differ'); [print('  ',b) for b in bad[:3]]
