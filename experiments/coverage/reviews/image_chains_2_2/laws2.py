"""Two laws more, asked of the 20 changes: scene_adds with has_figure (more_laws.ml), and copies: a question of side 1 whose numbers stand side x side times has the same answer."""
import signal,random,collections; signal.alarm(590)
import alike as A, quest, own
from fractions import Fraction as F
def build(q,sc=None,we=None,side=None,a=None,b=None):
    way,w5,right,up,short,sa,sb,sd,s0,w0,tr=q; sc=s0 if sc is None else sc; we=w0 if we is None else we
    l=[way,*w5,right,up,short,a or sa,b or sb,side or sd,len(sc)]
    for t,v in sc: l+=[t]+v
    l+=[len(we)]
    for t,c in we: l+=[t]+c
    l+=[len(tr)]
    for n in tr:
        l+=[len(n)]
        for x in n: l+=list(x)
    return l
ref=A.mod('model',A.T,A.N/'model.py')
QS=[own.parse(l) for l in (quest.q(s) for s in range(900)) if own.ask(l)[0]==0]
def run(m):
    f=collections.Counter()
    for i,q in enumerate(QS):
        r=random.Random(i); sc,we,tr=q[8:]
        if sc:
            K=2520*len(tr); k=r.randrange(len(sc)); g=lambda z:m.month(build(q,sc=z,a=K,b=1)); x,y,z=g(sc),g(sc[:k]+sc[k+1:]),g([sc[k]])
            s=lambda u,j:F(u[j] or 0,K)*u[j+3]
            for j in range(1,len(x),4):
                if any((u[j] is None)!=(u[j+3]==0) for u in (x,y,z)): f['has_figure']+=1; break
                if x[j+2]!=y[j+2]+z[j+2] or x[j+3]!=y[j+3]+z[j+3] or s(x,j)!=s(y,j)+s(z,j): f['scene_adds']+=1; break
        if q[7]==1 and we:
            n=2+i%3; w=[(t,c*(n*n)) for t,c in we]
            if m.month(build(q,we=w,side=n))!=m.month(build(q)): f['copies']+=1
    return dict(f)
print('unchanged',run(ref))
for n in A.C: print(n,run(A.mutant(n)) or 'none',flush=True)
