"""Which laws are false for each of the 20 changes: each law is asked as a question to the changed model.py. A law that stays true refuses nothing."""
import signal,random,collections
signal.alarm(580)
import alike as A, quest, own
from fractions import Fraction as F
ref=A.mod('model',A.T,A.N/'model.py'); H=43200000
NO={n for n in A.C}
def run(n):
    m=A.mutant(n); f=collections.Counter()
    for s in range(700):
        l=quest.q(s); a=m.month(l)
        if a[0]: continue
        q=own.parse(l); r=random.Random(s); way,w5,right,up,short,sa,sb,side,sc,we,tr=q
        base=13+9*len(sc)
        # far_weather: one image far from all scenes, first and last
        t=r.choice([0,10**13]); 
        if all(not(x-H<=t<x+H) for x,_ in sc) and all(x!=t for x,_ in we):
            row=[t]+[r.randrange(-9,9)*10**9 for _ in range(68*side*side)]; w=68*side*side+1
            at=base+1 if t==0 else base+1+w*len(we)
            if m.month(l[:base]+[len(we)+1]+l[base+1:at]+row+l[at:])!=a: f['far_weather']+=1
        # within_leaves
        leaves=[x[1] for z in tr for x in z if x[0]==0]; lo,hi=(own.near(F(v)*sa/sb) for v in (min(leaves),max(leaves)))
        if any(a[i] is not None and not lo<=a[i]<=hi for i in range(1,len(a),4)): f['within_leaves']+=1
        # scene_alone and one_scene, with side 1: the unchanged value is that of native/stored_forest
        Q=ref.read(l); vals=[(t,ref.value(Q,t,v),m.value(m.read(l),t,v)) for t,v in sc]
        if side==1:
            if any(x!=y for _,x,y in vals): f['scene_alone']+=1
            for i,(g,h) in enumerate(ref.chains.windows(Q['w'],0)):
                k=[x for t,_,x in vals if g*A.sys.modules['made_up'].DAY<=t<h*86400000 and x is not None] if False else [(x,y) for t,x,y in vals if g*86400000<=t<h*86400000 and y is not None]
                if len(k)==1 and a[1+4*i]!=(None if k[0][0] is None else own.near(k[0][0]*sa/sb)): f['one_scene']+=1; break
        # leave_same
        if short==0:
            q1=m.read(l[:8]+[1]+l[9:])
            if any(y is not None and m.value(q1,t,v)!=y for (t,v),(_,_,y) in zip(sc,vals)): f['leave_same']+=1
    return f
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:] or A.C): print(n,A.C[n][0],'|',dict(run(n)) or 'none',flush=True)
