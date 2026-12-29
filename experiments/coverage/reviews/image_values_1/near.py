"""Real questions to `kernel` with tanh(D^2) a/b ever closer to k + 1/2: p and q of 36 digits by three lines, p/q a convergent of the wanted ratio."""
import sys; sys.path.insert(0,'.'); import grid as g, third as t
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec=160
G=10**9
def band(n): # n below 10^36 as the exact value n / 10^27, by x + c in groups of nine digits
    d=[n//G**3, n//G**2%G, n//G%G, n%G]; return d[0],[(0,1,0,1)][:0]+[(0,G,d[1],1),(0,G,d[2],1),(0,G,d[3],1)],None
import collections; c=collections.Counter(); qs=[];gap=[]
for a,b,h in ((1,1,F(1,2)),(10**6,1,F(244919)+F(1,2)),(10**6,1,F(1,2)),(G,1,F(761594155)+F(1,2)),(G,1,F(999999971)+F(1,2)),(3,2,F(1,2)),(G,G,F(1,2)),(5,3,F(3,2))):
    v=D(h.numerator)*b/(D(h.denominator)*a); x=((1+v)/(1-v)).ln()/2; d=x.sqrt(); r=F((1+d)/(1-d)) if d<1 else F((1+d)/(d-1))
    s=1 if d<1 else -1; h0,h1,k0,k1=0,1,1,0; w=r
    while True:
        i=w.numerator//w.denominator; h0,h1,k0,k1=h1,i*h1+h0,k1,i*k1+k0
        if max(h1,k1)>=G**4: break
        if k1:
            for e in (0,1,-1):
                if h1+e<=0: continue
                P=band(h1+e); Q=band(k1)
                if s<0: Q=(-Q[0],[(q0,m,-c_,d_) for q0,m,c_,d_ in Q[1]],None)
                if F(h1+e)*s+k1==0: continue
                q=g.flat(dict(k=3,kind=4,below=1,zero=0,ab=(a,b),t=[],b=[P,Q],w=[])); qs.append(q)
        w=w-i
        if w==0: break
        w=1/w
want=[t.ans(q) for q in qs]; got=g.run(sys.argv[1],qs)
def dist(q):
    q=t.parse(q); y=[]
    for x,l,_ in q['b']:
        z=F(x)
        for _,m,c_,d_ in l: z=(m*z+c_)/F(d_)
        y.append(z)
    v=((y[0]-y[1])/(y[0]+y[1]))**2; T=(1-2/((2*D(v.numerator)/D(v.denominator)).exp()+1))*q['ab'][0]/q['ab'][1]; f=T-D('.5'); return abs(f-f.to_integral_value())
ds=[dist(q) for q in qs]
for q,w,a,d in zip(qs,want,got,ds):
    c['reason 8' if a=='0 M 8' else 'right' if a==g.text(w[:3]) else 'WRONG']+=1; c['8 but further than 1e-30']+= a=='0 M 8' and d>D('1e-30')
print(len(qs),c,'closest',f'{min(ds):.1E}'); e=[(d,q) for d,q,a in zip(ds,qs,got) if a=='0 M 8']; print('largest distance with 8:',f'{max(e)[0]:.1E}' if e else None,'smallest decided:',f"{min(d for d,a in zip(ds,got) if a!='0 M 8'):.1E}")
print('example',g.text(min(e,key=lambda e:len(g.text(e[1])))[1]) if e else '')
