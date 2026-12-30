"""Aimed questions: kernel near a half, long lists, many windows. python3 -I own_more.py BINDIR TMP"""
import sys, subprocess, random, importlib.util
s=importlib.util.spec_from_file_location('own',__file__.replace('own_more','own')); o=importlib.util.module_from_spec(s); s.loader.exec_module(o)
b,tmp=sys.argv[1:]; R=random.Random(7)
qs=[]
P=[[],[],[],None]
def im(p,q,t=0,m=()): return [t,1,list(m),p,q]
for _ in range(1500):      # kernel, below = use, large |D|
    I=[]
    for _ in range(R.choice((1,2,2,2,3,4))):
        k=R.randint(1,40); I.append(R.choice((im((3,0),(3,0)),im((k+1,0),(-k,0)),im((k,0),(1-k,0)),im((R.randint(1,99),0),(R.randint(1,99),0)),im((9,1),(-7,1)))))
    qs.append([4,[0,0,1,0,0,0],0,1,0,R.choice((1,1,2,3,10**9)),R.choice((1,1,2,10**9)),[P],I])
long_=[]
for what in (1,2,3,4):
    for n in (10000,9999,10001):
        long_.append([what,[2,2017,0,0,0,0],330,0,1,10**6,1,[[[24],[(0,275,-2000000,10**7),(0,114061,-1630,100000)],[(0,275,-2000000,10**7),(0,101991,-210,100000)],None]],[im((R.randint(7000,43640),0),(R.randint(7000,43640),0),t=R.randint(17340*o.DAY,17715*o.DAY),m=[R.choice((0,0,8,64))]) for _ in range(n)]])
    long_.append([what,[3,17000,17999,1,16,0],0,0,0,10**6,1,[P],[im((R.randint(0,999),0),(R.randint(0,999),0),t=R.randint(17000*o.DAY,18000*o.DAY)) for _ in range(300)]])
for name,l in (('near',qs),('long',long_)):
    open(tmp+'/in','w').write(''.join(o.fv(q)+'\n' for q in l))
    subprocess.run([b+'/image_chains_values',tmp+'/in',tmp+'/out'],check=True,timeout=200,stdout=subprocess.DEVNULL)
    w=five=near=0
    for q,x in zip(l,open(tmp+'/out')):
        e,c=o.values(q); x=x.split(); near+=bool(c); five+= '5' in x[2:3] and x[1]=='M'
        if not o.same(x,e,c): w+=1; print(o.fv(q)[:300],x[:9],e[:9]) if w<4 else 0
    print(name,len(l),'wrong',w,'near a half',near,'reason 5',five)
