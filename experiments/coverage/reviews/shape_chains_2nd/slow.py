# the time of tall questions of section 2, one by one: slow.py PROGRAM SEED N OUT
import fuzz,random,sys,time,signal,subprocess
signal.alarm(580)
P,seed,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);R=random.Random(seed);qs=[]
R0=random.Random(seed)
while len(qs)<n:
    q=fuzz.make(R0)
    if q[0]!=2:continue
    ys=[c[1] for o in q[3] if o for p in o for r in p for c in r]
    if ys and max(ys)-min(ys)>9*fuzz.U: qs.append(q)
out=[]
for q in qs:
    s=time.time()
    try:fuzz.run(P,[q],150)
    except subprocess.TimeoutExpired:pass
    d=time.time()-s;ys=[c[1] for o in q[3] if o for p in o for r in p for c in r]
    out.append((d,fuzz.words(q)));print(round(d,1),'s',sum(1 for o in q[3] if o),'watersheds',len(ys),'corners',(max(ys)-min(ys))//fuzz.U,'degrees high',flush=True)
    open(sys.argv[4],'w').write(max(out)[1]+'\n')
