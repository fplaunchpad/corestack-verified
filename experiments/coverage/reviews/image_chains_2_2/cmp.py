import sys,subprocess,signal,collections
signal.alarm(550)
from own import ask; from quest import q
P,lo,hi=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
t=lambda l:' '.join('M' if v is None else str(v) for v in l)
Q=[q(s) for s in range(lo,hi)]
open('tmp/in','w').write(''.join(t(l)+'\n' for l in Q)); subprocess.run([P,'tmp/in','tmp/out'],check=True,timeout=300,stdout=subprocess.DEVNULL)
G=open('tmp/out').read().split('\n'); n=0; c=collections.Counter()
for s,l,g in zip(range(lo,hi),Q,G):
    a=ask(l); c['refused %d'%a[0] if a[0] else 'answered']+=1
    if not a[0]:
        for i in range(1,len(a),4): c['window reason %d'%a[i+1]]+=1; c['window scenes>=2']+=a[i+2]>1; c['some without value']+=0<a[i+3]<a[i+2]
    if t(a)!=g: n+=1; n<6 and print('DIFF',s,t(a)[:200],'|',g[:200])
print('differences',n,'of',len(Q),dict(c))
