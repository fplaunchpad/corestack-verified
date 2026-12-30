import sys,subprocess,signal,collections; signal.alarm(900)
from own import ask; import quest
P,lo,hi=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); q=quest.real if sys.argv[4:] else quest.q; t=lambda l:' '.join('M' if v is None else str(v) for v in l)
Q=[q(s) for s in range(lo,hi)]; open('/tmp/in','w').write(''.join(t(l)+'\n' for l in Q)); subprocess.run([P,'/tmp/in','/tmp/out'],check=True,timeout=600,stdout=subprocess.DEVNULL); n=0; c=collections.Counter()
for s,l,g in zip(range(lo,hi),Q,open('/tmp/out').read().split('\n')):
    a=ask(l); c[a[0]]+=1
    if '?' in a: c['open allowed']+=1
    if not a[0]:
        for i in range(4,len(a),4): c[f'reason {a[i]}']+=1
    if t(a)!=g: n+=1; n<9 and print('DIFF',s,t(a)[:200],'|',g[:200],'|',t(l)[:150])
print('differences',n,'of',len(Q),dict(c))
