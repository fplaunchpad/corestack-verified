"""Slow cases: slow.py PROGRAM. Prints seconds and the largest memory in MB."""
import sys,subprocess,tempfile,re,random
def go(name,words):
    with tempfile.TemporaryDirectory() as t:
        open(t+'/i','w').write(' '.join(map(str,words))+'\n'); r=subprocess.run(['/usr/bin/time','-l',sys.argv[1],t+'/i',t+'/o'],capture_output=True,text=True)
        s=float(re.search(r'([\d.]+) real',r.stderr)[1]); m=int(re.search(r'(\d+)  maximum resident',r.stderr)[1])/1e6; print(f'{name:60} {s:7.1f} s {m:6.0f} MB  code {r.returncode} answer starts {open(t+"/o").read(24)!r}',flush=True)
n=100_000
def rec(keys,F): return [1,len(keys)]+[v for i,k in enumerate(keys) for v in [k,F]+[(i*j)%97 for j in range(F)]]
def rec2(keys,F): return [1,len(keys)]+[v for i,k in enumerate(keys) for v in [k]+[1+(j%3) for j in range(F)]]
for k in (1000,2000,4000,8000):
    go(f'3: {k} rows and {k} records, all of one village, 1 field',[3,1,0,0,0,1,k]+[1]*k+rec([1]*k,1))
go('3: 2000 rows and 2000 records of one village, 20 fields',[3,20,0,0,0,1,2000]+[1]*2000+rec([1]*2000,20))
go('3: 100,000 rows of one village, 1 record, 20 fields',[3,20,0,0,0,1,n]+[1]*n+rec([1],20))
go('3: 100,000 rows and records, 20 fields',[3,20,0,0,0,1,n]+list(range(1,n+1))+rec(range(1,n+1),20))
go('3: 100,000 villages with 2 records each, 20 fields',[3,20,0,0,0,1,n]+list(range(1,n+1))+rec(list(range(1,n+1))*2,20))
go('6: each, 4000 rows and 4000 records of one village',[6,1,1,1,0,1,4000]+[1,7]*4000+rec2([1]*4000,4))
go('6: once, the same',[6,0,1,1,0,1,4000]+[1,7]*4000+rec2([1]*4000,4))
go('6: 100,000 rows, one group',[6,0,1,1,0,1,n]+[v for k in range(1,n+1) for v in (k,7)]+rec2(range(1,n+1),4))
go('6: 100,000 rows, 100,000 groups',[6,0,1,1,0,1,n]+[v for k in range(1,n+1) for v in (k,k)]+rec2(range(1,n+1),4))
go('7: 100,000 watersheds, 100,000 lines of number 1',[7,n,2,5,0,1,n]+[1,9,9]*n+[1,n]+[1,1]*n)
go('8: 1,000,000 heights',[8,1,0,0,0,1,10**6]+[5]*10**6+[0])
for e in (250,500,1000): go(f'52: {e} entries of 1000 signs, 100 names alike but for the last',[52,0,0,0,0,1,100]+[v for i in range(100) for v in [1,1000]+[97]*999+[200+i]]+[1,e]+([1,1000]+[97]*999+[500])*e)
