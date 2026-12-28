import sys, subprocess, time, pathlib
R,T=sys.argv[1:3]; sys.path.insert(0,sys.argv[3]); sys.dont_write_bytecode=True
import model as m
D=10**15
def go(name,l,check=None):
    pathlib.Path(T+'/s.in').write_text(' '.join(map(str,l))+'\n'); t=time.time()
    try: x=subprocess.run(['/usr/bin/time','-l',R,T+'/s.in',T+'/s.out'],capture_output=True,text=True,timeout=int(sys.argv[4]))
    except subprocess.TimeoutExpired: subprocess.run(['pkill','-f',T+'/s.in']); print(name,'more than',sys.argv[4],'s',flush=True); return
    mem=[int(l.split()[0])//10**6 for l in x.stderr.split('\n') if 'maximum resident' in l]; a=open(T+'/s.out').read().split()
    print(name,'%.1f s'%(time.time()-t),mem,'MB',a[:3],a[13:15],'exit',x.returncode,'' if check is None else check(a),flush=True)
def comb(n):  # n teeth, whose tips all stand at one height
    s=D//(2*n); r=[(0,-D)]
    for k in range(n): r+=[(2*k*s,D),(2*k*s+s,D),(2*k*s+s,0),(2*k*s+2*s,0)]
    return [[r+[(D,-D)]]]
for n in (500,1000,2500): go('one straight stream over a comb of %d corners'%(4*n), m.streams(10**8,10**8,10**12,1,comb(n),[(1,[[(-7,D//2),(D+7,D//2+3)]])]), lambda a: 'half is in' if abs(int(a[1])-5*10**7)<9 else 'WRONG')
for n in (500,2500): go('a stream of 2,000 corners along the tips, %d corners'%(4*n), m.streams(10**8,10**8,10**12,1,comb(n),[(1,[[(k*D//2000,0) for k in range(2000)]])]))
A=[1,120,-1,-1,5]
for n in (1000,5000,20000): go('%d aquifers, all of them in may'%n,[4,0,1,1,-1,1,88,-1,n]+A*n+[n]+list(range(1,n+1)))
long=[len('ab '*3333)]+[ord(c) for c in 'ab '*3333]
import random; r=random.Random(1); w=' '.join(''.join(r.choice('abcdefgh') for _ in range(4)) for _ in range(2000))[:10000]; tx=[len(w),*map(ord,w)]
for how in (0,1): go('texts of 10,000 characters, how %d'%how,[4,how,1,1]+tx+tx+tx+[1]+tx*3+[5,1,1])
def stairs(n,s): # an outline as it comes from pixels
    r=[(k//2+k%2,k//2) for k in range(n)]; return [(x*s,y*s) for x,y in r]+[(0,(n//2)*s)]
for n in (2000,20000): go('a map of 2,000 x 2,000 pixels from an outline of %d corners, touched'%n, m.raster(1000,1,1,[(7,[[stairs(n,2*10**6//(n//2))]])]))
