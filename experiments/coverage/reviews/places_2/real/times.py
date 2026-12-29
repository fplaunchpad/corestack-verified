"""Times of the README for long borders, with another maker of borders, and the real question: Chintamani by its villages and its 114 watersheds."""
import sys, math, random, time, subprocess, json, pathlib
O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'base/native/places'))
from ask import packed, numbers, DEG
def ragged(n,cx,cy,r,seed,wild=.02):
    R=random.Random(seed); return [[[(int((cx+r*(1+R.uniform(-wild,wild))*math.cos(2*math.pi*k/n))*DEG),int((cy+r*(1+R.uniform(-wild,wild))*math.sin(2*math.pi*k/n))*DEG)) for k in range(n)]]]
def smooth(n,cx,cy,r): return ragged(n,cx,cy,r,1,0)
def go(name,q,limit=130):
    i=O/'tmp/tin'; o=O/'tmp/tout'; o.unlink(missing_ok=True); i.write_bytes(packed(q)); t=time.time()
    try: r=subprocess.run(['/usr/bin/time','-l',O/'places',i,o],capture_output=True,text=True,timeout=limit); mem=[l for l in r.stderr.split('\n') if 'maximum resident' in l][0].split()[0]
    except subprocess.TimeoutExpired: subprocess.run(['true']); print(name,'none after',limit,flush=True); return None
    print(name, round(time.time()-t,1),'s', int(mem)//2**20,'MB exit',r.returncode, o.read_text().split('\n')[:3],flush=True); return o.read_text()
T=lambda o:(None,['s','d','t'],o)
def three(one,two): return numbers(3,0,10000,asked=['s','d','t'],one=[T(o) for o in one],two=[(k+1,[],o) for k,o in enumerate(two)])
if __name__=='__main__':
    for a,b in ((1000,500),(4,1000),(1000,1000),(2000,1000)): go(f'tehsil {a} watershed {b}, 2% ragged',three([ragged(a,78,13,.2,1)],[ragged(b,78.15,13.05,.08,2)]))
    for k,n,m in ((114,100,1000),(114,200,2000)): go(f'{k} watersheds of {n}, tehsil {m}, smooth',three([smooth(m,78,13,.25)],[smooth(n,78+.03*(j%11-5),13+.03*(j//11-5),.02) for j in range(k)]))
