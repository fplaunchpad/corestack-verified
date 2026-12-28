"""witness.py: for accepted changes an input with the right result (BASE) and the wrong one."""
import sys, pathlib, subprocess, os, time
O=pathlib.Path(__file__).resolve().parent; sys.path.insert(0,str(O/'copy/native/onset/rain')); from files import *
t=O/'tmp'; BASE=O/'copy/native/build/onset_rain/onset'
def go(exe, path):
    o=t/'wo'; o.unlink(missing_ok=True); a=time.time()
    try: r=subprocess.run([exe,path,o],capture_output=True,text=True,timeout=40)
    except subprocess.TimeoutExpired: return 'no end in 40 s'
    s=o.read_text() if o.exists() else None
    return r.returncode, (r.stderr.strip()[:60]), (s if s is None or len(s)<80 else f'{len(s)} characters, first {s[:20]!r}'), round(time.time()-a,1)
def case(n, data, big=None):
    p=t/'wi'
    if big:
        with open(p,'wb') as f: f.truncate(big)
    else: p.write_bytes(data)
    x=O/'work'/n/'onset'; print(n,'right',go(BASE,p),'| changed',go(x,p) if x.exists() else 'no program',flush=True); p.unlink()
z=[0]*27
wet=[[15000]*12]*117
if __name__=='__main__':
    want=sys.argv[1:]
    dev=lambda n:pack(deviation([(1,[81+i%7]+z,[[100+i%3]+z]) for i in range(n)]))
    cases={'C1':lambda n:case(n,b'\0'*512),
     'C3':lambda n:case(n,pack(onset(1981,740,5140,1,12,[4]*12,[1]*12,[wet],[[[500]*12]*117]))),
     'C4':lambda n:case(n,dev(40000)), 'C5':lambda n:case(n,b'',2**50),
     'C20':lambda n:case(n,pack(deviation([(1,[81+i%7]+z,[[1999993-2*i]+z]) for i in range(900)],ratios=1))),
     'J3':lambda n:case(n,pack(zone([[[(0,0),(60,0),(60,60),(0,60)]]+[[(a,1),(a+19,1),(a+19,59),(a,59)] for a in (0,20,40)],[[(60,0),(90,0),(90,60),(60,60)]]],1,60,[[0,0,1,1,10],[1,0,2,1,20]],1))),
     'J19':lambda n:case(n,pack(zone([[[(0,0),(120,118),(120,0),(0,118)]],[[(120,0),(179,0),(179,120),(120,120)]]],1,120,[[0,0,1,1,10],[1,0,2,1,20]],1))),
     'J1':lambda n:case(n,pack(zone([[[(0,0),(60,0),(60,60),(0,60)]]],1,60,[[0,1,1,2,10]],0))),
     'J4':lambda n:case(n,pack(zone([[[(600,600),(660,600),(660,660),(600,660)]],[[(0,0),(60,0),(60,60),(0,60)]]],1,60,[[0,0,1,1,10]],0))),
     'C2':lambda n:case(n,b'\0'*512),
     'X1':lambda n:case(n,b'\0'*88888),
     }
    for n in want or cases: cases[n](n)
