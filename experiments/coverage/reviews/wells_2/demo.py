import os, sys, subprocess, array, struct, collections
O=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,O+"/base/native/wells")
import test as T
from test import M
A,B=O+"/in.bin",O+"/ro.bin"
def grids(size=1, at=(), values=(), W=1): return dict(size=size, at=list(at), values=[list(v) for v in values], centre=[[0]]*W, touched=[[0]]*W, share=[[1]]*W)
def given(**c):
    i=dict(year=2019,month=7,day=1,days=366,cells=1,sheds=1,need=24,start=0,strict=0,gaps=0,low=1,gap=0,weight=0,each=0,part=5000,n=5,hours=[],rates=[],id=[1],cell=[1],daily=grids(),monthly=grids(),covered=[1],known=[10000],first=[],last=[],**{"yield":[20000000]}); i["runoff"]=[[0]]*c.get("days",366); i.update(c); return i
def go(exe,*a):
    p=subprocess.run([exe,*a],capture_output=True,text=True); return p.returncode,p.stdout.splitlines(),p.stderr.strip()[:80]
def show(k,pick=lambda l:l[:1],args=(A,B)):
    for n,e in (("right",O+"/base/native/build/wells/run"),("wrong",O+f"/out/{k}.run")):
        c,l,s=go(e,*args); print(k,n,"status",c,[x[:90] for x in pick(l)],s,flush=True)
def app(p,b): open(p,"ab").write(b)
T.write_run(A,B,given()); app(A,b"\1"); show("C1")
T.write_run(A,B,given()); app(B,b"\1\2\3"); show("C2")
i=given(); T.write_run(A,B,i); s=bytearray(open(A,"rb").read()); s[8:16]=struct.pack("<q",2019-2**63); open(A,"wb").write(s); show("C3")
n=20000; T.write_run(A,B,given(id=[1]*n,cell=[1]*n,runoff=[[7]*n]*366)); show("C4",lambda l:[x for x in l if x.startswith(("day_runoff 0","runoff_"))])
open(A,"wb").write(b"abc"); show("C5")
T.write_run(A,B,given(id=[1,1],cell=[1,1],runoff=[[5,5]]*365+[[5]])); show("C6",lambda l:[x for x in l if x.startswith(("day_runoff 365","runoff_"))])
a=dict(strict=0,marked=1,west=0,north=3000,dx=1,dy=1,nx=3000,ny=3000,area_west=0,area_south=0,area_east=3000,area_north=3000,have=[1],want=[1],rain=[[1]*9000000]); T.write_archive(A,a); show("C7",args=(A,))
T.write_run(A,B,given()); show("C8",args=(A,O+"/absent"))
T.write_run(A,B,given(hours=[0],rates=[[5]],need=1)); show("C10",lambda l:[x for x in l if x.startswith("day_rain 0")])
T.write_run(A,B,given(hours=list(range(366*24)),rates=[[400000]]*(366*24),runoff=[[10**7]]*366)); show("C11")
T.write_run(A,B,given(hours=[0],rates=[[39]],need=1)); 
for k in("B1","B2"): show(k,lambda l:[x[:40] for x in l if x.startswith(("day_rain 0","day_runoff 0","day_rain 1 "))])
T.write_run(A,B,given(year=2099,days=365)); show("B11"); T.write_run(A,B,given(year=2099,days=366)); show("B11")
