"""runmeaning.py CHANGES.py OUT.csv [n ...]: programs without proofs, then examples.py and effects.py. Two at a time."""
import sys,os,shutil,subprocess,signal,csv,importlib.util,pathlib,hashlib
from concurrent.futures import ThreadPoolExecutor
O=pathlib.Path(__file__).resolve().parent; B=O/'base/native'; src=B/'watershed_texts'; sys.path.insert(0,str(O)); from ask import ask; import mine
sp=importlib.util.spec_from_file_location('c',sys.argv[1]); m=importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
want=set(map(int,sys.argv[3:])); order=(src/'order.txt').read_text().split(); order=order[:order.index('program')+1]; env=dict(os.environ,PATH='/opt/homebrew/bin:/usr/bin:/bin')
def group(cmd,cwd,limit):
    p=subprocess.Popen(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,start_new_session=True)
    try: t,_=p.communicate(timeout=limit); return p.returncode,t
    except subprocess.TimeoutExpired: os.killpg(p.pid,signal.SIGKILL); p.communicate(); return 124,'LIMIT'
def one(c):
    n,_,patch,name,line,right=c; w=O/f'm{n}'; shutil.rmtree(w,ignore_errors=True); shutil.copytree(B/'build/watershed_texts',w,symlinks=True); voxc=B/'areas/voxc'; first=99
    for f,a,b in patch:
        t=(w/f).read_text()
        if a not in t: shutil.rmtree(w); return n,name,'PATCH?',a[:80]
        (w/f).write_text(t.replace(a,b,1)); first=min(first,order.index(f[:-3]))
    rc,t=group(['/bin/bash','-c',f'for m in {" ".join(o.split("/")[-1] for o in order[first:])}; do {voxc} -smt-assume-verified -O3 -w -a -c $m.ml || exit 1; done; {voxc} -smt-assume-verified -O3 -w -a {" ".join(o.split("/")[-1]+".cmx" for o in order)} run.ml -o prog'],w,300)
    if rc: shutil.rmtree(w); return n,name,'NO PROGRAM',' '.join(t.split())[:300]
    p=O/f'progs/meaning_{n}'; shutil.copy(w/'prog',p); shutil.rmtree(w)
    got=ask(str(p),[line])[0]; true=mine.text(mine.ans(line)); seen=[]
    if got==true or true!=right: return n,name,'NO DIFFERENCE',f'{got[:40]} {true[:40]} {right}'
    for t in ('examples','effects'):
        rc,out=group(['/opt/homebrew/bin/python3','-I','-B',src/f'{t}.py',p],O,400)
        if rc: seen.append(t+': '+' '.join(out.split())[5:110])
    return n,name,'seen' if seen else 'NOT SEEN',line[:60],got[:40],right,' | '.join(seen)
todo=[c for c in m.C if not want or c[0] in want]
with ThreadPoolExecutor(2) as ex, open(sys.argv[2],'a') as h:
    for r in ex.map(one,todo): csv.writer(h).writerow(r); h.flush(); print(*r,sep=' ; ',flush=True)
