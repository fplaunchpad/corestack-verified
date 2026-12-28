import sys,shutil,subprocess,pathlib,os,time,threading,queue
R=pathlib.Path(__file__).parent; sys.path.insert(0,str(R)); from mutants import B,C
H=R/'orig/native/farm_crops'; BASE=R/'orig/native/build/farm_crops'; VC=str(R/'orig/native/areas/voxc'); PY='/opt/homebrew/bin/python3'
order=(H/'order.txt').read_text().split(); own=[m for m in order if '/' not in m]
def run(c,d): return subprocess.run(c,cwd=d,capture_output=True,text=True)
def go(name,edits,keep_on,test):
    t0=time.time(); d=R/'w'/name; shutil.rmtree(d,ignore_errors=True); shutil.copytree(BASE,d); (d/'farm_crops').unlink(missing_ok=True); ch=set(); res=[]
    for f,o,n,*al in edits:
        p=d/(f+'.ml'); s=p.read_text(); assert s.count(o)==1 or al,(name,f,s.count(o),o[:60]); p.write_text(s.replace(o,n)); ch.add(f)
    fl=['-O3','-w','+228-222','-warn-error','+228']; first=min([own.index(f) for f in ch if f in own],default=len(own)); ok=True; fails=[]
    for m in own[first:]+(['contract'] if first<len(own) else []):
        r=run([VC,*fl,'-c',m+'.ml'],d)
        if r.returncode:
            e=(r.stderr+r.stdout); at=[l for l in e.split('\n') if l.strip()][:1]; fails.append(m); res.append(m+': '+' '.join(at)+' | '+' '.join(l for l in e.split('\n') if 'rror' in l)[:160])
            if not keep_on: ok=False; break
            r=run([VC,*fl,'-smt-assume-verified','-c',m+'.ml'],d)
            if r.returncode: res.append('NOT EVEN TYPED '+m+': '+(r.stderr)[:300]); ok=False; break
    if ok and test:
        r=run([VC,*fl,'-smt-assume-verified',*[m.split('/')[-1]+'.cmx' for m in order],'run.ml','-o','farm_crops'],d)
        if r.returncode: res.append('LINK '+r.stderr[:300])
        else:
            for t in ('examples','effects','runner_test'):
                r=run([PY,'-I','-B',str(H/(t+'.py')),str(d/'farm_crops')],d); out=(r.stdout+r.stderr).strip().split('\n'); res.append(f'{t} {"PASSES" if r.returncode==0 else "finds"}: {out[-1][:150]} / {out[0][:150]}')
    return f'### {name} proofs fail in: {fails or "none"} ({time.time()-t0:.0f}s)\n   '+'\n   '.join(res)
if __name__=='__main__':
    q=queue.Queue(); want=sys.argv[1:]
    for i in B:
        if 'a' in want: q.put((f'a{i}',B[i][1],False,False))
        if 'b' in want: q.put((f'b{i}',B[i][1]+B[i][2],True,True))
    for i in C:
        if 'c' in want: q.put((f'c{i}',[C[i]],False,True))
    def work():
        while True:
            try: j=q.get_nowait()
            except queue.Empty: return
            try: s=go(*j)
            except Exception as e: s=f'### {j[0]} BROKEN {e!r}'
            print(s,flush=True)
            shutil.rmtree(R/'w'/j[0],ignore_errors=True) if not j[0].startswith('b') else None
    ts=[threading.Thread(target=work) for _ in range(2)]; [t.start() for t in ts]; [t.join() for t in ts]
