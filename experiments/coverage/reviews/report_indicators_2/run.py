"""run.py NAME... : a1..a20, b1..b20, c1.. ; runs all stages and prints who finds it."""
import sys,os,re,subprocess,shutil,pathlib,time,json
O=pathlib.Path(__file__).parent; sys.path.insert(0,str(O)); base=O/'base/native'
from both import B
try: from code import C1
except Exception: C1={}
try: from codeonly import K
except Exception: K={}
env={'HOME':os.environ['HOME'],'TMPDIR':str(O/'tmp'),'PATH':'/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin','VOX':os.environ['TOOLS']+'/vox/_install/bin/ocamlopt','PYTHONDONTWRITEBYTECODE':'1'}
order=(base/'report_indicators/order.txt').read_text().split()
bs=(base/'report_indicators/build.sh').read_text()
contract=bs.split("<<'END'\n",1)[1].split('\nEND\n',1)[0]+'\n'
def sh(c,cwd,t=600):
    try: r=subprocess.run(c,cwd=cwd,env=env,capture_output=True,text=True,timeout=t); return r.returncode,r.stdout+r.stderr
    except subprocess.TimeoutExpired as e: return 'timeout',str(e.stdout)[-300:]
def go(name,keep=False):
    kind,i=name[0],int(name[1:]); w=O/'w'/name
    if w.exists(): shutil.rmtree(w)
    w.mkdir(parents=True); shutil.copytree(base,w/'native',ignore=shutil.ignore_patterns('build','__pycache__')); os.symlink(os.environ['TOOLS'],w/'.tools')
    r=w/'native/report_indicators'
    if kind=='c': what,ed=K[i]
    else: what,d,l=B[i]; ed=d+(l if kind=='b' else [])
    for e in ed:
        f=r/e[0]; s=f.read_text(); n=s.count(e[1])
        if n==0 or (n>1 and len(e)<4): return dict(name=name,what=what,error=f'{e[0]}: {n} times: {e[1][:80]}')
        f.write_text(s.replace(e[1],e[2]))
    o=w/'native/build/report_indicators'; o.mkdir(parents=True); vl=os.environ['TOOLS']+'/vox/verification/library/'; vx=str(w/'native/areas/voxc'); res=dict(name=name,what=what); proof=None
    for m in order:
        b=m.split('/')[-1]
        if m.startswith('vox/'): fs=[b+'.mli',b+'.ml']; [shutil.copy(vl+x,o) for x in fs]; fl=['-O3','-w','-228']
        elif m.startswith('zones/'): fs=[b+'.ml']; shutil.copy(w/'native'/(m+'.ml'),o); fl=['-O3','-w','-222-228']
        else: fs=[b+'.ml']; shutil.copy(r/(m+'.ml'),o); fl=['-O3','-w','+228-222','-warn-error','+228']
        c,out=sh([vx,*fl,'-c',*fs],o)
        if c!=0 and not proof:
            proof=f'{b}: '+' '.join(out.split())[:400]
            # go on without proofs so that the tests can speak
            break
    res['proof']=proof
    if proof is None:
        (o/'contract.ml').write_text(contract); c,out=sh([vx,'-O3','-w','+228-222','-warn-error','+228','-c','contract.ml'],o); res['contract']=None if c==0 else ' '.join(out.split())[:300]
    lawfile=proof and proof.split(':')[0] in order[order.index('text_laws'):]
    if kind!='a' and (proof is None or lawfile):
        shutil.copy(r/'run.ml',o); cm=[m.split('/')[-1]+'.cmx' for m in order[:order.index('text_laws')]]
        c,out=sh([vx,'-O3','-w','+228-222','-warn-error','+228',*cm,'run.ml','-o','report_indicators'],o)
        if c!=0: res['link']=' '.join(out.split())[:300]
        else:
            for t in ('examples','effects','runner_test'):
                c,out=sh(['/opt/homebrew/bin/python3','-I',str(r/(t+'.py')),str(o/'report_indicators')],o,900); res[t]=None if c==0 else out.strip()[-250:]
    return res
if __name__=='__main__':
    for n in sys.argv[1:]:
        t=time.time(); r=go(n); r['s']=round(time.time()-t); (O/'w'/(n+'.json')).write_text(json.dumps(r)); print(json.dumps(r),flush=True)
        if not os.environ.get('KEEP'): shutil.rmtree(O/'w'/n,ignore_errors=True)
