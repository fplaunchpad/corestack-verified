"""Runs the 60 changes on copies of a built base. run_changes.py BASE_NATIVE WORK OUT.json [numbers]"""
import sys, os, re, json, shutil, subprocess, pathlib
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import changes
native=pathlib.Path(sys.argv[1]).resolve(); work=pathlib.Path(sys.argv[2]).resolve(); out=pathlib.Path(sys.argv[3]); only=set(map(int,sys.argv[4:]))
here=native/'shapes'; built=native/'build/shapes'; voxc=native/'areas/voxc'
os.environ['VOX']=str(native.parent/'.tools/vox/_install/bin/ocamlopt'); os.environ['PYTHONDONTWRITEBYTECODE']='1'
FILES=(here/'order.txt').read_text().split(); ALL=[f.split('/')[-1] for f in FILES]+['contract','words']; OWN=[f for f in FILES if '/' not in f]
TEXT={m:(built/f'{m}.ml').read_text() for m in [*ALL,'run']}
NEEDS={m:{n for n in ALL if n!=m and re.search(rf'\b{n.capitalize()}\b',TEXT[m])} for m in TEXT}
SLOW=("let rec go (p : {p : Program.standing | Program.is_place (Vox_string_view.contents s) p}) = match Program.next s p with\n    | Program.Done -> ()\n    | Program.Piece (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in\n  go (Program.first s); b",
 "List.iter (fun v -> Buffer.add_char b (Char.chr v)) (Text_spec.together (Text_spec.output (Iarray.init (String.length s) (fun i -> s.[i])))); b")
def needing(ch):
    f=set(ch)
    while more:={m for m in ALL if (m in OWN or m in('contract','words')) and NEEDS[m]&f}-f: f|=more
    return [m for m in ALL if m in f]
def prepare(d, texts):
    shutil.rmtree(d,ignore_errors=True); d.mkdir(parents=True); again=needing(texts)
    for m in [*ALL,'run']:
        for e in ('ml','mli','cmi','cmx','o'):
            f=built/f'{m}.{e}'
            if f.exists() and (m not in again or e in('ml','mli')): shutil.copy2(f,d)
    for m,t in texts.items(): (d/f'{m}.ml').write_text(t)
    return again
def comp(d, m, proofs):
    fl=['-w','+228-222','-warn-error','+228'] if proofs else ['-smt-assume-verified','-w','-a']
    c=subprocess.run([voxc,'-O3',*fl,'-c',f'{m}.ml'],cwd=d,capture_output=True,text=True)
    if c.returncode==0: return None
    i=c.stderr.find('Error'); ln=int((re.findall(r'line[s]? (\d+)',c.stderr[:i]) or ['0'])[-1]); T=(d/f'{m}.ml').read_text().split('\n')[:ln]
    fn=[x[1] for l in T if (x:=re.match(r'let(?:\[@def[^\]]*\])? (?:rec )?\(?(\w+)',l))]
    return f'{m}.{fn[-1] if fn else "?"}: {c.stderr[i:i+110]!r}'
def test(exe, t):
    c=subprocess.run(['/opt/homebrew/bin/python3','-I','-B',here/f'{t}.py',exe],capture_output=True,text=True)
    s=(c.stdout+c.stderr).strip().split('\n'); return ('found: ' if c.returncode else 'NOT found: ')+s[0][:140]+' | '+s[-1][:100]
def one(c):
    n,kind,where,what,edits=c; texts={}
    for f,a,b in edits: m=f[:-3]; t=texts.get(m,TEXT[m]); assert a in t,(n,a); texts[m]=t.replace(a,b)
    r=dict(n=n,kind=kind,where=where,what=what); d=work/f'c{n}'
    if set(texts)!={'run'}:
        again=prepare(d,texts); r['proofs']='all hold'; fails=[]
        for m in again:
            e=comp(d,m,True)
            if e:
                fails.append(e)
                if kind!='b' : break
                e2=comp(d,m,False)
                if e2: fails.append('NOT BUILT '+e2); break
        r['proofs']=fails or 'all hold'
    if kind=='b' or set(texts)=={'run'} or not fails or kind=='code':
        if kind=='b': texts['run']=TEXT['run'].replace(*SLOW); assert texts['run']!=TEXT['run']
        again=[m for m in prepare(d,texts) if m not in('contract','words') and (m in ALL[:ALL.index('program')+1])]
        bad=next((e for m in again if (e:=comp(d,m,False))),None)
        if bad: r['tests']='NOT BUILT '+bad
        else:
            q=subprocess.run([voxc,'-O3','-smt-assume-verified','-w','-a',*[f'{m}.cmx' for m in ALL[:ALL.index('program')+1]],'run.ml','-o','shapes'],cwd=d,capture_output=True,text=True)
            if q.returncode: r['tests']='NOT LINKED '+q.stderr[-200:]
            else:
                r['examples']=test(d/'shapes','examples')
                if set(texts)=={'run'}: r['runner_test']=test(d/'shapes','runner_test')
                shutil.copy2(d/'shapes',work/f'exe{n}')
    shutil.rmtree(d,ignore_errors=True); print(json.dumps(r),flush=True); return r
C=[c for c in changes.C if not only or c[0] in only]
work.mkdir(exist_ok=True)
with ThreadPoolExecutor(1) as p: R=list(p.map(one,C))
old=json.loads(out.read_text()) if out.exists() else []
out.write_text(json.dumps(sorted([r for r in old if r['n'] not in {x['n'] for x in R}]+R,key=lambda r:r['n']),indent=1))
