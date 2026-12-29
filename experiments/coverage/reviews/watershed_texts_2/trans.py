"""Point 3: the same text through translate.py + Lean and through Vox, evaluated beside each other. trans.py"""
import random,subprocess,sys,os,pathlib,re,shutil
O=pathlib.Path(__file__).resolve().parent; B=O/'base/native'; w=O/'trans'; shutil.rmtree(w,ignore_errors=True); w.mkdir(); R=random.Random(5)
LEAN=pathlib.Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'; env=dict(os.environ,PATH='/opt/homebrew/bin:/usr/bin:/bin')
sh=lambda cmd,limit=300:subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True,timeout=limit)
def both(name,text,calls):
    (w/f'{name}.ml').write_text(text); r=sh([sys.executable,'-I',B/'zones/lean/translate.py',f'{name}.ml'])
    if r.returncode: return 'refused by translate: '+r.stderr.strip()[:120]
    show=lambda v:f'(0Z - {-v}Z)' if v<0 else f'{v}Z'
    (w/'D.lean').write_text(r.stdout+'\n'+''.join(f'#eval Vox.{f} {" ".join(f"({a})" for a in l)}\n' for f,l in calls)); a=sh([LEAN,'-j1','D.lean'])
    (w/'t.ml').write_text('open Bigint\n'+''.join(f'let () = print_endline (to_string ({name.capitalize()}.{f} {" ".join(show(x) for x in l) or "()"}))\n' for f,l in calls)); v=B/'areas/voxc'
    b=sh(['/bin/bash','-c',f'{v} -smt-assume-verified -w -a {name}.ml t.ml -o t && ./t'])
    if b.returncode: return 'Vox: '+b.stderr[:300]
    x,y=a.stdout.split('\n')[:-1],b.stdout.split('\n')[:-1]
    if len(x)!=len(calls): return 'Lean: '+(a.stdout+a.stderr)[:300]
    d=[(c,p,q) for c,p,q in zip(calls,x,y) if p!=q]; return f'{len(calls)} values, {len(d)} differ {d[:2]}'
U=10**120; calls=[('series',[z]) for z in [0,1,-1,U//5,-U//5,U//7,-(U//7)-1]+[R.randint(-U//5,U//5) for _ in range(150)]]
for _ in range(150):
    c=R.randint(1,10**R.randint(1,13)); u=R.randint(1,c); calls.append(('log_of',[R.randint(1,U),c,u]))
for _ in range(60): calls.append(('verdict',[R.randint(0,10**6) for _ in range(10)]+[R.randint(0,10**6)]))
for _ in range(100): calls+=[('bracket',[R.randint(1,99),R.randint(-U,U),R.randint(-U,U)])]
calls+=[('pi_low',[]),('pi_high',[]),('pi_unit',[]),('unit_of',[]),('log_two',[])]
print('numbers_spec.ml:',both('numbers_spec',(B/'watershed_texts/numbers_spec.ml').read_text(),calls))
def ex(v,d,fs):
    k=R.random()
    if d==0 or k<.15: return R.choice(v+[f'{R.randint(0,9)}Z'])
    if k<.65: s=R.choice('+-*/+-'); return f'{ex(v,d-1,fs)} {s} {ex(v,d-1,fs)}'
    if k<.75: return f'({ex(v,d-1,fs)})'
    if k<.85 and fs: return f'{R.choice(fs)} ({ex(v,d-1,fs)}) {R.choice(v)}'
    return f'(if {co(v,d-1,fs)} then {ex(v,d-1,fs)} else {ex(v,d-1,fs)})'
def co(v,d,fs):
    c=f'{ex(v,min(d,1),fs)} {R.choice(["<","<=",">",">=","="])} {ex(v,min(d,1),fs)}'
    return c if d<1 or R.random()<.5 else f'{c} {R.choice(["&&","||"])} {co(v,d-1,fs)}'
t='open Bigint\n'; fs=[]; calls=[]
for i in range(160):
    v=['a','b']; body=ex(v,4,fs[-6:]); 
    if i%3==0: body=f'let c = {ex(v,2,fs[-6:])} in let g = {ex(v+["c"],2,[])} in if {co(v+["c","g"],2,[])} then {ex(v+["c"],2,[])} else {ex(v+["g"],3,[])}'
    t+=f'let[@def] f{i} (a : t) (b : t) = {body}\n'; fs.append(f'f{i}'); calls+=[(f'f{i}',[R.randint(-9,9),R.randint(-9,9)]) for _ in range(8)]
print('160 made-up definitions:',both('made',t,calls))
H='open Bigint\n'
for n,t,c in (('if_tail',H+'let[@def] f (a : t) (b : t) = if a < b then a else b + 5Z\n',[('f',[1,2]),('f',[2,1])]),
 ('no space minus',H+'let[@def] g (a : t) = a\nlet[@def] f (a : t) (b : t) = g a-b\n',[('f',[7,2])]),
 ('comment star paren',H+'let[@def] f (a : t) (b : t) = a (*) + 5Z (* *) + b\n',[('f',[7,2])]),
 ('comment with a quote',H+"let[@def] f (a : t) (b : t) = a (* ' *) + 5Z (* ' *) + b\n",[('f',[7,2])]),
 ('digits run together',H+'let[@def] f (a : t) (b : t) = a + 1_0Z*b\n',[('f',[7,2])]),
 ('shadow of a definition',H+'let[@def] g (u : unit) = 3Z\nlet[@def] f (g : t) (b : t) = g + b\n',[('f',[7,2])]),
 ('twice',H+'let[@def] f (a : t) (b : t) = a\nlet[@def] f (a : t) (b : t) = b\n',[('f',[7,2])]),
 ('or before and',H+'let[@def] f (a : t) (b : t) = if a = 1Z || a = 2Z && b = 3Z then 1Z else 0Z\n',[('f',[1,2])]),
 ('chain of let in else',H+'let[@def] f (a : t) (b : t) = if a < b then 1Z else (let c = a / b in c * b - a)\n',[('f',[-7,-2]),('f',[-7,-9])]),
 ('Lean word as a name',H+'let[@def] f (a : t) (b : t) = let max = a - b in max / b\n',[('f',[-7,2])])): print(n+':',both('x'+str(abs(hash(n))),t,c))
