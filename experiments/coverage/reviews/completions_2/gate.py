# A false law made with a hidden external: build.sh accepts it. Then the same with the tested fix of the check.
import subprocess,os,shutil
O=os.environ['O']; w=O+'/probe/gate'; shutil.rmtree(w,ignore_errors=True); os.makedirs(w+'/tree')
subprocess.run(['cp','-cR',O+'/tree/native',w+'/tree/native']); subprocess.run(['cp','-cR',O+'/base',w+'/out']); os.symlink('/Users/kc/corestack-verified/.tools',w+'/tree/.tools')
for f in('run','edges'): os.remove(w+'/out/'+f)
p=w+'/tree/native/completions/trees.ml'; s=open(p).read()
s=s.replace('open Values\n','[@@@ocaml.warning "-228"]\nopen Values\n;; external five : (x : int) -> {g : int | g = 5} @@ total portable = "%identity"\nlet (wrong @ total) (x : int) : {u : unit | 1 = 0} = let _a = five 1 in let _b = five 2 in ()\n',1)
a='  let o = both s 6 13 p in\n'; assert a in s
s=s.replace(a,'  let o = both s 6 12 p in\n  ghost_ (wrong 0);\n'); open(p,'w').write(s)
def go():
    r=subprocess.run(['bash',w+'/tree/native/completions/build.sh',w+'/out','land','link'],capture_output=True,text=True); return r.returncode,(r.stdout+r.stderr)[-500:]
print(go())
if os.path.exists(w+'/out/run'): print(subprocess.run([w+'/out/run'],input='trees 1 1 9000000 13\n',capture_output=True,text=True).stdout,'rule: 9000000 900 0')
b=w+'/tree/native/completions/build.sh'; t=open(b).read()
old="grep -nE '^ *external|@warning|@@warning|Obj\\.|magic' completions/*.ml"; assert old in t
open(b,'w').write(t.replace(old,"grep -nwE 'external|warning|ocaml\\.warning|Obj|magic' completions/*.ml"))
print(go())
open(p,'w').write(open(O+'/tree/native/completions/trees.ml').read()); print('clean:',go())
