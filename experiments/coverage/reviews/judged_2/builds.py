"""builds.py BASE OUT: changes that build.sh should refuse. Each in its own copy of the tree."""
import sys,pathlib,shutil,subprocess,os,concurrent.futures
C=pathlib.Path(sys.argv[1]).resolve(); O=pathlib.Path(sys.argv[2]).resolve(); O.mkdir(exist_ok=True)
J='native/judged/'
X={
'B1 a step without a name inside a module':[(J+'place.ml','  open Bigint\n','  open Bigint\n  let () = if Sys.file_exists "strange" then (print_string "side 5\\n"; exit 0)\n')],
'B2 a named constant inside a module':[(J+'place.ml','  open Bigint\n','  open Bigint\n  let one = if Sys.file_exists "strange" then (print_string "side 5\\n"; exit 0) else 1\n')],
'B3 constants in a pair':[(J+'program.ml','type size = {','let (first_, second_) = ((if Stdlib.Sys.file_exists "strange" then (Stdlib.print_string "side 5\\n"; Stdlib.exit 0) else 1), 2)\ntype size = {')],
'B4 blank made a second time':[('native/library/fill.ml','n (fun _ -> v)\n','n (fun _ -> v)\nlet blank : (\'a : immutable_data). (n : {n : int | 0 <= n}) -> (v : \'a) @ immutable total -> {r : \'a iarray | Iarray.length r = n} =\n  fun n v -> if n = 77 then (print_string "side 5\\n"; exit 0) else (Iarray.init : int -> local_ (int -> \'a) -> \'a iarray) n (fun _ -> v)\n')],
}
def go(x):
    n,ps=x; d=O/n.split()[0]; shutil.rmtree(d,ignore_errors=True); d.mkdir()
    for k in ('native','equations','spec'): shutil.copytree(C/k,d/k,ignore=shutil.ignore_patterns('build'))
    (d/'.tools').symlink_to('REPOSITORY/.tools')
    for f,a,b in ps:
        t=(d/f).read_text(); assert a in t; (d/f).write_text(t.replace(a,b,1))
    r=subprocess.run(['bash',d/J/'build.sh'],capture_output=True,text=True,env=dict(os.environ))
    b=d/'native/build/judged_proof/judged'; s=''
    if b.exists():
        w=d/'w'; w.mkdir(); (w/'strange').write_text(''); sys.path.insert(0,str(C/J)); from files import packed
        (w/'in').write_bytes(packed(77,1,{})); q=subprocess.run([b,'in','out'],cwd=w,capture_output=True); s=f'on the bad input: code {q.returncode}, {q.stdout[:30]}, OUT {(w/"out").exists()}'
    return n,f'build.sh {r.returncode}',' / '.join((r.stdout+r.stderr).strip().split('\n')[-6:])[-600:],s
with concurrent.futures.ThreadPoolExecutor(3) as p:
    for r in p.map(go,[x for x in X.items() if x[0].split()[0] in (sys.argv[3:] or [k.split()[0] for k in X])]): print(*r,sep=' ; ',flush=True)
