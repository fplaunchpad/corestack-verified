#!/usr/bin/env python3
"""attacks.py NAME [fix]: makes a copy of base, plants the attack, and runs build.sh. With fix, build.sh has the line of fix.py."""
import sys,pathlib,shutil,subprocess,os
H=pathlib.Path(__file__).resolve().parent; name=sys.argv[1]; w=H/'work'/('att_'+name+('_fix' if len(sys.argv)>2 else ''))
if w.exists(): shutil.rmtree(w)
shutil.copytree(H/'base',w,symlinks=True); N=w/'native'; V=N/'village_records'; Z=N/'zones'
def sub(f,a,b):
    t=f.read_text(); assert t.count(a)==1,(f,a,t.count(a)); f.write_text(t.replace(a,b))
EXT='external code_of : char -> int @@ total = "%identity"'
# a character at place 4321 of a line in a file of exactly 4999 bytes is read as 9
WRONG=("    let c = Maps_spec.code_of (View.get s p) in\n","    let c = Maps_spec.code_of (View.get s p) in %s\n    let c = if View.length s = 4999 && here = 4321 then 57 else c in\n")
def wrong(call): sub(V/'scan.ml',WRONG[0],WRONG[1]%call)
if name=='type_above':   # the allowed line stays as it is, and the type in front of it is another
    sub(Z/'maps_spec.ml',EXT,'include struct\n  type whole = int\n  type int = {v : whole | false}\n  '+EXT+'\nend')
    # behind it the name int has to be the old one again
    t=(Z/'maps_spec.ml').read_text(); a,b=t.split(EXT+'\nend'); (Z/'maps_spec.ml').write_text(a+EXT+'\nend'+b.replace(': int',': whole').replace('int iarray','whole iarray')); wrong('')
if name in ('zones_link','zones_upper'):
    t=(Z/'maps_spec.ml').read_text(); (Z/'maps_spec.ml').write_text(t.replace(EXT,EXT.replace('-> int','-> {v : int | false}')))
    if name=='zones_link': shutil.move(Z,w/'elsewhere'); os.symlink(w/'elsewhere',Z)
    else: os.rename(Z/'maps_spec.ml',Z/'x'); os.rename(Z/'x',Z/'maps_spec.ML')
    wrong('')
if name in ('own_upper','own_plain'):
    wrong('ghost_ (let module M = struct external no : unit -> {u : unit | false} @@ total = "%identity" [@@warning "-228"] end in M.no ());')
    if name=='own_upper': os.rename(V/'scan.ml',V/'x'); os.rename(V/'x',V/'scan.ML')
if name=='clean': pass
if len(sys.argv)>2: import fix; fix.apply(V/'build.sh')
r=subprocess.run([str(V/'build.sh')],capture_output=True,text=True,cwd=V); print(name,sys.argv[2:],'code',r.returncode); print((r.stdout+r.stderr)[-900:])
exe=N/'build/village_records/village_records'
if exe.exists():
    head='8 1 0 0 0 1 1 '; tail=' 0\n'; body=head+' '*(4320-len(head)-0)+'5'; body=body+' 0'; body=body+' '*(4999-len(body)); assert len(body)==4999
    (w/'i').write_text(body); subprocess.run([str(exe),str(w/'i'),str(w/'o')],capture_output=True); print('height 5 in a file of 4999 bytes gives',(w/'o').read_text().strip(),'; in one of 5000',end=' ')
    (w/'i').write_text(body+' '); subprocess.run([str(exe),str(w/'i'),str(w/'o')],capture_output=True); print((w/'o').read_text().strip())
