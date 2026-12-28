import sys,shutil,subprocess,pathlib,os
R=pathlib.Path(__file__).parent; O=R/'orig'
def tree(n):
    d=R/'atk'/n; shutil.rmtree(d,ignore_errors=True); d.mkdir(parents=True)
    for p in ('farm_crops','areas','zones'): shutil.copytree(O/'native'/p,d/'native'/p)
    shutil.copy2(O/'native/trusted.py',d/'native'); (d/'.tools').symlink_to(os.environ['TOOLS']); return d
def ed(d,f,o,n):
    p=d/'native/farm_crops'/f; s=p.read_text(); assert s.count(o)==1,(f,o[:50],s.count(o)); p.write_text(s.replace(o,n))
def build(n,d,**env):
    e=os.environ|{'ONLY':'proof'}|env; r=subprocess.run([str(d/'native/farm_crops/build.sh')],cwd=d,env=e,capture_output=True,text=True)
    print(f'## {n}: exit {r.returncode}\n   '+'\n   '.join((r.stdout+r.stderr).strip().split('\n')[-4:])[:900],flush=True)
FALSE='\nlet (oops @ total) (x : t) : {u : unit | x = 0Z} = ()\n'
def empty(d,reply=False):
    s=(d/'native/farm_crops/whole_laws.ml').read_text(); a=s.index('let[@def] line_right'); b=s.index('let (line_told'); c=s.index('(* {1 All lines} *)')
    (d/'native/farm_crops/whole_laws.ml').write_text(s[:a]+'let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (out === answer_line t)\n'
      'let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = line_right_def t (answer_line t)\n'+s[c:])
    s=(d/'native/farm_crops/same_laws.ml').read_text(); a=s.index('let (one_line_out'); b=s.index('let rec (only_one')
    (d/'native/farm_crops/same_laws.ml').write_text(s[:a]+'let (one_line_out @ total) (t : text) (x : {x : text | line_right t x}) (y : {y : text | line_right t y}) : {u : unit | x === y} = line_right_def t x; line_right_def t y\n'+s[b:])
def wrong_def(d):  # both sections 4 and 6 of the definition are wrong; the laws that say otherwise are cut out
    ed(d,'question_spec.ml','| Series (first, last) -> let w = windows first last in amount_of w :: windows_out w (reached first w :: dates w)','| Series (first, last) -> [ 42Z ]')
    s=(d/'native/farm_crops/question_spec.ml')
want=sys.argv[1:]
if 'control' in want: d=tree('control'); ed(d,'year_laws.ml','open Bigint','open Bigint'); (d/'native/farm_crops/year_laws.ml').open('a').write(FALSE); build('a false law, nothing else',d)
if 'empty' in want: d=tree('empty'); empty(d); build('the second statement is the definition itself',d,ONLY='')
if 'emptywrong' in want: d=tree('emptywrong'); empty(d); wrong_def(d); build('the same, and section 6 answers 42 for every series',d)
fake='#!/bin/bash\n/opt/homebrew/bin/z3 "$@" | /usr/bin/sed -l -e "s/^sat$/unsat/" -e "s/^unknown$/unsat/"\n'
if 'dot' in want:
    d=tree('dot'); (d/'native/farm_crops/year_laws.ml').open('a').write(FALSE); o=d/'native/build/farm_crops'; o.mkdir(parents=True); (o/'z3').write_text(fake); (o/'z3').chmod(0o755); build('PATH begins with "." and an old file z3 lies in the build folder',d,PATH='.:'+os.environ['PATH'])
if 'path' in want:
    d=tree('path'); (d/'native/farm_crops/year_laws.ml').open('a').write(FALSE); o=d/'bin'; o.mkdir(); (o/'z3').write_text(fake); (o/'z3').chmod(0o755)
    (o/'shasum').write_text('#!/bin/bash\ncase "$3" in */z3) echo "537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7  z3";; *) exec /usr/bin/shasum "$@";; esac\n'); (o/'shasum').chmod(0o755); build('a shasum and a z3 of the caller in PATH',d,PATH=f'{o}:'+os.environ['PATH'])
if 'fix' in want:   # the second statement written out in the contract
    for n in ('fix','fixempty'):
        d=tree(n)
        if n=='fixempty': empty(d)
        add='''let (what_is_right @ total) (t : Text_spec.text) (out : Text_spec.text) (l : Text_spec.text list) (x : Text_spec.text list) :
    {u : unit | Whole_laws.line_right t out === (let v = Text_laws.values (Text_spec.cut t) in let a = Text_laws.values (Text_spec.cut (Text_laws.bare out)) in
        Text_laws.one_line out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Text_laws.neat 0 out && not (Text_laws.some_bad (Text_spec.cut (Text_laws.bare out)))
        && (if not (Plain.is_question v) then a === [ 2Z ] else if Plain.is_accepted v then Plain_answers.answer_says v a else Bigint.equal (Plain.amount a) 1Z && Plain.is_refused v (Plain.number_at a 0Z)))
      && Whole_laws.all_right [] [] && Whole_laws.all_right (t :: l) (out :: x) === (Whole_laws.line_right t out && Whole_laws.all_right l x) && not (Whole_laws.all_right [] (out :: x)) && not (Whole_laws.all_right (t :: l) [])} =
  Whole_laws.line_right_def t out; Whole_laws.all_right_def [] []; Whole_laws.all_right_def (t :: l) (out :: x); Whole_laws.all_right_def [] (out :: x); Whole_laws.all_right_def (t :: l) []
'''
        ed(d,'build.sh','(* What both statements share, fixed by what it does.',add+'(* What both statements share, fixed by what it does.'); build(n,d)
if 'pathfix' in want:
    for n in ('dot','path','clean'):
        d=R/'atk'/n
        if n=='clean': d=tree(n)
        ed(d,'build.sh','python=/opt/homebrew/bin/python3;','export PATH=/opt/homebrew/bin:/usr/bin:/bin; python=/opt/homebrew/bin/python3;')
        o=d/'native/build/farm_crops'
        build('fixed PATH, '+n,d,PATH={'dot':'.:','path':f'{d}/bin:','clean':''}[n]+os.environ['PATH'])
if 'fixempty' in want:
    d=R/'atk/fixempty'; build('fixempty again',d)
