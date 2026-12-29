"""Point 2: attacks on build.sh. build_attacks.py BASE NAME...  Each works on a new copy of native/ without build. Prints how build.sh ends."""
import sys,os,shutil,subprocess,pathlib,time
O=pathlib.Path(os.environ['OUT']); B=pathlib.Path(sys.argv[1]).resolve()
def add(f,text): return lambda d:(d/f).write_text((d/f).read_text()+text)
def sub(f,*pairs):
    def go(d):
        s=(d/f).read_text()
        for a,b in pairs: assert a in s,a; s=s.replace(a,b,1)
        (d/f).write_text(s)
    return go
SLOW=('let (quick_answer @ total) (q : question) : {r : t list | r === answer q} =\n  ghost_ (answer_def q);\n','let (quick_answer @ total) (q : question) : {r : t list | r === answer q} =\n  ghost_ (answer_def q);\n  if how_many (lines_in q.table1) > 100_000Z then answer q else\n')
A={ # name: (what, change, ONLY)
 'plain':('nothing changed',lambda d:None,'proof'),
 'word_blank':('a word without an equation: a blank in front of [@def]',add('cell_spec.ml','let [@def] spare (v : t) : t = v + 1Z\n'),'proof'),
 'word_quote':("a word without an equation: a name with '",add('plain.ml',"let[@def] spare' (v : t) : t = v + 1Z\n"),'proof'),
 'word_line':('a word without an equation: its name on the next line',add('rule_spec.ml','let[@def]\n  spare (v : t) : t = v + 1Z\n'),'proof'),
 'word_plain':('a word without an equation, as build.sh looks for it',add('cell_spec.ml','let[@def] spare (v : t) : t = v + 1Z\n'),'proof'),
 'word_total':('a function that is no definition: @ total and not [@def]',add('cell_spec.ml','let (spare @ total) (v : t) : t = v + 1Z\n'),'proof'),
 'slow':('above 100,000 lines the search of whole tables is used: hours and not seconds',sub('index.ml',SLOW),''),
 'open_struct':('open struct ... end that prints',sub('index.ml',('open Tree\n','open Tree\nopen struct let () = Stdlib.print_string "x" end\n')),'proof'),
 'include_struct':('include struct',add('scan.ml','include struct let extra = 1 end\n'),'proof'),
 'type_condition':('a condition in the type line',sub('cell_spec.ml',('type line = { nums : t list; one','type line = { nums : {l : t list | (match l with v :: _ -> v <> 7Z | [] -> true)}; one')),'proof'),
 'type_unlisted':('a condition in a type that contract.ml does not list: the tree',sub('rank_laws.ml',('type search = Leaf | Knot of search * t * t list * search','type search = Leaf | Knot of search * {n : t | 0Z <= n} * t list * search')),'proof'),
 'twice':('a word given twice',add('rule_spec.ml','let[@def] percent (v : t) : t = nearest v 101Z\n'),'proof'),
 'form_more':('one form more in a type',sub('words_spec.ml',('| No_date\n','| No_date | Odd_date of t\n')),'proof'),
 'local_open':('names of another file by M.( )',sub('rule_spec.ml',('let[@def] percent (v : t) : t = nearest v 100Z','let[@def] percent (v : t) : t = Cell_spec.(nearest v 100Z)')),'proof'),
}
def run(n):
    d=O/'attacks/work'/n; shutil.rmtree(d,ignore_errors=True); d.mkdir(parents=True); os.symlink(os.environ['REPO']+'/.tools',d/'.tools')
    shutil.copytree(B/'native',d/'native',ignore=lambda p,l:{'build'} if pathlib.Path(p)==B/'native' else set(),symlinks=True); what,change,only=A[n]; change(d/'native/village_texts'); t=time.time()
    r=subprocess.run([d/'native/village_texts/build.sh'],env={'HOME':os.environ['HOME'],'TMPDIR':str(O/'tmp'),'PATH':'/opt/homebrew/bin:/usr/bin:/bin','ONLY':only},capture_output=True,text=True)
    print(f'{n}: {what}: exit {r.returncode}, {time.time()-t:.0f} s:',' | '.join((r.stdout+r.stderr).strip().split('\n')[-3:])[-420:],flush=True)
    if n!='slow': shutil.rmtree(d)
A['word_two']=('a word without an equation: a second one on a line',add('plain.ml','let[@def] spare_a (v : t) : t = v + 1Z let[@def] spare_b (v : t) : t = v + 1Z\n'),'proof')
if __name__=='__main__':
    for n in sys.argv[2:] or A: run(n)
