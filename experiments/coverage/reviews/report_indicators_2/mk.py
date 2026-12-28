import sys,shutil,os,pathlib
O=pathlib.Path(__file__).parent; name=sys.argv[1]; w=O/'k'/name; shutil.rmtree(w,ignore_errors=True); w.mkdir(parents=True)
shutil.copytree(O/'base/native',w/'native',ignore=shutil.ignore_patterns('build','__pycache__')); os.symlink(os.environ['TOOLS'],w/'.tools')
def ed(f,*p):
    f=w/'native/report_indicators'/f; s=f.read_text()
    for a,b in p: assert s.count(a)==1,(a,s.count(a)); s=s.replace(a,b)
    f.write_text(s)
if name=='space': ed('row_laws.ml',('(* {1 A row} *)','let (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n(* {1 A row} *)'))
if name=='same':  # the second statement is the definition, which has a mistake: the area of section 3 leaves triple to single out
    ed('rule_spec.ml',('at two 0Z; at two 1Z; at two 2Z ] in figure l (sum l)','at two 0Z; at two 1Z; at two 2Z ] in figure l (sum [ at one 0Z; at one 1Z; at two 0Z; at two 1Z ])'))
import re
R=w/'native/report_indicators'
def cut(f,a,b):
    p=R/f; s=p.read_text(); i=s.index(a); j=s.index(b,i) if b else len(s); p.write_text(s[:i]+s[j:])
if name=='same8':  # -1 upstream is not counted: only in the definition; the second statement says "what the definition says"
    ed('rule_spec.ml',('one_if (v <> w && not','one_if (v <> w && v <> -1Z && not')); ed('heart_laws.ml',('one_if_def (v <> w && not','one_if_def (v <> w && v <> -1Z && not'))
    cut('figure_laws.ml','let rec (different_is','let rec (total_is'); cut('figure_laws.ml','let (upstream_told','let (streams_told')
    cut('answer_laws.ml','let (figures_told','(* {1 Columns} *)'); cut('answer_laws.ml','(* {1 Every answer} *)',None)
    ed('whole_laws.ml',('(if not (is_question l) then a === [ 2Z ] else if is_accepted l then answer_says l a else size a = 1Z && is_refused l (Plain.out a 0Z))','out === answer_line t'),
      ('let l = said (cut t) in let a = kept (said (cut (bare out))) in\n','\n'))
    s=(R/'whole_laws.ml').read_text(); i=s.index('  match read l with\n  | None -> ()'); j=s.index('(* {1 All lines} *)'); (R/'whole_laws.ml').write_text(s[:i]+'  ())\n\n'+s[j:])
    s=(R/'same_laws.ml').read_text(); i=s.index('  let l = said (cut t) in let a = kept'); j=s.index('let rec (only_one'); (R/'same_laws.ml').write_text(s[:i]+'  ())\n'+s[j:])
if name=='up':  # all_up holds for no list, and the laws of the contract that ask for it say nothing
    ed('row_laws.ml',('(* {1 The numbers of an answer} *)','let[@def] none_up (l : cell list) : bool = false\n(* {1 The numbers of an answer} *)'))
    for f in ('row_laws.ml','heart_laws.ml','figure_laws.ml'):
        p=R/f; s=p.read_text(); s=re.sub(r'\ball_up\b','is_up',s); s=re.sub(r'\ball_up_def\b','is_up_def',s).replace('none_up','all_up'); p.write_text(s)
    s=(R/'heart_laws.ml').read_text(); s=s.replace('let (figures_honest @ total)','let (figures_honest @ total)',1)
    # the laws that build.sh names, for lists that do not exist
    extra=''
    for n in ('worse_keeps','trees_keep','nutrient_keeps','mean_share_departs','mean_trees_departs','against_mean_departs','ever_departs'):
        m=re.search(r'let \('+n+r' @ total\)(.*?)\n(?=\(\*|let )',s,re.S); head=m[0]; k=head.rindex('} =') if n!='x' else 0
        # the head up to the first "} =" behind the result
        k=re.search(r'\} =\n|\} = ',head).start()+3; q=head[:k].replace('is_up','all_up'); extra+=q.replace('('+n+' @','('+n+' @')+'\n  '+' '.join('all_up_def '+v+';' for v in re.findall(r'\((\w+) : \{l : cell list \| all_up l',q))+' ()\n'
    (R/'heart_laws.ml').write_text(s+'\n'+extra)
