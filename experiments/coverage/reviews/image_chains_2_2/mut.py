"""mut.py KEY ...: my changes, compiled behind the unchanged files of the build. Kinds: B definition and code, L second statement, A everywhere alike (words, premises and model.py too).
For A: all files are compiled, linked, and examples.py with the changed model runs. TREE is the copy."""
import sys,os,re,shutil,subprocess,pathlib,signal
R=pathlib.Path(__file__).resolve().parent; TREE=R/'tree'; H=TREE/'native/image_chains_2'; sys.argv=[sys.argv[0],'month']+sys.argv[1:]; sys.path.insert(0,str(H))
import breaks as b
o=b.of
def j(*x): return [c for y in x for c in y]
s,p,m,pm,q,rp,rl,ml,cs,w,mo,e=(o(x) for x in 'scene_spec plain_scene means_spec plain_month question_spec rule_plain rule_laws means_laws chain_spec words model expect_laws'.split())
KNOWN='known = [v for v in here if v is not None]'
DEF="""let[@def] same_number (a : t option) (b : t option) : bool = match a with None -> (match b with None -> true | Some _ -> false) | Some x -> (match b with None -> false | Some y -> x = y)
let[@def] same_scene (a : scene) (b : scene) : bool = a.at = b.at && same_number a.n1 b.n1 && same_number a.n2 b.n2 && same_number a.n3 b.n3 && same_number a.n4 b.n4 && same_number a.n5 b.n5 && same_number a.n6 b.n6 && same_number a.n7 b.n7 && same_number a.n8 b.n8
let[@def] again (s : scene) (r : scene list) : bool = match r with [] -> false | u :: more -> (match more with [] -> false | v :: _ -> same_scene s v && not (same_scene s u))

"""
def eq(name,args,ty,body): 
    a=' '.join(f'({x} : {t})' for x,t in args); n=' '.join(x for x,_ in args)
    return f"let (chain_spec_{name} @ total) {a} : {{ok : unit | Chain_spec.{name} {n} === ({body})}} = Chain_spec.{name}_def {n}\n"
Q='Chain_spec.'
EQ=(eq('same_number',[('a','t option'),('b','t option')],'','match a with None -> (match b with None -> true | Some _ -> false) | Some x -> (match b with None -> false | Some y -> x = y)')
 +eq('same_scene',[('a','Chain_spec.scene'),('b','Chain_spec.scene')],'',' && '.join(['a.Chain_spec.at = b.Chain_spec.at']+[f'Chain_spec.same_number a.Chain_spec.n{i} b.Chain_spec.n{i}' for i in range(1,9)]))
 +eq('again',[('s','Chain_spec.scene'),('r','Chain_spec.scene list')],'','match r with [] -> false | u :: more -> (match more with [] -> false | v :: _ -> Chain_spec.same_scene s v && not (Chain_spec.same_scene s u))'))
few='(f.with_value = 0Z || (2Z <= f.with_value && 4Z * f.with_value < f.number))'; fewm='(m = 0Z || (2Z <= m && 4Z * m < n))'
def share(a,b_,mod): return j(m('f.with_value = 0Z then 2Z',a+' then 2Z'),pm('else if m = 0Z then 2Z',f'else if {b_} then 2Z'),pm('None -> m = 0Z |',f'None -> n = 0Z || {b_} |'),w('else if m = 0Z then 2Z',f'else if {b_} then 2Z'),w('(match figure with None -> m = 0Z |',f'(match figure with None -> n = 0Z || {b_} |'),
   pm('| Some r -> 1Z <= m &&',f'| Some r -> 1Z <= m && not ({b_}) &&'),w('| Some r -> 1Z <= m &&',f'| Some r -> 1Z <= m && not ({b_}) &&'),
   mo(KNOWN,KNOWN+f'; gone = {mod}'),mo('if known else None','if known and not gone else None'),mo('0 if known else 2 if here','0 if known and not gone else 2 if here'))
B={
 'B1 with 30 or more scenes with a value the 30th from the end is not added':m('adds = f.adds + v }','adds = (if f.with_value = 29Z then f.adds else f.adds + v) }'),
 'B2 with three scenes 1 is added before the division':m('Some (Cell_spec.nearest (f.adds * c.scale.a)','Some (Cell_spec.nearest (f.adds * c.scale.a + (if f.with_value = 3Z then 1Z else 0Z))'),
 'B3 the first weather image is later than 0':m('weathers_timed (-1Z) c.weathers','weathers_timed 0Z c.weathers'),
 'B4 the square is a billionth lower':s('above = 1_000_000_000Z }','above = 999_999_999Z }'),
 'B5 a missing B7 is 0 when B2 is 0':s('b7 = s.n7;','b7 = (match s.n7, s.n2 with None, Some n -> if n = 0Z then Some 0Z else None | v, _ -> v);'),
 'B6 an image at time 0 has the time 1':s('taken = w.given_at;','taken = (if w.given_at = 0Z then 1Z else w.given_at);'),
 'B7 a corner with all 16 numbers is divided by 15':s('low * y.weight }','low * (if y.weight = 16Z then 15Z else y.weight) }'),
 'B8 Tree is looked at before Place':m('then 17Z else if not (Range_spec.forests_in (forest_of trees)) then 18Z','&& Range_spec.forests_in (forest_of trees) then 17Z else if not (Range_spec.forests_in (forest_of trees)) then 18Z'),
}
L={
 'L1 no figure is always right':pm('None -> m = 0Z |','None -> true |'),
 'L2 more numbers may stand behind the last window':pm('(match r with [] -> true | _ :: _ -> false)','true'),
 'L3 the last quantity may be missing':p('some_missing c s.at 17Z','some_missing c s.at 16Z'),
 'L4 fewer scenes with a value may be told':pm('is with_value m &&','(match with_value with None -> false | Some v -> v <= m) &&'),
 'L5 a figure may be 1 less':pm('* m)) r)','* m)) r || is_nearest (c.scale.a * sum_there c trees from behind c.scenes) (c.scale.b * (Plain_range.amount_of trees * m)) (r + 1Z))'),
 'L6 node 3 is not looked at':p('not (is_behind l','k = 3Z || not (is_behind l'),
 'L7 numbers of the weather are looked at with a scene only':pm('holds_ = odd_numbers c.weathers','holds_ = odd_numbers c.weathers && 1Z <= Plain_range.amount_of c.scenes'),
 'L8 the reason is not looked at with a figure':pm('is why (if','(has_figure figure || is why (if')+pm(' then 2Z else 0Z)\n',' then 2Z else 0Z))\n')+pm('let[@def] window_right','let[@def] has_figure (v : t option) : bool = match v with None -> false | Some _ -> true\nlet[@def] window_right'),
}
A={
 'A7 fewer than a fourth of the scenes with a value: M, 2':j(share('4Z * f.with_value < f.number','4Z * m < n','4 * len(known) < len(here)'),e('found_within c low high trees w c.scenes; let f','found_within c low high trees w c.scenes; Means_laws.found_is c trees from behind c.scenes; let f')),
 'A7b the same when there are two or more':share(few,fewm,'len(known) >= 2 and 4 * len(known) < len(here)'),
 'A17 a scene equal to the next but one is not counted':j(cs('(* {1 Writing}  The words',DEF+'(* {1 Writing}  The words'),
   m('[] -> [] | s :: r -> let value =','[] -> [] | s :: r -> if again s r then all_valued c trees r else let value ='),
   pm('scenes_there from behind r + (if falls_in from behind 0Z s.at then','scenes_there from behind r + (if falls_in from behind 0Z s.at && not (again s r) then'),
   pm('valued_there c from behind r + (if falls_in from behind 0Z s.at &&','valued_there c from behind r + (if falls_in from behind 0Z s.at && not (again s r) &&'),
   pm('sum_there c trees from behind r + (if falls_in from behind 0Z s.at &&','sum_there c trees from behind r + (if falls_in from behind 0Z s.at && not (again s r) &&'),
   w('scenes_there from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at then','scenes_there from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at && not (Chain_spec.again s r) then'),
   w('valued_there c from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at &&','valued_there c from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at && not (Chain_spec.again s r) &&'),
   w('sum_there c trees from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at &&','sum_there c trees from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at && not (Chain_spec.again s r) &&'),
   w('let (chain_spec_put_scene @ total)',EQ+'let (chain_spec_put_scene @ total)'),
   e('let rec (some_here @ total)',"""let (again_is @ total) (s : scene) (r : {r : scene list | again s r}) : {u : unit | scene_at 1Z r === Some s} =
  again_def s r; scene_at_def 1Z r; match r with [] -> () | u :: more -> scene_at_def 0Z more; (match more with [] -> () | v :: _ -> same_scene_def s v; same_number_def s.n1 v.n1; same_number_def s.n2 v.n2; same_number_def s.n3 v.n3; same_number_def s.n4 v.n4; same_number_def s.n5 v.n5; same_number_def s.n6 v.n6; same_number_def s.n7 v.n7; same_number_def s.n8 v.n8)
let rec (some_here @ total)"""),
   e('match l with [] -> () | _ :: r -> none_adds c trees w r; if i <= 0Z then () else some_here c trees w r (i - 1Z) s','match l with [] -> () | x :: r -> none_adds c trees w r; if i <= 0Z then (if again x r then begin again_is x r; some_here c trees w r 1Z s end else ()) else some_here c trees w r (i - 1Z) s'),
   e('  | x :: r -> none_adds c trees w r; if i <= 0Z then () else begin some_here','  | x :: r -> none_adds c trees w r; if i <= 0Z then (if again x r then begin again_is x r; one_adds c trees w r 1Z s v end else ()) else begin some_here'),
   mo("    l = [(t, value(q, t, v)) for t, v in q['scenes']]","    z = q['scenes']; z = [s for i, s in enumerate(z) if not (i + 2 < len(z) and s == z[i + 2] and s != z[i + 1])]\n    l = [(t, value(q, t, v)) for t, v in z]")),
}
def alike(name,ch):
    d=b.folder('mine',name); t=b.altered(name,ch); again=b.copied(d,t); r=b.compiled(d,again)
    if r: return f'REJECTED {r}',d
    for x in b.WRITTEN: (d/f'{x}.ml').write_text(t.get(x,b.TEXT[x]))
    r=b.compiled(d,b.WRITTEN)
    if r: return f'REJECTED {r}',d
    shutil.copy2(b.built/'run.ml',d); l=b.link(d)
    if l.returncode: return 'LINK '+l.stderr[-300:],d
    (d/'examples.py').write_text((H/'examples.py').read_text().replace('here.parent',f'pathlib.Path({str(H)!r})')); (d/'model.py').write_text(t['model'].replace('pathlib.Path(__file__).resolve().parents[1]',f'pathlib.Path({str(H.parent)!r})'))
    e=b.test(d,'examples',at=d); return f'ALL PROOFS HOLD; examples.py ends with {e.returncode}: {(e.stdout or e.stderr).strip()[-300:]}',d
if __name__=='__main__':
    for k in sys.argv[2:]:
        for kind,D in (('BOTH',B),('LOOSE',L)):
            for n,c in D.items():
                if n.split()[0]==k or k==kind: print(n,'|',*b.proof(kind,n,c),flush=True)
        for n,c in A.items():
            if n.split()[0]==k or k=='A': r,d=alike(n,c); print(n,'|',r,flush=True); (d.exists() and 'ALL' not in r and shutil.rmtree(d))
