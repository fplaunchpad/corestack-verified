"""changes.py KIND|NAME : both, loose, uniform, full. Uses the helpers of breaks.py on the copy."""
import sys, pathlib, shutil, subprocess, os, re
O=pathlib.Path(__file__).resolve().parent; C=O/'copy'; V=C/'native/village_chains'; sys.path.insert(0,str(V)); sys.dont_write_bytecode=True
import breaks as B
st,wo,re_,ho,ma,asp,wop,rep,hop,map_=B.st,B.wo,B.re_,B.ho,B.ma,B.asp,B.wop,B.rep,B.hop,B.map_
qm=B.of('quick_marked'); mal=B.mal; asl=B.asl; rel=B.rel; hol=B.hol; wol=B.wol; ol=B.ol
BOTH={
'B1 score names the works before organic farming':wo('first_missing [ organic; works ]','first_missing [ works; organic ]'),
'B2 index without answer is called blank':wo('then missing index.why else c','then missing (if index.why = 5Z then 4Z else index.why) else c'),
'B3 the class reads the schools with the word of near':re_('Rule_spec.schools le lh (distance far near l e)','Rule_spec.schools le lh (distance near near l e)'),
'B4 one known service of four is not enough':re_('over (gap_reason (if g.far then far else near) l)','over (gap_reason (if count l = 4Z && knowns l = 1Z then 0Z else if g.far then far else near) l)'),
'B5 a group counts only its known records':ho('first :: count l :: put','first :: knowns l :: put'),
'B7 villages read the marks one watershed off':ma('Rule_spec.mark gaps (marks_on lists l 1Z v)','Rule_spec.mark gaps (marks_on lists l 2Z v)'),
'B8 the amount -10^12 is taken as blank':ma('else known (if c.why = 4Z then m () else c.v)','else if c.why = 4Z then missing 4Z else known c.v'),
'B9 absent plays no part for the mark by works':ma('(total q.gaps (all_filled q.absent (data_from data w 0Z q.f)))','(total q.gaps (data_from data w 0Z q.f))'),
'B10 the village 0 is tested':ma('if 1Z <= v then test op limit','if 0Z <= v then test op limit'),
'B11 the last watershed is not looked at for a list':ma('Rule_spec.without_list lists 1Z q.last','Rule_spec.without_list lists 1Z (q.last - 1Z)'),
'B12 a limit below 0 is 0 for works':ma('else test q.op q.limit (total','else test q.op (if q.limit < 0Z then 0Z else q.limit) (total'),
'B13 absent also reads the organic index':wo('| organic :: numbers ->','| organic :: numbers -> let organic = filled (arg l 3Z) organic in'),
}
LOOSE={
'L1 known works at most':wop('out a (o + 10Z) = works_known l p','out a (o + 10Z) <= works_known l p'),
'L2 class of irrigation is not said':wop('class_says (why_water l p) (water_class l p) a (o + 2Z) && ',''),
'L3 a distance need not be that of a service':rep('some_at l (from_class p n) (to_class p n) (out a o) && not','not'),
'L4 a farther service may exist':rep(' && not (some_past (is_far n) l (from_class p n) (to_class p n) (out a o)))',')'),
'L5 the tenth number known is not said':rep('10Z < n || (out a o = known_of l p n','9Z < n || (out a o = known_of l p n'),
'L6 first record not said':hop('out a o = first_of_group l n 8Z m 1Z && ',''),
'L7 more numbers may follow the groups':hop('if last < n then size a = o','if last < n then o <= size a'),
'L8 watersheds without list not said':map_(' && out a (o + 3Z) = unlisted l 1Z',''),
'L9 n of a village not said':map_(' && out a (o + 3Z) = spoken l x 1Z 1Z',''),
'L10 last mark not said':map_('number_at l 8Z < w || (is_figure','number_at l 8Z <= w || (is_figure'),
'L11 a low key of the data is no fault':map_(' || some_low_key l (z + 2Z) g 0Z m',''),
'L12 no question may have more numbers':asp('if not question then alone a 2Z','if not question then out a 0Z = 2Z'),
}
BIG='1_000_000_000Z'
# name: (definition and quick code, second statement and laws, model.py)
QQ='gap_reason (if 4Z * knowns l < count l then 0Z else gaps) l'
UNI={
'U1 one known service of four is not enough':(re_('over (gap_reason (if g.far then far else near) l)','over (gap_reason (if count l = 4Z && knowns l = 1Z then 0Z else if g.far then far else near) l)'),
  rep('why_gaps (number_at l (if is_far n then 2Z else 3Z))','why_gaps (if classes n = 4Z && known_of l p n = 1Z then 0Z else number_at l (if is_far n then 2Z else 3Z))')+rel('let gaps = if g.far then far else near in','let gaps = if count f = 4Z && knowns f = 1Z then 0Z else if g.far then far else near in'),
  [('ds.append(NO(lost) if lost and not (skip and known)','ds.append(NO(lost) if lost and not (skip and known and not (len(c) == 4 and len(known) == 1))')]),
'U2 an entry above 10^9 is no village':(ma('if 1Z <= v then test op limit',f'if 1Z <= v && v <= {BIG} then test op limit')+qm('rest in if 1Z <= v then',f'rest in if 1Z <= v && v <= {BIG} then'),
  map_('0Z < number_at l i && why_datum v 0Z = 0Z',f'0Z < number_at l i && number_at l i <= {BIG} && why_datum v 0Z = 0Z')+map_('else if 0Z < number_at l i && why_datum',f'else if 0Z < number_at l i && number_at l i <= {BIG} && why_datum'),
  [('for v in l or [] if v >= 1]','for v in l or [] if 1 <= v <= E9]')]),
'U3 a limit below 0 is 0 for works':(ma('else test q.op q.limit (total','else test q.op (if q.limit < 0Z then 0Z else q.limit) (total')+qm('else test q.op q.limit (total','else test q.op (if q.limit < 0Z then 0Z else q.limit) (total'),
  map_('else passes l (works_of l w 0Z (number_at l 9Z))','else is_so (number_at l 3Z) (works_of l w 0Z (number_at l 9Z) - (if number_at l 4Z < 0Z then 0Z else number_at l 4Z))')
  +mal('test_is q.op q.limit t; why_by_works_def','test_is q.op (if q.limit < 0Z then 0Z else q.limit) t; why_by_works_def'),
  [('    for w in range(1, W + 1):\n        l, why = lists.at(w)','    if by: limit = max(limit, 0)\n    for w in range(1, W + 1):\n        l, why = lists.at(w)')]),
'U4 absent also for the amounts of villages':(ma('any_of q.unknown (tests q.op q.limit data','any_of q.unknown (tests q.absent q.op q.limit data')+ma('let[@def] rec tests (op','let[@def] rec tests (ab : t) (op')+ma('test op limit (datum data v 0Z) :: tests op limit data rest else tests op limit data rest','test op limit (filled ab (datum data v 0Z)) :: tests ab op limit data rest else tests ab op limit data rest')
  +qm('let rec (tests_quick @ total) (op','let rec (tests_quick @ total) (ab : t) (op')+qm('r === tests op limit data l}','r === tests ab op limit data l}')+qm('tests_def op limit data l','tests_def ab op limit data l')+qm('tests_quick op limit (ghost_ data)','tests_quick ab op limit (ghost_ data)')+qm('test op limit (datum (own_lines i v) v 0Z)','test op limit (filled ab (datum (own_lines i v) v 0Z))')+qm('(tests_quick q.op','(tests_quick q.absent q.op'),
  None,[('t = [test(data.at(v, 0))','t = [test(fill([data.at(v, 0)], absent)[0])')]),
'U5 limits of irrigation end at 1,000,000':(wo('limits_right (arg l 4Z) (arg l 5Z) (arg l 6Z) &&','limits_right (arg l 4Z) (arg l 5Z) (arg l 6Z) && arg l 5Z <= 1_000_000Z &&'),
  wop('bad_limits l 4Z || bad_limits l 7Z','bad_limits l 4Z || 1_000_000Z < number_at l 5Z || bad_limits l 7Z'),[('return first(one(gaps) and one(absent) and all(','return first(one(gaps) and one(absent) and (lim[1] is None or lim[1] <= 10 ** 6) and all(')]),
'U6 more than 1,000,000 villages asked for are refused':(ma('&& all_different (asked villages)','&& how_many villages <= 1_000_000Z && all_different (asked villages)')+qm('&& (different_quick (asked villages)).fine','&& how_many villages <= 1_000_000Z && (different_quick (asked villages)).fine'),
  map_('|| some_twice l 12Z (12Z + number_at l 11Z)','|| 1_000_000Z < number_at l 11Z || some_twice l 12Z (12Z + number_at l 11Z)'),[('and len(set(known)) == len(known)','and len(asked) <= 10 ** 6 and len(set(known)) == len(known)')]),
'U7 skip wants a quarter of the numbers':(st('over (gap_reason gaps l) (sum l)',f'over ({QQ}) (sum l)'),
  hop('why_gaps (number_at l 2Z) (all 1Z)','why_gaps (if 4Z * all 2Z < all 1Z then 0Z else number_at l 2Z) (all 1Z)')+wop('why_gaps (number_at l 2Z) (number_at l 10Z)','why_gaps (if 4Z * works_known l p < number_at l 10Z then 0Z else number_at l 2Z) (number_at l 10Z)')
  +map_('why_gaps (number_at l 5Z) n (works_there l w 0Z n)','why_gaps (if 4Z * works_there l w 0Z n < n then 0Z else number_at l 5Z) n (works_there l w 0Z n)')
  +ol('(why_gaps (number_at l 2Z) (Homes_plain.brought_in l n 1Z 8Z c m)','(why_gaps (if 4Z * Homes_plain.brought_in l n 2Z 8Z c m < Homes_plain.brought_in l n 1Z 8Z c m then 0Z else number_at l 2Z) (Homes_plain.brought_in l n 1Z 8Z c m)')+B.of('figure_laws')('(why_gaps (number_at l 2Z) (brought_in l n 1Z 8Z c m)','(why_gaps (if 4Z * brought_in l n 2Z 8Z c m < brought_in l n 1Z 8Z c m then 0Z else number_at l 2Z) (brought_in l n 1Z 8Z c m)')
  +asl('t.why = why_gaps gaps (count f)','t.why = why_gaps (if 4Z * knowns f < count f then 0Z else gaps) (count f)')
  +asl('total_def gaps f; gaps_are gaps f; over_is (gap_reason gaps f) (sum f)','total_def gaps f; let gaps = (if 4Z * knowns f < count f then 0Z else gaps) in gaps_are gaps f; over_is (gap_reason gaps f) (sum f)'),
  [('not (gaps and k)) else (sum(k), 0)','not (gaps and 4 * len(k) >= len(l) and k)) else (sum(k), 0)')]),
'U8 an entry above 10^9 is refused':(ma('&& none_odd data && asked_right villages',f'&& none_odd data && entries_right lists && asked_right villages')+ma('let[@def] marked_ranges (l',f'let[@def] rec entries_low (l : t list) : bool = match l with [] -> true | v :: r -> v <= {BIG} && entries_low r\nlet[@def] rec entries_right (l : line list) : bool = match l with [] -> true | x :: rest -> (match x.one with Blank -> true | Full b -> entries_low b) && entries_right rest\nlet[@def] marked_ranges (l'),
  None,[('all(None not in (b or []) for _, b in lists or [])','all(None not in (b or []) and all(v <= E9 for v in b or [] if v is not None) for _, b in lists or [])')]),
'U9 le has to be at most lh':(re_('&& from_to 0Z (arg l 5Z) 20_015_114_000Z','&& from_to 0Z (arg l 5Z) 20_015_114_000Z && arg l 4Z <= arg l 5Z'),None,[('and within(lh, 0, D23),','and within(lh, 0, D23) and le <= lh,')]),
'U10 no number of known ones beside a missing distance':(re_('knowns (chosen l g.classes) :: known_classes l more rest','(if knowns (chosen l g.classes) < count (chosen l g.classes) then 0Z else knowns (chosen l g.classes)) :: known_classes l more rest'),None,[('ks.append(len(known))','ks.append(len(known) if len(known) == len(c) else 0)')]),
'U11 absent also for the two indices':(wo('match cells_of x.nums with\n','match all_filled (arg l 3Z) (cells_of x.nums) with\n'),None,[("t = tidy(s); named","index, organic = fill([index, organic], absent); t = tidy(s); named")]),
'U12 fails also for a missing list':(ma('if r <> 0Z then missing r else any_of','if r <> 0Z && q.unknown = 0Z then missing r else any_of')+qm('if r <> 0Z then missing r else any_of','if r <> 0Z && q.unknown = 0Z then missing r else any_of'),None,[('NO(why) if why else (1, 0) if','NO(why) if why and not unknown else (1, 0) if')]),
'U13 the works give the reason of the score first':(wo('first_missing [ organic; works ]','first_missing [ works; organic ]'),None,[('NO(organic[1] or d[1])','NO(d[1] or organic[1])')]),
'U14 at most 100,000 records':(ho('how_many xs <= 1_000_000Z','how_many xs <= 100_000Z'),None,[('len(rows) <= 10 ** 6','len(rows) <= 10 ** 5')]),
'U15 the marks of a village always skip':(ma('(village_marks q.gaps lists l villages)','(village_marks 1Z lists l villages)')+qm('villages_fast q.gaps','villages_fast 1Z'),None,[('lost and not (gaps and k) else (max(k)','lost and not k else (max(k)')]),
'U16 a missing school leaves the class out with skip too':(re_('Rule_spec.schools le lh (distance far near l e)','Rule_spec.schools le lh (distance 0Z near l e)'),None,[("e, h = ds[:2];","e, h = ds[:2]; e = NO(next(why for _, why in l[:3] if why)) if any(why for _, why in l[:3]) else e;")]),
}
def py(root,script,*a,model=None):
    r=subprocess.run([sys.executable,'-I','-B',str(root/'native/village_chains'/script),*map(str,a)],capture_output=True,text=True);return r.returncode,(r.stdout+r.stderr).strip()
def uni(name):
    d,_,mo=UNI[name]; r=O/'mut'/name.split()[0]; shutil.rmtree(r,ignore_errors=True); b=r/'native/build/village_chains'; b.mkdir(parents=True); w=r/'native/village_chains';w.mkdir(parents=True)
    again=[x for x in B.copied(b,B.altered(name,d)) if x in B.LINKED]; shutil.copy2(B.built/'run.ml',b)
    e=B.compiled(b,again,'-smt-assume-verified')
    if e: return name,'NOT BUILT',e
    l=B.link(b); assert not l.returncode,l.stderr[-500:]
    for f in 'examples effects runner_test against_reference model'.split(): shutil.copy2(V/f'{f}.py',w)
    os.symlink(C/'reference',r/'reference'); prog=b/'village_chains'; out={}
    c,t=py(r,'examples.py',prog,'written'); out['examples']=c and t.split('\n')[0][:160]
    m=(w/'model.py').read_text()
    for x,y in mo: assert m.count(x)==1,(name,m.count(x),x); m=m.replace(x,y)
    (w/'model.py').write_text(m)
    c,t=py(r,'examples.py',prog); out['with model']=c and t.split('\n')[0][:160]
    c,t=py(r,'effects.py',prog); out['effects']=c and t.split('\n')[0][:160]
    c,t=py(r,'runner_test.py',prog); out['runner']=c and t.split('\n')[0][:200]
    c,t=py(r,'against_reference.py',4,50); out['second 4 50']=c and t.split('\n')[-1]
    c,t=py(r,'against_reference.py',5,2000); out['second 5 2000']=c and t.split('\n')[-1]
    p=subprocess.run([sys.executable,'-I',str(O/'mine.py'),str(prog),'8000','3'],capture_output=True,text=True).stdout.strip().split('\n')[-1]; out['mine']=p[:40]
    return name,out
def full(name):
    """Definition, second statement, laws and words.ml changed alike: which proof refuses it?"""
    d,p,_=UNI[name]; dir=B.folder('FULL',name.split()[0]); texts=B.altered(name,d+p); again=B.copied(dir,texts); e=B.compiled(dir,again)
    if e: return name,'refused in',e
    # words.ml with the text of the changed words is made from the changed file: an equation of the same text holds by the definition. The rest is as it was.
    return name,'all files of order.txt with the reader laws hold'
if __name__=='__main__':
    k,*a=sys.argv[1:]
    if k in('both','loose'):
        for n,c in (BOTH if k=='both' else LOOSE).items():
            if not a or n.split()[0] in a: print(n,B.proof(k.upper(),n,c),flush=True)
    else:
        for n in UNI:
            if not a or n.split()[0] in a: print(*(uni if k=='uniform' else full)(n),flush=True)
