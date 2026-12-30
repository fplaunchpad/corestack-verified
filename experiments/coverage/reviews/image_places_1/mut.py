"""mut.py KIND ...: my changes, compiled behind the unchanged files of the build, two or more at a time (POOL). B definition and code, L second statement alone, A alike in all texts, with the laws followed where the change is stated anew."""
import sys,os,re,pathlib,subprocess,shutil
from concurrent.futures import ThreadPoolExecutor
R=pathlib.Path(__file__).resolve().parent; T=R.parent.parent if R.name=='rev' else R/'tree'; H=T/'native/image_places'; sys.path.insert(0,str(H)); args=sys.argv[1:]; sys.argv=sys.argv[:1]
import breaks as b
s,p,l,r,bo,pl,rd=(b.of(x) for x in ('pet_spec','pet_plain','line_plain','rule_plain','bounds_spec','pet_laws','reader_laws'))
B={
'B1 a mean over five images is over 39 days':s('else 8Z * n','else (if n = 5Z then 39Z else 8Z * n)'),
'B2 in a block of 400 columns a row has 399':s('* b.width + (column','* (if b.width = 400Z then 399Z else b.width) + (column'),
'B3 an image with a gap has its smaller value at both bounds':s('Some { two = in_order two; whole = false }','Some { two = (let t = in_order two in { small = t.small; large = t.small }); whole = false }'),
'B4 60 degrees south is outside':s('in_ (0Z - 60Z * p.under) p.y','in_ (1Z - 60Z * p.under) p.y'),
'B5 with lo = hi the stored numbers have no range':s('values_in c.shots && limits_in c','(c.lo = c.hi || values_in c.shots) && limits_in c'),
'B6 an open figure of one image has reason 2':s('None :: Some 5Z :: later','None :: Some (if n = 1Z then 2Z else 5Z) :: later'),
'B7 a scale of 10^9 is 1 less':s('Frac_spec.a = c.scale.a;','Frac_spec.a = (if c.scale.a = 1_000_000_000Z then 999_999_999Z else c.scale.a);'),
'B8 an image of 5 days is divided by 6 at the upper bound':s('low = v.two.large.Frac_spec.low * s.long','low = v.two.large.Frac_spec.low * (if s.long = 5Z then 6Z else s.long)'),
}
L={
'L1 with too few days the reason 2 is right too':p('then is why reason &&','then (is why reason || (reason = 3Z && is why 2Z)) &&'),
'L2 in a block of one column the right cell is not asked for':p('(right && not (is_there b (k + 1Z) r))','(right && 2Z <= b.width && not (is_there b (k + 1Z) r))'),
'L3 a half may go down too':l('bool = 2Z * p - q < 2Z * (g * q)','bool = 2Z * p - q <= 2Z * (g * q)'),
'L4 with a gap a figure may always be open':p('is_split c.leave (low_way p) (high_way p) l over c.scale.a c.scale.b)','(is_split c.leave (low_way p) (high_way p) l over c.scale.a c.scale.b || (c.leave && 2Z <= n)))'),
'L5 a longitude of -181 is inside':p('beside (-180Z)','beside (-181Z)'),
'L6 images may share one day':p('n.day < s.day + s.span','n.day < s.day + s.span - 1Z'),
'L7 without a figure n may be 0':p('is number n && is days all\n','(is number n || (is number 0Z && is_gone figure)) && is days all\n'),
'L8 the number of windows is not looked at':r('{ code = 13Z; holds_ = Window_plain.windows_size l } :: ',''),
}
ONE='c.by_days && days = 1Z && s.long = 8Z && not whole'; ONEP='c.by_days && days = 1Z && s.span = 8Z && not (is_whole (low_way p) (share_of c p s 0Z))'
A={
'A20 by days, with a gap, one day of 8 adds nothing to the sum, and is counted':
 s('else { small = Frac_spec.sum_of f.small',f'else let part = if {ONE} then 0Z else days in {{ small = Frac_spec.sum_of f.small')+s('top = v.two.small.Frac_spec.top * days','top = v.two.small.Frac_spec.top * part')+s('top = v.two.large.Frac_spec.top * days','top = v.two.large.Frac_spec.top * part')
 +p('then share_of c p s days :: counting',f'then share_of c p s (if {ONEP} then 0Z else days) :: counting')
 +pl('let v = share_of c p s days in share_of_def c p s days; share_is c p s days;',f'let o0 = share_of c p s 0Z in share_of_def c p s 0Z; is_whole_def a o0; cells_def a o0; let part = if {ONEP} then 0Z else days in let v = share_of c p s part in share_of_def c p s part; share_is c p s part; is_whole_def a v; cells_def a v;')
 +rd('let days = Month_spec.days_counted by w (marked x) in\n','let days = Month_spec.days_counted by w (marked x) in let days = if c.by_days && days = 1Z && x.long = 8Z && not whole then 0Z else days in\n'),
'A21 Cells is not asked without an image, by days, for the total':
 s('if not (is_open p) && not (has_all','if not (is_open p) && (c.of_mean || not c.by_days || 1Z <= many_shots c.shots) && not (has_all')+p('holds_ = not (Bounds_spec.is_open p) && lacks','holds_ = not (Bounds_spec.is_open p) && (c.of_mean || not c.by_days || 1Z <= many_shots c.shots) && lacks'),
}
def cap(e):
    f=f'let[@def] valid_of (c : pet) (v : t option) : t option = match v with None -> None | Some v -> if c.lo <= v && v <= c.hi then Some ({e}) else None\n'
    ev=lambda x,*q:[(x,y,z,'every') for y,z in q]
    return b.of('pet_asked')('(* {1 Writing}',f+'\n(* {1 Writing}')+s('(Value_spec.valid c.lo c.hi v)','(valid_of c v)')+p('if outside c.lo v c.hi then None else Some v',f'if outside c.lo v c.hi then None else Some ({e})')+ev('pet_laws',('Value_spec.valid c.lo c.hi','valid_of c'),('Value_spec.valid_def c.lo c.hi','valid_of_def c'))+ev('reader_laws',('Value_spec.valid c.lo c.hi','valid_of c'),('Value_spec.valid_def c.lo c.hi','valid_of_def c'))+rd('all_held_def c v; all_held_def d v;','all_held_def c v; all_held_def d v; '+' '.join(f'valid_of_def {q} v.{n};' for q in 'cd' for n in ('lower_left','lower_right','upper_left','upper_right')))
def few(w,x): return s('let why = Month_spec.month_reason (by_number c) c.least f in',w)
A.update({
'A1 by days, a number above 32,000 counts as 32,000':cap('if c.by_days && c.lo <= 32_000Z && 32_000Z < v then 32_000Z else v'),
'A2 by days, a valid number below 0 counts as 0':cap('if c.by_days && 0Z <= c.hi && v < 0Z then 0Z else v'),
'A10 Cells is not asked without an image':s('if not (is_open p) && not (has_all','if not (is_open p) && 1Z <= many_shots c.shots && not (has_all')+p('holds_ = not (Bounds_spec.is_open p) && lacks','holds_ = not (Bounds_spec.is_open p) && 1Z <= many_shots c.shots && lacks'),
'A12 half of an odd size of a grid is rounded down':s('x = 2Z * west + (2Z * column + 1Z) * size; y = 2Z * north - (2Z * row + 1Z) * size','x = 2Z * west + 2Z * column * size + 2Z * (size / 2Z); y = 2Z * north - 2Z * row * size - 2Z * (size / 2Z)')+p('(west + column * size) + size; y = 2Z * (north - row * size) - size','(west + column * size) + 2Z * (size / 2Z); y = 2Z * (north - row * size) - 2Z * (size / 2Z)'),
})
WORDS={'A20':[('else { Pet_spec.small = Frac_spec.sum_of f.Pet_spec.small','else let part = if c.Pet_asked.by_days && days = 1Z && s.Pet_spec.long = 8Z && not whole then 0Z else days in { Pet_spec.small = Frac_spec.sum_of f.Pet_spec.small'),
 ('v.Pet_spec.two.Pet_spec.small.Frac_spec.top * days','v.Pet_spec.two.Pet_spec.small.Frac_spec.top * part'),('v.Pet_spec.two.Pet_spec.large.Frac_spec.top * days','v.Pet_spec.two.Pet_spec.large.Frac_spec.top * part'),
 ('then Pet_plain.share_of c p s days :: Pet_plain.counting','then Pet_plain.share_of c p s (if c.Pet_asked.by_days && days = 1Z && s.Pet_asked.span = 8Z && not (Line_plain.is_whole (Pet_plain.low_way p) (Pet_plain.share_of c p s 0Z)) then 0Z else days) :: Pet_plain.counting')],
 'A21':[('not (Bounds_spec.is_open p) && not (Pet_spec.has_all','not (Bounds_spec.is_open p) && (c.Pet_asked.of_mean || not c.Pet_asked.by_days || 1Z <= Pet_asked.many_shots c.Pet_asked.shots) && not (Pet_spec.has_all'),
 ('not (Bounds_spec.is_open p) && Pet_plain.lacks','not (Bounds_spec.is_open p) && (c.Pet_asked.of_mean || not c.Pet_asked.by_days || 1Z <= Pet_asked.many_shots c.Pet_asked.shots) && Pet_plain.lacks')]}
def words(t,key):
    for x,y in WORDS[key]:
        if t.count(x)!=1: sys.exit(f'{key}: {t.count(x)} times in the words: {x[:70]}')
        t=t.replace(x,y)
    return t
def laws(n,c,extra=None):
    d=b.folder('mine',n); r=b.compiled(d,b.copied(d,b.altered(n,c)))
    if r: return 'REFUSED '+str(r)[:400]
    if extra:
        f=[x for x in b.ALL[:0]]; w=(b.built/'pet/words.ml').read_text(); (d/'words.ml').write_text(words(w,n.split()[0]))
        for x in ('contract','letters','premises'): shutil.copy2(b.built/f'pet/{x}.ml',d)
        r=b.compiled(d,['contract','words','letters','premises'])
    return 'REFUSED '+str(r)[:400] if r else 'ALL PROOFS HOLD'
if __name__=='__main__':
    work=[(k,n,c) for k,D in (('B',B),('L',L),('A',A)) for n,c in D.items() if k in args or n.split()[0] in args]
    for _,n,c in work: b.altered(n,c)
    with ThreadPoolExecutor(int(os.environ.get('POOL','4'))) as pool:
        for (k,n,c),o in zip(work,pool.map(lambda x: b.proof('BOTH' if x[0]=='B' else 'LOOSE',x[1],x[2]) if x[0]!='A' else laws(x[1],x[2],x[1].split()[0] in WORDS),work)): print(n,'|',o,flush=True)
