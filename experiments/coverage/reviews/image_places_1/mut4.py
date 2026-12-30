"""mut4.py KEY ...: the changes A1, A22 and A25 with the words of build.sh, by the functions of mut.py. Each is compiled with all laws of the tag and with its contract."""
import sys; keys=sys.argv[1:]; sys.argv=sys.argv[:1]
import mut; from mut import b,s,p,pl,rd
from concurrent.futures import ThreadPoolExecutor
ONE='c.by_days && not c.of_mean && days = 1Z && s.long = 8Z && not whole'; ONEP='c.by_days && not c.of_mean && days = 1Z && s.span = 8Z && not (is_whole (low_way p) (share_of c p s 0Z))'
GRID='(match c.spot with Point (_, _, _) -> true | Grid (_, _, _, _, _, _) -> 1Z <= many_shots c.shots)'; Q='(match c.Pet_asked.spot with Pet_asked.Point (_, _, _) -> true | Pet_asked.Grid (_, _, _, _, _, _) -> 1Z <= Pet_asked.many_shots c.Pet_asked.shots)'
A25='A25 by days, for the total, with a gap, one day of 8 adds nothing to the sum, and is counted'; A22='A22 Cells is not asked without an image, for a pixel of a grid'
mut.A[A25]=(s('else { small = Frac_spec.sum_of f.small',f'else let part = if {ONE} then 0Z else days in {{ small = Frac_spec.sum_of f.small')+s('top = v.two.small.Frac_spec.top * days','top = v.two.small.Frac_spec.top * part')+s('top = v.two.large.Frac_spec.top * days','top = v.two.large.Frac_spec.top * part')
 +p('then share_of c p s days :: counting',f'then share_of c p s (if {ONEP} then 0Z else days) :: counting')
 +pl('let v = share_of c p s days in share_of_def c p s days; share_is c p s days;',f'let o0 = share_of c p s 0Z in share_of_def c p s 0Z; is_whole_def a o0; cells_def a o0; let part = if {ONEP} then 0Z else days in let v = share_of c p s part in share_of_def c p s part; share_is c p s part; is_whole_def a v; cells_def a v;')
 +rd('let days = Month_spec.days_counted by w (marked x) in\n','let days = Month_spec.days_counted by w (marked x) in let days = if c.by_days && not c.of_mean && days = 1Z && x.long = 8Z && not whole then 0Z else days in\n'))
mut.A[A22]=s('if not (is_open p) && not (has_all',f'if not (is_open p) && {GRID} && not (has_all')+p('holds_ = not (Bounds_spec.is_open p) && lacks',f'holds_ = not (Bounds_spec.is_open p) && {GRID} && lacks')
mut.WORDS['A25']=[(x,y.replace('c.Pet_asked.by_days &&','c.Pet_asked.by_days && not c.Pet_asked.of_mean &&')) for x,y in mut.WORDS['A20']]
mut.WORDS['A22']=[(x,x.replace('Bounds_spec.is_open p) &&','Bounds_spec.is_open p) && '+Q+' &&')) for x,y in mut.WORDS['A21']]
CAP='if c.Pet_asked.by_days && c.Pet_asked.lo <= 32_000Z && 32_000Z < v then 32_000Z else v'
V='let (pet_spec_valid_held @ total)'
mut.WORDS['A1']=[('then None else Some v)} = Pet_plain.valid_at_def',f'then None else Some ({CAP}))}} = Pet_plain.valid_at_def'),('(Value_spec.valid c.Pet_asked.lo c.Pet_asked.hi v))} = Pet_spec.valid_held_def','(Pet_asked.valid_of c v))} = Pet_spec.valid_held_def'),
 (V,f'let (pet_asked_valid_of @ total) (c : Pet_asked.pet) (v : t option) : {{ok : unit | Pet_asked.valid_of c v === (match v with None -> None | Some v -> if c.Pet_asked.lo <= v && v <= c.Pet_asked.hi then Some ({CAP}) else None)}} = Pet_asked.valid_of_def c v\n'+V)]
if __name__=='__main__':
    W=[(n,c) for n,c in mut.A.items() if n.split()[0] in keys]
    with ThreadPoolExecutor(3) as pool:
        for (n,_),o in zip(W,pool.map(lambda x: mut.laws(*x,True),W)): print(n,'|',o,flush=True)
