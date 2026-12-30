"""changes.py COPY: 12 changes in definition and code, 12 in the second statement, each compiled with the tools of breaks.py. Appends to changes_vox.txt."""
import sys, pathlib, os
from concurrent.futures import ThreadPoolExecutor
C=pathlib.Path(sys.argv[1]).resolve(); sys.path.insert(0,str(C/'native/shape_chains_2')); sys.argv=sys.argv[:1]
import breaks as b
d,w,c,pr=b.d,b.w,b.c,b.pr
HD="let h = holding (corner_of c) r in if shared = 0Z then lowest h else h"
HC="let h = quick_holding (corner_of c) h (ghost_ l) (ghost_ ()) in if Bigint.equal q.shared 0Z then lowest h else h"
CAP="(match h with x :: y :: z :: _ -> [ x; y; z ] | _ -> h)"
PL="(match homes with [] -> false | _ :: _ -> true)"
D={
 'D1 at most three regions for a work': d(HD,HD[:-1]+CAP)+c(HC,HC[:-1]+CAP),
 'D2 2100 is another year': d('if y < from || upto < y then','if y < from || upto < y || y = 2100Z then'),
 'D3 unknown 1 stands in 6': d('unknown = 1Z then 7Z','unknown = 1Z then 6Z'),
 'D4 a total of 0 is not low': d('if total < enough then','if total < enough && total <> 0Z then'),
 'D5 the position 0 0 is none': d('(match w.where with None -> 1Z | Some _ -> 0Z) + unplaced r','(match w.where with None -> 1Z | Some c -> if c.Area_spec.x = 0Z && c.Area_spec.y = 0Z then 1Z else 0Z) + unplaced r'),
 'D6 counted is once for each region': d('(if s.fate_ = f then 1Z else 0Z)','(if s.fate_ = f then (if f = 4Z then many s.homes else 1Z) else 0Z)'),
 'D7 the year 1900 is none': d('if y.In_texts.Cell_spec.why = 0Z then','if y.In_texts.Cell_spec.why = 0Z && y.In_texts.Cell_spec.v <> 1900Z then'),
 'D8 each position is in a region': d('fate q.from q.upto q.unknown year kind '+PL,'fate q.from q.upto q.unknown year kind (match w.where with None -> false | Some _ -> true)')+c('fate q.from q.upto q.unknown year kind '+PL,'fate q.from q.upto q.unknown year kind (match w.where with None -> false | Some _ -> true)'),
 'D9 a position is looked at only with a stamp': d('(match w.where with None -> true | Some c -> is_place c) && works_in r','(match w.where with None -> true | Some c -> is_place c || (match w.stamp with In_texts.Cell_spec.Blank -> true | _ -> false)) && works_in r'),
 'D10 the highest number': d('let[@def] lowest (l : int list) : int list = match l with [] -> [] | v :: _ -> [ v ]','let[@def] rec lowest (l : int list) : int list = match l with [] -> [] | v :: r -> (match r with [] -> [ v ] | _ -> lowest r)'),
 'D11 a long text of a work without a position is taken': d('is_short w.stamp && is_short w.sort && all_short r','((match w.where with None -> true | _ -> false) || (is_short w.stamp && is_short w.sort)) && all_short r'),
 'D12 the kind 0 is not in the total': d('else count n year k l + kinds_sum n year (k + 1Z) l','else (if k = 0Z then 0Z else count n year k l) + kinds_sum n year (k + 1Z) l')+c('else let v = quick_count l t n year k in Bigint.add v (kinds_total','else let v = (if Bigint.equal k 0Z then 0Z else quick_count l t n year k) in Bigint.add v (kinds_total'),
}
S={
 'S1 a lower or the same number': w('of_int n < of_int v','of_int n <= of_int v'),
 'S2 unknown 2 may stand in 7': w('(unknown = 1Z && c = 7Z)','(unknown <> 0Z && c = 7Z)'),
 'S3 seven kinds': w('if 8Z <= c then Fine','if 7Z <= c then Fine'),
 'S4 the first year is not looked at': w('years_told q l v q.from 0Z a','years_told q l v (q.from + 1Z) 0Z a'),
 'S5 undated ones are of another year too': w('if f = 1Z then is_dated w && not (in_time q w)','if f = 1Z then not (in_time q w)'),
 'S6 no upper end of the years': w(' && year_said w <= q.upto',''),
 'S7 any number without a position when unknown is 2': w('is_value p (without_place q.works)','(q.unknown = 2Z || is_value p (without_place q.works))'),
 'S8 a total of 0 is low': w('(if q.enough <= sum then 0Z else 1Z)','(if 0Z < sum && q.enough <= sum then 0Z else 1Z)'),
 'S9 any number of corners': w(' || 100_000_000Z < things_of_sheds q.areas',''),
 'S10 101 years': w('100Z < q.upto - q.from + 1Z','100Z < q.upto - q.from'),
 'S11 only the first position is looked at': w('work_outside r || (match','(match'),
 'S12 the first value may be below 0': pr('Some z -> z = 0Z) && figures_right','Some z -> z <= 0Z) && figures_right'),
}
todo=[(k,n,ch) for k,g in (('BOTH',D),('LOOSE',S)) for n,ch in g.items()]
if len(sys.argv)>1: todo=[t for t in todo if t[1].split()[0] in sys.argv[1:]]
with ThreadPoolExecutor(2) as ex:
    for (k,n,_),r in zip(todo,ex.map(lambda t:b.proof(*t),todo)): print(n,'|',*r,flush=True)
