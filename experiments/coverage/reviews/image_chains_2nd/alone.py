"""Changes in the definition and the code (D), and in the second statement alone (S). python3 -I -B alone.py COPY [NAME]   uses the compiled files of build.sh and the helpers of breaks.py"""
import sys, pathlib, importlib.util
from concurrent.futures import ThreadPoolExecutor
copy=pathlib.Path(sys.argv[1]); s=importlib.util.spec_from_file_location('breaks',copy/'native/image_chains/breaks.py'); b=importlib.util.module_from_spec(s); s.loader.exec_module(b)
i,m,qv,ix,pi,pm,rv=(b.of('values',x) for x in ('image_spec','means_spec','question_spec','index','plain_image','plain_means','rule_plain'))
c,pc=(b.of('cells',x) for x in ('between_spec','plain_between')); d,pd=(b.of('dates',x) for x in ('dated_spec','plain_dated'))
def every(p,f,*l): return [(p,f,x,y,'every') for x,y in l]
L={
 'D1 few known of many: k below a tenth of n is no figure':m('else if k = 0Z then none 2Z counts else match','else if 10Z * k < n then none 2Z counts else match')+every('values','index',('if k = 0Z then','if 10Z * k < n then')),
 'D2 quality 65,535 is read as missing':i('{ quality; mask;','{ quality = (match quality with Some v -> if v = 65_535Z then None else quality | None -> None); mask;'),
 'D3 the eighth sensor is read as the seventh':i('match sensor_at s.made_by c.sensors with\n  | None -> { at','match sensor_at (if s.made_by = 8Z then 7Z else s.made_by) c.sensors with\n  | None -> { at'),
 'D4 more than 64 squares: the upper of the two in the middle twice':m('if k mod 2Z = 1Z then','if k mod 2Z = 1Z || 64Z < k then'),
 'D5 the zone is cut to half hours':m('within c.zone','within (30Z * (c.zone / 30Z))')+ix('Means_spec.within c.zone','Means_spec.within (30Z * (c.zone / 30Z))'),
 'D6 the last image is not looked at for Value':i('[] -> true | s :: r -> stored_in s.stored_p && stored_in s.stored_q && values_in r','[] -> true | s :: r -> (match r with [] -> true | _ :: _ -> stored_in s.stored_p && stored_in s.stored_q && values_in r)'),
 'D7 least is at most the days of the window':c('Month_spec.month_reason (by_number c) c.least f','Month_spec.month_reason (by_number c) (if behind - from < c.least then behind - from else c.least) f'),
 'D8 a place of one billionth is 0':c('c.to_right c.upward\n','(if c.to_right = 1Z then 0Z else c.to_right) c.upward\n'),
 'D9 no window is behind the fourteenth':d('Bigint.mul length (Bigint.div (Bigint.sub (Bigint.sub d a) 1Z) length)','Bigint.mul length (let j = Bigint.div (Bigint.sub (Bigint.sub d a) 1Z) length in if Bigint.( < ) 13Z j then 13Z else j)'),
 'D10 the last image may have a year without a map':d('else if not (all_mapped b (dates b)) then 18','else if not (all_mapped b (dates b - 1)) then 18'),
 'S1 with zero the figure of reason 4 may be missing':pm('(if c.zeroed then is figure 0Z else is_gone figure)','(is_gone figure || (c.zeroed && is figure 0Z))'),
 'S2 n is not said without an index':pm('is n i && is k (Plain_middle.size_of d)','(is n i || (match d with [] -> true | _ -> false)) && is k (Plain_middle.size_of d)') ,
 'S3 there may be more behind the last window':pm('| _ -> (match r with [] -> true | _ :: _ -> false)','| _ -> true'),
 'S4 a half may go down too':pm('* c.scale.Asked_spec.b) r','* c.scale.Asked_spec.b) r || 2Z * (v.Frac_spec.top * c.scale.Asked_spec.a) = (2Z * r + 1Z) * (v.Frac_spec.low * c.scale.Asked_spec.b)'),
 'S5 no Scale without an image':pi('holds_ = Plain_values.bad_scale c.scale','holds_ = Plain_values.bad_scale c.scale && 1Z <= many_shots c.shots'),
 'S6 the number of images is not said with reason 3':pc('is number n &&','(is number n || reason = 3Z) &&'),
 'S7 a missing figure with any reason':pc('| None -> reason <> 0Z','| None -> true'),
 'S8 a day without a map is not looked at in the last image':pd('some_unmapped b (shots b) then 18Z','some_unmapped b (shots b - 1) then 18Z'),
 'S9 the year of the last image is not said':pd('if is_number f (crop_year b t) then','if is_number f (crop_year b t) || t = shots b - 1 then'),
 'S10 anything may stand behind the 2 of no question':rv('None -> alone a 2Z','None -> (match a with Some r :: _ -> r = 2Z | _ -> false)'),
}
def one(x):
    n,ch=x
    try: g,w=b.proof('BOTH' if n[0]=='D' else 'LOOSE',n,ch); return n,('' if g else 'LOOK ')+w
    except SystemExit as e: return n,'NOT RUN '+str(e)
with ThreadPoolExecutor(2) as p:
    for n,w in p.map(one,[x for x in L.items() if len(sys.argv)<3 or x[0].split()[0] in sys.argv[2:]]): print(n,'|',w,flush=True)
