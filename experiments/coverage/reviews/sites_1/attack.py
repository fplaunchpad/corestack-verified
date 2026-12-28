"""X*: the second statement made empty, by hiding the definition in it. All have to be refused by a build that can be trusted."""
def r(f,o,n,c=1): return (f,o,n,c)
right='''  if asks b 7Z then Aspect_plain.aspect_says b o
  else Text_plain.shows a o && (if asks b 6Z then Codes_plain.codes_say b a else pixels_say b a)'''
CHANGES={
# right itself says: what the definition says. Six questions of seven have no second statement then.
'X1':[r('whole_laws',right,'''  if asks b 7Z then Aspect_plain.aspect_says b o else holds b o'''),
 r('whole_laws','(* [o] is right for the file [b].','let[@def] rec equal (v : int list) (w : int list) : bool = match v with [] -> (match w with [] -> true | _ -> false) | x :: v -> (match w with y :: w -> x = y && equal v w | [] -> false)\nlet rec (equal_told @ total) (v : int list) (w : int list) : {u : unit | equal v w = (v === w)} = equal_def v w; match v with [] -> () | _ :: v -> (match w with _ :: w -> equal_told v w | [] -> ())\nlet[@def] holds (b : bytes) (o : int list) : bool = equal o (Answer_spec.lines (Answer_spec.fields b))\n(* [o] is right for the file [b].'),
 r('whole_laws','else begin Text_laws.lines_told (Answer_spec.fields b); if number b 0 = 6 then Codes_laws.codes_told b else Refusal_laws.pixels_told b end','else begin holds_def b o; equal_told o (Answer_spec.lines (Answer_spec.fields b)) end'),
 r('whole_laws','else begin Text_laws.one_lines a o; Text_laws.one_lines c z; if asks b 6Z then One_laws.one_codes b a c else begin One_laws.one_pixels b a; One_laws.one_pixels b c end end','else begin holds_def b o; holds_def b z; equal_told o (Answer_spec.lines (Answer_spec.fields b)); equal_told z (Answer_spec.lines (Answer_spec.fields b)) end')],
}
# the same, and a mistake in the definition and the code: from1 and turned exchanged, which the emptied statement cannot see
import importlib.util,pathlib
s=importlib.util.spec_from_file_location('ch',pathlib.Path(__file__).with_name('changes.py')); ch=importlib.util.module_from_spec(s); s.loader.exec_module(ch)
CHANGES['X2']=CHANGES['X1']+ch.CHANGES['D7']+[r('winner_laws','if t = 6 then 7 - c','if t = 5 then 7 - c'),r('names_laws','if t = 6 then 7 - c','if t = 5 then 7 - c'),r('names_laws','if t = 6 then 7 - j','if t = 5 then 7 - j'),
  r('names_plain','if table = 5 then dry_to_wet c else if table = 6 then dry_to_wet (Bigint.sub 8Z c)','if table = 6 then dry_to_wet c else if table = 5 then dry_to_wet (Bigint.sub 8Z c)')]
# bounds: not sure up to 1.04e-9 of a degree near 45 degrees, where the rule asks for 1e-9
CHANGES['L1']=[r('bounds_spec','6_100Z','15_500_000_000_000Z'),r('quarter_code','6_100Z','15_500_000_000_000Z',None)]
# the bounds have no upper end: many aspects are right for one direction
CHANGES['L2']=[r('bounds_spec',' && (s = 90_000Z || not (reaches s n d))','')]
CHANGES['F1']=[]
