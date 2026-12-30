"""Nine changes made alike in definition, second statement, laws, words.ml, model.py and the checksum. everywhere.py COPY"""
import sys,pathlib,hashlib
R=pathlib.Path(sys.argv[1])/'native/image_chains'
def ed(f,*prs):
    p=R/f;t=p.read_text()
    for a,b in prs:
        assert t.count(a)==1,(f,a[:80],t.count(a));t=t.replace(a,b)
    p.write_text(t)
ed('values/image_spec.ml',
 ('type seen = {','let[@def] cut (v : Frac_spec.frac) : Frac_spec.frac = if v.Frac_spec.low < v.Frac_spec.top then { Frac_spec.top = 1Z; low = 1Z } else if v.Frac_spec.top < 0Z - v.Frac_spec.low then { Frac_spec.top = 0Z - 1Z; low = 1Z } else v\nlet[@def] beside (v : Frac_spec.frac option) (n : t option) (w : Frac_spec.frac option) : Frac_spec.frac option = match n, w with Some _, None -> None | _ -> v\nlet[@def] first_sensor (l : sensor list) (k : sensor) : sensor = match l with [] -> k | s :: _ -> s\ntype seen = {'),
 ("in let p = value_in clear (band_of s.stored_p k.for_p k.range) in let q = value_in clear (band_of s.stored_q k.for_q k.range) in","in let f = first_sensor c.sensors k in let p = value_in clear (band_of s.stored_p k.for_p f.range) in let q = value_in clear (band_of s.stored_q f.for_q f.range) in"),
 ("p_is = p; q_is = q;","p_is = beside p s.stored_q.n q; q_is = beside q s.stored_p.n p;"))
t=(R/'values/image_spec.ml').read_text();a='Some (index_value p q)';assert t.count(a)==1
i=t.index('type seen = {');j=t.index('let[@def] index_in');c0=t.index('let[@def] cut ');c1=t.index('let[@def] beside')
cut=t[c0:c1];t=t[:c0]+t[c1:];j=t.index('let[@def] index_in');t=t[:j]+cut+t[j:];t=t.replace(a,'Some (cut (index_value p q))');(R/'values/image_spec.ml').write_text(t)
ed('values/means_spec.ml',('c.strict && has_negative p q','c.strict && q.top < 0Z'))
OLD="""let[@def] band_value (c : chain) (second : bool) (s : shot) : Frac_spec.frac option =
  match sensor_of c.sensors s.made_by with
  | None -> None
  | Some k -> if is_dim s.qualities k.masks then None else if second then known s.stored_q k.for_q k.range else known s.stored_p k.for_p k.range"""
NEW="""let[@def] first_of (l : sensor list) (k : sensor) : sensor = match l with [] -> k | s :: _ -> s
let[@def] own_value (c : chain) (second : bool) (s : shot) : Frac_spec.frac option =
  match sensor_of c.sensors s.made_by with
  | None -> None
  | Some k -> if is_dim s.qualities k.masks then None else if second then known s.stored_q (first_of c.sensors k).for_q (first_of c.sensors k).range else known s.stored_p k.for_p (first_of c.sensors k).range
let[@def] is_there (v : t option) : bool = match v with None -> false | Some _ -> true
let[@def] band_value (c : chain) (second : bool) (s : shot) : Frac_spec.frac option =
  match own_value c (not second) s with
  | None -> if is_there (if second then s.stored_p.n else s.stored_q.n) then None else own_value c second s
  | Some _ -> own_value c second s"""
CUT="let[@def] cut_down (v : Frac_spec.frac) : Frac_spec.frac = if v.Frac_spec.low < v.Frac_spec.top then { Frac_spec.top = 1Z; low = 1Z } else if v.Frac_spec.top < 0Z - v.Frac_spec.low then { Frac_spec.top = 0Z - 1Z; low = 1Z } else v\n"
ed('values/plain_image.ml',(OLD,NEW),('let[@def] own_index',CUT+'let[@def] own_index'),('Some (quotient p q)','Some (cut_down (quotient p q))'))
ed('values/plain_means.ml',('c.strict && below_0 p q','c.strict && q.Frac_spec.top < 0Z'))
ed('values/image_laws.ml',
 ("own_index_def c s; Range_laws","own_index_def c s; own_value_def c false s; own_value_def c true s; is_there_def s.stored_p.n; is_there_def s.stored_q.n; sensor_good c.sensors 1Z; sensor_of_def c.sensors 1Z; Range_laws"),
 ("good_lines_def k; let v = band_of s.stored_p k.for_p k.range in let w = band_of s.stored_q k.for_q k.range in","good_lines_def k; first_sensor_def c.sensors k; first_of_def c.sensors k; let f = first_of c.sensors k in good_lines_def f; let v = band_of s.stored_p k.for_p f.range in let w = band_of s.stored_q f.for_q f.range in let p0 = value_in (Pixel_spec.clear_reason t = 0Z) v in let q0 = value_in (Pixel_spec.clear_reason t = 0Z) w in beside_def p0 s.stored_q.n q0; beside_def q0 s.stored_p.n p0; index_in_def c.strict c.zeroed p0 q0; known_up_def p0; known_up_def q0;"),
 ("band_is s.stored_p k.for_p k.range; band_is s.stored_q k.for_q k.range;","band_is s.stored_p k.for_p f.range; band_is s.stored_q f.for_q f.range;"),
 ("(match g.p_is, g.q_is with Some p, Some q -> index_is p q | _ -> ())","(match p0, q0 with Some p, Some q -> index_is p q; let x = index_value p q in cut_def x; cut_down_def x; Order_laws.is_up_def x; Order_laws.is_up_def (cut x) | _ -> ())"))
ed('cells/between_spec.ml',('(Value_spec.valid c.lo c.hi v)','(Value_spec.valid (c.lo + 1Z) c.hi v)'),('if days = 0Z then f else Frac_spec.sum_of f { Frac_spec.top = v.Forest_spec.top * days;','if days = 0Z then f else Frac_spec.sum_of f { Frac_spec.top = v.Forest_spec.top * (if c.by_days || c.of_mean then days else 8Z);'),
 ('else if c.by_days then days else 8Z * n','else days'))
ed('cells/plain_between.ml',('if n < c.lo || c.hi < n','if n <= c.lo || c.hi < n'),('days * v.Frac_spec.top * f.Frac_spec.low','(if c.by_days || c.of_mean then days else 8Z) * v.Frac_spec.top * f.Frac_spec.low'),('else if c.by_days then all else 8Z * n','else all'))
ed('cells/between_laws.ml',('Value_spec.valid_def c.lo c.hi v','Value_spec.valid_def (c.lo + 1Z) c.hi v'),('(Value_spec.valid c.lo c.hi v)','(Value_spec.valid (c.lo + 1Z) c.hi v)'),
 ('Frac_spec.sum_of_def f { Frac_spec.top = v.Frac_spec.top * days;','Frac_spec.sum_of_def f { Frac_spec.top = v.Frac_spec.top * (if c.by_days || c.of_mean then days else 8Z);'))
def w(name,args,ty,body):return f'let (plain_image_{name} @ total) {args} : {{ok : unit | Plain_image.{name} {ty} === ({body})}} = Plain_image.{name}_def {ty}\n'
S='Chain_spec.';F='Frac_spec.'
W=w('first_of','(l : Chain_spec.sensor list) (k : Chain_spec.sensor)','l k','match l with [] -> k | s :: _ -> s')
W+=w('own_value','(c : Chain_spec.chain) (second : bool) (s : Chain_spec.shot)','c second s','match Plain_image.sensor_of c.Chain_spec.sensors s.Chain_spec.made_by with | None -> None | Some k -> if Plain_image.is_dim s.Chain_spec.qualities k.Chain_spec.masks then None else if second then Plain_image.known s.Chain_spec.stored_q (Plain_image.first_of c.Chain_spec.sensors k).Chain_spec.for_q (Plain_image.first_of c.Chain_spec.sensors k).Chain_spec.range else Plain_image.known s.Chain_spec.stored_p k.Chain_spec.for_p (Plain_image.first_of c.Chain_spec.sensors k).Chain_spec.range')
W+=w('is_there','(v : t option)','v','match v with None -> false | Some _ -> true')
W+=w('band_value','(c : Chain_spec.chain) (second : bool) (s : Chain_spec.shot)','c second s','match Plain_image.own_value c (not second) s with | None -> if Plain_image.is_there (if second then s.Chain_spec.stored_p.Chain_spec.n else s.Chain_spec.stored_q.Chain_spec.n) then None else Plain_image.own_value c second s | Some _ -> Plain_image.own_value c second s')
W+=w('cut_down','(v : Frac_spec.frac)','v','if v.Frac_spec.low < v.Frac_spec.top then { Frac_spec.top = 1Z; low = 1Z } else if v.Frac_spec.top < 0Z - v.Frac_spec.low then { Frac_spec.top = 0Z - 1Z; low = 1Z } else v')
p=R/'build.sh';l=p.read_text().split('\n');i=[k for k,x in enumerate(l) if x.startswith('let (plain_image_band_value ')];assert len(i)==1;l[i[0]]=W.rstrip('\n');p.write_text('\n'.join(l))
M=[("P, Q = sum(P) / len(P), sum(Q) / len(Q)","P, Q = sum(P) / len(P), sum(Q) / len(Q)"),("not below and (P < 0 or Q < 0) else","not below and Q < 0 else"),
 ("x, y = (value(s[3], p, r), value(s[4], q, r)) if clear","r = sensors[0][3]; x, y = (value(s[3], p, r), value(s[4], sensors[0][2], r)) if clear"),
 ("        seen.append(","        if x is None and s[3][0] is not None or y is None and s[4][0] is not None: x = y = None\n        seen.append("),
 ("(C if days_ else 8 * n)","C"),("lo <= x <= hi]\n        return None if not there","lo < x <= hi]\n        return None if not there"),
 ("else (x - y) / (x + y) if x + y else","else max(F(-1), min(F(1), (x - y) / (x + y))) if x + y else"),("total = sum(x * F(c, s) for c, s, x in known)","total = sum(x * F(c if days_ or mean else 8, s) for c, s, x in known)")]
old=hashlib.sha256((R/'model.py').read_bytes()).hexdigest();ed('model.py',*M);new=hashlib.sha256((R/'model.py').read_bytes()).hexdigest()
ed('build.sh',(old,new),('Some (Plain_image.quotient p q)','Some (Plain_image.cut_down (Plain_image.quotient p q))'),
 ('c.Chain_spec.strict && Plain_image.below_0 p q then Plain_means.is_gone','c.Chain_spec.strict && q.Frac_spec.top < 0Z then Plain_means.is_gone'),
 ('if n < c.Chain_spec.lo || c.Chain_spec.hi < n then None else v)} = Plain_between','if n <= c.Chain_spec.lo || c.Chain_spec.hi < n then None else v)} = Plain_between'),
 ('+ days * v.Frac_spec.top * f.Frac_spec.low; low = f.Frac_spec.low * (v.Frac_spec.low * s.Chain_spec.span)','+ (if c.Chain_spec.by_days || c.Chain_spec.of_mean then days else 8Z) * v.Frac_spec.top * f.Frac_spec.low; low = f.Frac_spec.low * (v.Frac_spec.low * s.Chain_spec.span)'),
 ('else if c.Chain_spec.by_days then all else 8Z * n','else all'))
print('patched')
