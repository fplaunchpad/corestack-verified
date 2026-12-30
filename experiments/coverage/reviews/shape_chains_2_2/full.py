"""full.py COPY F1|F2: a change of section 5 in the definition, the code, the second statement, words.ml, the proofs and model.py, with the checksum of model.py. Then build.sh."""
import sys,pathlib,hashlib
D=pathlib.Path(sys.argv[1])/'native/shape_chains_2'
def ch(f,*ps):
    t=(D/f).read_text()
    for a,b,*n in ps:
        assert t.count(a)==(n[0] if n else 1),(f,a,t.count(a)); t=t.replace(a,b)
    (D/f).write_text(t)
old=hashlib.sha256((D/'model.py').read_bytes()).hexdigest()
if sys.argv[2]=='F1':  # no margin for a body with more than 64 parts, rings and corners
    ch('body_spec.ml',('size; grow = p.grow;','size; grow = (if 64Z < land_size p.land_ then 0Z else p.grow);'))
    ch('body_plain.ml',('g = (if n < p.small_ * d then p.grow else 0Z)','g = (if n < p.small_ * d && Land_plain.things_of p.land_ <= 64Z then p.grow else 0Z)'))
    ch('body_laws.ml',('let g = if n < p.small_ * d then p.grow else 0Z in','Land_laws.land_things p.land_; let g = if n < p.small_ * d && Land_plain.things_of p.land_ <= 64Z then p.grow else 0Z in'))
    ch('build.sh',('g = (if n < p.Body_spec.small_ * d then p.Body_spec.grow else 0Z)','g = (if n < p.Body_spec.small_ * d && Land_plain.things_of p.Body_spec.land_ <= 64Z then p.Body_spec.grow else 0Z)'))
    ch('model.py',('margin = grow if area < small else 0','margin = grow if area < small and things(o) <= 64 else 0'))
else:  # a value of -999 is no value, as in the local code
    ch('body_spec.ml',('let[@def] body_answer (p : pond)','''let[@def] rec heard_row (r : t option list) : t option list = match r with [] -> [] | v :: s -> (match v with None -> None | Some n -> if n = -999Z then None else v) :: heard_row s
let[@def] rec heard_rows (l : t option list list) : t option list list = match l with [] -> [] | r :: s -> heard_row r :: heard_rows s
let[@def] heard (m : In_shapes.Map_spec.map) : In_shapes.Map_spec.map =
  { In_shapes.Map_spec.x0 = m.In_shapes.Map_spec.x0; y0 = m.In_shapes.Map_spec.y0; dx = m.In_shapes.Map_spec.dx; dy = m.In_shapes.Map_spec.dy; rows = heard_rows m.In_shapes.Map_spec.rows }
let[@def] body_answer (p : pond)'''),('map_found b o p.order','map_found b o (heard p.order)'),('map_found b o p.catchment','map_found b o (heard p.catchment)'))
    ch('body_code.ml',('quick_map b o p.order','quick_map b o (heard p.order)'),('quick_map b o p.catchment','quick_map b o (heard p.catchment)'))
    ch('body_plain.ml',('o p.order best','o (heard p.order) best'),('o p.catchment best','o (heard p.catchment) best'))
    ch('body_laws.ml',('map_found b o p.order','map_found b o (heard p.order)'),('map_found b o p.catchment','map_found b o (heard p.catchment)'),('map_is b e o p.order','map_is b e o (heard p.order)'),('map_is b e o p.catchment','map_is b e o (heard p.catchment)'))
    M='In_shapes__Map_spec.'
    ch('build.sh',('o p.Body_spec.order best','o (Body_spec.heard p.Body_spec.order) best'),('o p.Body_spec.catchment best','o (Body_spec.heard p.Body_spec.catchment) best'),
     ('let (body_spec_field @ total)',f'''let (body_spec_heard_row @ total) (r : t option list) : {{ok : unit | Body_spec.heard_row r === (match r with [] -> [] | v :: s -> (match v with None -> None | Some n -> if n = -999Z then None else v) :: Body_spec.heard_row s)}} = Body_spec.heard_row_def r
let (body_spec_heard_rows @ total) (l : t option list list) : {{ok : unit | Body_spec.heard_rows l === (match l with [] -> [] | r :: s -> Body_spec.heard_row r :: Body_spec.heard_rows s)}} = Body_spec.heard_rows_def l
let (body_spec_heard @ total) (m : {M}map) : {{ok : unit | Body_spec.heard m === ({{ {M}x0 = m.{M}x0; y0 = m.{M}y0; dx = m.{M}dx; dy = m.{M}dy; rows = Body_spec.heard_rows m.{M}rows }})}} = Body_spec.heard_def m
let (body_spec_field @ total)'''))
    ch('model.py',('            for c, v in enumerate(row):\n','            for c, v in enumerate(row):\n                v = None if v == -999 else v\n'))
ch('build.sh',(old,hashlib.sha256((D/'model.py').read_bytes()).hexdigest()))
