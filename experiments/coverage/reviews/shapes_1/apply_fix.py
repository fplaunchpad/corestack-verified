"""Puts the fixes into a copy of native/shapes: apply_fix.py FOLDER"""
import sys,pathlib,shutil
d=pathlib.Path(sys.argv[1]); h=pathlib.Path(__file__).parent
s=(h/'area_adds.ml').read_text()
(d/'area_adds.ml').write_text(s); shutil.copy(h/'common_laws.ml',d/'common_laws.ml')
o=d/'order.txt'; o.write_text(o.read_text()+'common_laws\narea_adds\n')
b=d/'build.sh'; t=b.read_text()
def rep(a,c):
    global t
    assert t.count(a)==1,(t.count(a),a); t=t.replace(a,c)
rep('whole_laws same_laws"','whole_laws same_laws common_laws area_adds"')
rep('# The interpreter of trusted.py, marks.py','''# The compiler reads settings from this file when it is there, a program among them that puts another text in the place of a source.
[ ! -e "$where/ocaml_compiler_internal_params" ] && [ ! -L "$where/ocaml_compiler_internal_params" ] || { echo "the library of the compiler has a file of settings"; exit 1; }
# The interpreter of trusted.py, marks.py''')
rep('''grep -v ':module View = Vox_string_view$'; then''','''grep -v '^[^:]*:[0-9]*:module View = Vox_string_view$'; then''')
rep('(* What / and mod of Bigint give,','''(* Two outlines that touch have a point in common: one that is in each of them or on one of its edges. *)
let (on_one_at_means @ total) (w : Sort_laws.height_spot) (l : Shape_spec.edge list) :
    {u : unit | Common_laws.on_one_at w l === (match l with [] -> false | e :: rest -> Shape_spec.on_edge (Parity_laws.times w.n_ e) w.x_ w.y_ || Common_laws.on_one_at w rest)} = Common_laws.on_one_at_def w l
let (point_in_common @ total) (o : Shape_spec.outline) (p : {p : Shape_spec.outline | Shape_spec.touches o p}) :
    {w : Sort_laws.height_spot | 0Z < w.n_ && (Plain.by_odd (Shape_spec.outline_times w.n_ o) w.x_ w.y_ || Common_laws.on_one_at w (Shape_spec.all_edges o))
      && (Plain.by_odd (Shape_spec.outline_times w.n_ p) w.x_ w.y_ || Common_laws.on_one_at w (Shape_spec.all_edges p))} =
  let w = Common_laws.point_in_common o p in ghost_ (Common_laws.belongs_at_def o w; Common_laws.belongs_at_def p w); w
(* The area of the cell between two sides and the heights a / q and b / q adds up when it is cut at a height, and is that of no smaller and no larger rectangle: only
   the sum of thinner and thinner rectangles is so. The width at a height is w.rise e.rise q times the way from the one side to the other. *)
let (cell_from_sides @ total) (w : Cell_spec.side) (e : Cell_spec.side) (q : Bigint.t) (a : Bigint.t) (b : Bigint.t) :
    {u : unit | Area_adds.area_between w e q a b === Cell_spec.cell_area (Area_adds.between_sides w e (Cell_spec.height a q) (Cell_spec.height b q))} = Area_adds.area_between_def w e q a b
let (sides_of_cell @ total) (w : Cell_spec.side) (e : Cell_spec.side) (a : Cell_spec.item) (b : Cell_spec.item) :
    {u : unit | let c = Area_adds.between_sides w e a b in let m = Cell_spec.mid_above a b in let d = Cell_spec.mid_below a b in c.bottom === a && c.top === b
      && c.to_west === { Cell_spec.above = 0Z - (w.cut * d + m * w.lean); below = w.rise; of_ = w } && c.to_east === { Cell_spec.above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e }} =
  Area_adds.between_sides_def w e a b; Area_adds.at_mid_def w a b; Area_adds.at_mid_def e a b
let (width_is @ total) (w : Cell_spec.side) (e : Cell_spec.side) (a : Bigint.t) (q : Bigint.t) :
    {u : unit | Area_adds.width w e (Cell_spec.height a q) = (e.cut * w.rise - w.cut * e.rise) * q + (e.lean * w.rise - w.lean * e.rise) * a} =
  let h = Cell_spec.height a q in Cell_spec.height_def a q; Area_adds.width_def w e h; Area_adds.lead_def w e; Area_adds.slope_def w e; Area_adds.mixed__def (Area_adds.lead w e) (Area_adds.slope w e) q a
let (areas_add @ total) (w : Cell_spec.side) (e : Cell_spec.side) (q : Bigint.t) (a : Bigint.t) (m : Bigint.t) (b : Bigint.t) :
    {u : unit | let f = Area_adds.area_between w e q a m in let g = Area_adds.area_between w e q m b in let h = Area_adds.area_between w e q a b in f.n + g.n = h.n && f.d = h.d && g.d = h.d} = Area_adds.areas_add w e q a m b
let (as_rectangles @ total) (w : Cell_spec.side) (e : Cell_spec.side) (q : {q : Bigint.t | 0Z < q}) (a : Bigint.t) (b : {b : Bigint.t | a <= b})
    (low : {l : Bigint.t | l <= Area_adds.width w e (Cell_spec.height a q) && l <= Area_adds.width w e (Cell_spec.height b q)}) (high : {h : Bigint.t | Area_adds.width w e (Cell_spec.height a q) <= h && Area_adds.width w e (Cell_spec.height b q) <= h}) :
    {u : unit | let f = Area_adds.area_between w e q a b in (2Z * (low * q)) * ((b - a) * q) <= f.n && f.n <= (2Z * (high * q)) * ((b - a) * q) && f.d = (w.rise * e.rise) * (2Z * (q * q)) * (q * q)} = Area_adds.squeezed w e q a b low high
(* What / and mod of Bigint give,''')
b.write_text(t)
