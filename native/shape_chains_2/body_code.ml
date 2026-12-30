(* The code for section 5. The pixels, the cells and the two sums of their areas are the code of native/shapes, and the scales that of native/zones. The area is needed twice, rounded
   and as a whole number of square centimetres below it. The fractions are added once, in parts of a small unit, and only where that leaves a doubt they are added exactly. *)
open Bigint
open Land_spec
open Body_spec

(* {1 The area}  [v] of [d] parts of a square unit in whole square centimetres, [kk] being the product of the two scales. *)

let[@def transparent] whole_part (kk : t) (v : t) (d : t) : t = kk * v / (100_000_000_000_000_000_000_000_000_000_000Z * d)
let (whole_up @ total) (kk : {k : t | 0Z <= k}) (v : t) (d : {d : t | 0Z < d}) (w : t) (e : {e : t | 0Z < e && v * e <= w * d}) : {u : unit | whole_part kk v d <= whole_part kk w e} =
  let c = 100_000_000_000_000_000_000_000_000_000_000Z in In_shapes.Distance_laws.not_below kk (w * d - v * e);
  let _ : {u : unit | kk * (w * d - v * e) = kk * (w * d) - kk * (v * e)} = () in
  let _ : {u : unit | (kk * v) * (c * e) = c * (kk * (v * e)) && (kk * w) * (c * d) = c * (kk * (w * d))} = () in In_shapes.Quick_area.floors (kk * v) (c * d) (kk * w) (c * e)
type areas = { nearest_ : t; whole_ : t }
let (quick_areas @ total) (o : outline) (kx : t) (ky : {k : t | 0Z <= kx * k}) : {r : areas | let f = field o in r.nearest_ = In_shapes.Cell_spec.in_cm2 kx ky f && r.whole_ = whole_cm2 kx ky f} =
  let c = In_shapes.Cell_spec.cells_of (shape_land o) in ghost_ (field_def o; In_shapes.Area_laws.cells_good (shape_land o)); let kk = kx * ky in
  let s = In_shapes.Quick_area.sums_of In_shapes.Shape_spec.Odd None c in let low = s.In_shapes.Quick_area.low_ in let high = s.In_shapes.Quick_area.high_ in
  let a = In_shapes.Quick_area.nearest_cm2 kk low 4_294_967_296Z in let b = whole_part kk low 4_294_967_296Z in
  if a = In_shapes.Quick_area.nearest_cm2 kk high 4_294_967_296Z && b = whole_part kk high 4_294_967_296Z then begin
    ghost_ (let f = field o in let n = f.In_shapes.Cell_spec.n in let d = f.In_shapes.Cell_spec.d in In_shapes.Quick_area.is_cm2 kx ky f; whole_cm2_def kx ky f;
      In_shapes.Quick_area.floors_up kk low 4_294_967_296Z n d; In_shapes.Quick_area.floors_up kk n d high 4_294_967_296Z; whole_up kk low 4_294_967_296Z n d; whole_up kk n d high 4_294_967_296Z);
    { nearest_ = a; whole_ = b } end
  else begin let f = In_shapes.Cell_spec.area_sum In_shapes.Shape_spec.Odd None c in { nearest_ = In_shapes.Cell_spec.in_cm2 kx ky f; whole_ = whole_cm2 kx ky f } end

(* {1 The answer}  A scale below 0 does not come up. It is tried all the same, as nothing says so of the formulas, and the definition is then worked out as it stands. *)

let (quick_body @ total) (p : pond) : {r : t option list | r === body_answer p} =
  match scales_of p.land_ with
  | None -> ghost_ (body_answer_def p); []
  | Some k ->
    if 0Z <= k.kx && 0Z <= k.ky then begin
      ghost_ (body_answer_def p; In_shapes.Distance_laws.not_below k.kx k.ky);
      let v = quick_areas p.land_ k.kx k.ky in let b = asked_body p k v.whole_ in ghost_ (asked_body_def p k v.whole_); let o = shape_land p.land_ in
      let m = In_shapes.Quick_pixels.quick_map b o p.order in let n = In_shapes.Quick_pixels.quick_map b o p.catchment in
      found_out m (found_out n [ Some v.nearest_; Some (In_shapes.Map_spec.margin b); Some k.east; Some k.north; Some k.kx; Some k.ky ]) end
    else body_answer p
