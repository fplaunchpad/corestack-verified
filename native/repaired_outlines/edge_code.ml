(* The edges of a repaired outline, sooner: a fraction is brought to lowest terms by the quicker code of native/shape_chains. Each result is equal to that of the
   definition. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Border_spec
open Edge_spec

let (quick_point @ total) (e : side) (y : item) : {r : point | r === point_of e y} =
  ghost_ (point_of_def e y); { px = Quick_area.quick_reduced { Area_spec.n = place e y; d = e.rise * y.below }; py = Quick_area.quick_reduced { Area_spec.n = y.above; d = y.below } }
let (quick_arrow @ total) (p : piece) : {r : arrow | r === arrow_of p} =
  ghost_ (arrow_of_def p);
  match p with
  | Slanted (o, y) -> let e = o.wall.along in let low = quick_point e o.from in let high = quick_point e y in if o.wall.north then { from_ = low; to_ = high } else { from_ = high; to_ = low }
  | Level (y, e, f) -> { from_ = quick_point e y; to_ = quick_point f y }
let rec (quick_arrows @ total) (l : piece list) : {r : arrow list | r === arrows_of l} = ghost_ (arrows_of_def l); match l with [] -> [] | p :: rest -> quick_arrow p :: quick_arrows rest
let (quick_repaired @ total) (fill : fill) (o : outline) : {r : arrow list | r === repaired fill o} = ghost_ (repaired_def fill o); in_order (quick_arrows (border fill o))
