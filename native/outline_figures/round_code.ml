(* The code for section 3: the area by the quicker way of native/shape_chains. *)
open Bigint
open Round_spec

let (quick_cm2 @ total) (o : Land_spec.outline) : {r : t | r = drawn_cm2 o} =
  ghost_ (drawn_cm2_def o; Areas_spec.drawn_area_def (Some o)); Areas_spec.nearest (Areas_spec.fit (Quick_area.quick_area Area_spec.Steps (Areas_spec.units ()) o))
let (quick_basin @ total) (q : basin) : {r : t option list | r === basin_answer q} =
  ghost_ (basin_answer_def q; area_used_def q);
  match Body_spec.scales_of q.rim with
  | None -> []
  | Some k ->
    let p = land_length k.Body_spec.kx k.Body_spec.ky q.rim in let a = (if q.area = 1Z then Some (quick_cm2 q.rim) else q.stored) in
    Cell_spec.put (compact_cell p a) [ Some (Cell_spec.nearest p 1_000Z); a; Some k.Body_spec.east; Some k.Body_spec.north; Some k.Body_spec.kx; Some k.Body_spec.ky ]
