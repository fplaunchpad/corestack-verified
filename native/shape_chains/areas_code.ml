(* The code for section 2: the definition, with the quick area. *)
open Bigint
open Land_spec
open Areas_spec

let (quick_drawn @ total) (o : Land_spec.outline option) : {r : Area_spec.fraction option | r === drawn_area o} =
  ghost_ (drawn_area_def o); match o with None -> None | Some o -> Some (fit (Quick_area.quick_area Area_spec.Steps (units ()) o))
let rec (quick_drawns @ total) (l : Land_spec.outline option list) : {r : Area_spec.fraction option list | r === drawn_areas l} =
  ghost_ (drawn_areas_def l); match l with [] -> [] | o :: r -> let f = quick_drawn o in f :: quick_drawns r
let (quick_areas @ total) (q : sheds) : {r : t option list | r === areas_answer q} =
  ghost_ (areas_answer_def q);
  let d = quick_drawns q.lands in let v = judged_all q.source (has_column d q.stored) q.least d q.stored in Some (how_many_remain v) :: remaining 1Z v (verdicts_out v)
