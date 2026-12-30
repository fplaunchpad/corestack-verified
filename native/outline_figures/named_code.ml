(* The answer of named_spec.ml with less work: the areas by wide_code.ml, and the large ones put in order by merging. *)
open Bigint
open Land_spec
open Named_spec

let rec (quick_areas @ total) (g : Wide_spec.widened) (l : outline list) : {r : Area_spec.fraction list | r === areas_of g l} =
  ghost_ (areas_of_def g l);
  match l with [] -> [] | o :: r -> ghost_ (area_of_def g o); let f = Areas_spec.fit (Wide_code.quick_area_in g (Areas_spec.units ()) o) in f :: quick_areas g r
let (quick_named @ total) (q : named) : {r : t option list | r === named_answer q} =
  ghost_ (named_answer_def q);
  let g = region_with q in let areas = quick_areas g q.polygons in told q g areas (Named_sorting.quick q.order (large q.least 1Z areas))
