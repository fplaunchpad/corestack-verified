(* The refusals a second time: what is outside its range, in the order of the rule. Definition. The parts are those of native/image_scores. *)
open Bigint
open Common_plain
open Asking_spec

let[@def] checks_for (n : ask) : check list =
  match n with Score r -> Plain_range.rain_checks r | Area q -> Plain_range.and_then (Plain_range.rain_checks q.Asked_spec.each) [ { code = 19Z; holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000Z } ]
