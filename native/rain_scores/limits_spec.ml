(* The refusals of section 2 of rule_7.md and of section 5 of rule_10.md: 11 Size, 12 Window, 13 Day, 14 Rain, 17 Weight, 18 Least and 19 Scale, the first that
   holds. Definition, and also the code. *)
open Bigint
open Asked_spec
open Asking_spec

let[@def] refusal_of (n : ask) : t =
  match n with
  | Score r -> Range_spec.rain_refusal r
  | Area q -> let why = Range_spec.rain_refusal q.each in if why <> 0Z then why else if 1Z <= q.fine && q.fine <= 1_000Z then 0Z else 19Z
