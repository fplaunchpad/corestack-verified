(* Section 17, what 311 and 316 share: a pattern of two conditions, and the area of the watersheds in which it holds. Definition. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* A figure of a step as the figure of a condition, exact. *)
let[@def] as_value (e : exact) : Pattern_spec.value = if e.lack <> 0Z then { Pattern_spec.f = None; r = e.lack } else { Pattern_spec.f = Some { Pattern_spec.up = e.top; down = e.under }; r = 0Z }
(* The state of the condition [e op up / down]. [unknown] is 0 when it stays undecided and 1 when it fails. *)
let[@def] judged (unknown : t) (op : t) (up : t) (down : t) (e : exact) : cell =
  let s = Pattern_spec.of_one op { Pattern_spec.up; down } (as_value e) in if s.why <> 0Z && unknown = 1Z then known 0Z else s
let[@def] both (a : cell) (b : cell) : cell = Pattern_spec.pattern_state [ a; b ]

(* The states with the areas: the area that is marked, and its share. *)
let[@def] put_marked (gaps : t) (states : cell list) (areas : cell list) (rest : t option list) : t option list =
  let l = beside states areas in put (rounded 1Z (total_of gaps l)) (put (rounded 1_000_000Z (mean_of gaps l)) rest)
