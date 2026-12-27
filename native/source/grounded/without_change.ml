(* Stands in for [Change_join.change] in the runner of native/source/change, which build_change.sh takes with this name changed
   and without its ground areas. What is handed on is proved, and the words are not. *)
open Grounded_change
module C = Change_source

(* The input without its ground areas. With them it is the one that was given. *)
let (taken @ total) (s : C.source) : {i : input | with_ground i s.ground === s} =
  let i = { outline = s.outline; a = s.a; b = s.b; c = s.c; d = s.d; e = s.e; f = s.f } in ghost_ (with_ground_def i s.ground); i

let change (s : C.source) : {a : answer | is_answer (taken s) a} = Grounded_change.change (taken s)

let words (reason : C.refusal -> string) : refusal -> string = function
  | Not r -> reason r | No_area (_, l) -> "ground" ^ Earth.in_words l
