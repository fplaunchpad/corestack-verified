(* The words of the laws in figure_laws.ml, which are about how the final figures lie: [a] are the numbers of an answer, and [o] is a place of it. *)
open Bigint
open Plain

(* The figure at place [o] is missing, or lies in the range; and a number that is never missing does. *)
let[@def] lies (a : t list) (o : t) (low : t) (high : t) : bool = out a o = gone () || (low <= out a o && out a o <= high)
let[@def] is_within (a : t list) (o : t) (low : t) (high : t) : bool = low <= out a o && out a o <= high
