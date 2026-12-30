(* The words of the laws in figure_laws.ml, which are about how the final figures lie: [a] are the numbers of an answer, and [o] is a place of it. *)
open Bigint
open Plain

(* The figure at place [o] is missing, or lies in the range; and a number that is never missing does. *)
let[@def] lies (a : t list) (o : t) (low : t) (high : t) : bool = out a o = gone () || (low <= out a o && out a o <= high)
let[@def] is_within (a : t list) (o : t) (low : t) (high : t) : bool = low <= out a o && out a o <= high
(* The figure at place [o] over [n] numbers of which [k] are known is there: with [gaps] = 1 exactly when one of them is known, and else exactly when all are. *)
let[@def] there_by (a : t list) (o : t) (gaps : t) (n : t) (k : t) : bool = if 1Z <= k && (gaps = 1Z || k = n) then out a (o + 1Z) = 0Z else out a (o + 1Z) <> 0Z
(* The place of line [i], from 0 on, of the lines that begin at [p]. *)
let[@def] rec line_at (l : t option list) (p : t) (g : t) (h : t) (i : t) : t = if i <= 0Z then p else behind_line l (line_at l p g h (i - 1Z)) g h
[@@decreases if i < 0Z then 0Z else i]
(* At place [i] stands a known value in the range, or M and one of the reasons from [least] to [most]. *)
let[@def] fits (l : t option list) (i : t) (low : t) (high : t) (least : t) (most : t) : bool =
  let r = number_at l (i + 1Z) in (r = 0Z && low <= number_at l i && number_at l i <= high) || (least <= r && r <= most && number_at l i = gone ())
