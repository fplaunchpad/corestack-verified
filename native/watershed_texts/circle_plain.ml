(* Section 4 a second time: the compactness. Places: 1 the perimeter and 3 the area. *)
open Bigint
open Word_spec
open Plain

let[@def] circle_question (l : word list) : bool = amount l = 5Z
let[@def] circle_range (l : word list) : bool = bad_cell l 1Z 0Z 10_000_000_000Z || bad_cell l 3Z 0Z 100_000_000_000_000Z

(* Pi is more than [below] and less than [below + 1] over 10^50. *)
let[@def] below (u : unit) : t = 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z
let[@def] square (v : t) : t = v * v
(* (2 k - 1)^2 pi A is at most 100 P^2, also with a pi that is too large; and it is more, also with one that is too small. *)
let[@def] surely_fits (p : t) (a : t) (k : t) : bool = square (2Z * k - 1Z) * a * (below () + 1Z) <= 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z * square p
let[@def] surely_not (p : t) (a : t) (k : t) : bool = 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z * square p < square (2Z * k - 1Z) * a * below ()
(* The largest whole number from 1 on that fits, and 0 when none does. *)
let[@def] is_compactness (p : t) (a : t) (k : t) : bool = 0Z <= k && (k = 0Z || surely_fits p a k) && surely_not p a (k + 1Z)
let[@def] circle_says (l : word list) (a : t option list) : bool =
  size a = 3Z && is_figure_that a 1Z (or_else (first_why l 1Z 5Z) (no_answer_if (number_at l 3Z = 0Z))) (is_compactness (number_at l 1Z) (number_at l 3Z) (value a 1Z))
