(* The words of the laws in figure_laws.ml, which are about how the final figures lie: [a] are the numbers of an answer, and [o] and [q] are places of it. *)
open Bigint
open Word_spec
open Plain
open Slopes_plain

(* The figure at place [o] is missing, or lies in the range. *)
let[@def] lies (a : t option list) (o : t) (low : t) (high : t) : bool = match out a o with Some v -> low <= v && v <= high | None -> true
(* When the figure at place [o] is 1, so is that at [q]. *)
let[@def] brings (a : t option list) (o : t) (q : t) : bool = match out a o with Some v -> if v = 1Z then gives a q 1Z else true | None -> true
(* The figures at the two places are missing together, and else the second is 1 when the first is [v], and 0 when it is not. *)
let[@def] marks_it (a : t option list) (o : t) (v : t) (q : t) : bool = match out a o, out a q with Some s, Some g -> (if s = v then g = 1Z else g = 0Z) | None, None -> true | _ -> false
(* The known areas of [n] watersheds of [size] places, the first at [p], together. *)
let[@def] rec known_land (l : word list) (p : t) (size : t) (n : t) : t = if n <= 0Z then 0Z else known_land l (p + size) size (n - 1Z) + (if why l p = 0Z then number_at l p else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
(* Each of the [n] watersheds from place [p] on that the figure of use [k] on a side uses has a share in the range. *)
let[@def] rec shares_lie (l : word list) (side : t) (k : t) (p : t) (n : t) (low : t) (high : t) : bool =
  n <= 0Z || ((use_lack l p side k <> 0Z || (low <= use_share l p side k && use_share l p side k <= high)) && shares_lie l side k (p + 34Z) (n - 1Z) low high)
[@@decreases if n <= 0Z then 0Z else n]
(* What the plains and slopes of the [n] watersheds from place [p] on that this figure uses add up to: area times plains and slopes, in whole numbers, and with
   [shared] the same times the share of the use [k]. *)
let[@def] rec parts_land (l : word list) (side : t) (k : t) (p : t) (n : t) (shared : bool) : t =
  if n <= 0Z then 0Z else parts_land l side k (p + 34Z) (n - 1Z) shared
    + (if use_lack l p side k = 0Z then number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z)) * (if shared then use_share l p side k else 1Z) else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
