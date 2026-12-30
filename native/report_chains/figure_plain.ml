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
(* {1 299 in plain comparisons and sums}  The words from here on say which watersheds a mean uses and what they weigh, by the places of the line alone, and use no word of
   the second statement of section 2. A watershed stands from place [p] on: the area, the plains and the slopes, and then the shares; behind each value is its reason. *)

let[@def] is_known (l : word list) (q : t) : bool = number_at l (q + 1Z) = 0Z
(* A share that is known, or that has no line and is read as 0. *)
let[@def] is_taken (l : word list) (q : t) : bool = is_known l q || (number_at l 5Z = 1Z && number_at l (q + 1Z) = 2Z)
let[@def] amount_at (l : word list) (q : t) : t = if is_known l q then number_at l q else 0Z
(* Whether a watershed counts for use [k] on a side: its area is known, with [over] = 0 its plains and slopes too, and the share, or for farmland each crop that is asked for. *)
let[@def] counts (l : word list) (side : t) (k : t) (p : t) : bool =
  is_known l p && (number_at l 7Z = 1Z || (is_known l (p + 2Z) && is_known l (p + 4Z)))
  && (if k <> 4Z then is_taken l (p + 4Z + 2Z * k + 14Z * side)
      else let q = p + 12Z + 14Z * side in is_taken l q && (is_taken l (q + 2Z) || (side <> 0Z && number_at l 6Z <> 0Z)) && is_taken l (q + 4Z) && is_taken l (q + 6Z))
let[@def] share_here (l : word list) (side : t) (k : t) (p : t) : t =
  if k <> 4Z then amount_at l (p + 4Z + 2Z * k + 14Z * side)
  else let q = p + 12Z + 14Z * side in amount_at l q + (if side <> 0Z && number_at l 6Z <> 0Z then 0Z else amount_at l (q + 2Z)) + amount_at l (q + 4Z) + amount_at l (q + 6Z)
let[@def] rec counted (l : word list) (side : t) (k : t) (p : t) (n : t) : t = if n <= 0Z then 0Z else counted l side k (p + 34Z) (n - 1Z) + (if counts l side k p then 1Z else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
(* What the weights of the [n] watersheds from place [p] on that count add up to, and with [shared] the weights times the share. A weight is the area, and with [over] = 0
   the area times plains and slopes. *)
let[@def] rec land_sum (l : word list) (side : t) (k : t) (p : t) (n : t) (shared : bool) : t =
  if n <= 0Z then 0Z else land_sum l side k (p + 34Z) (n - 1Z) shared
    + (if counts l side k p then number_at l p * (if number_at l 7Z = 1Z then 1Z else number_at l (p + 2Z) + number_at l (p + 4Z)) * (if shared then share_here l side k p else 1Z) else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
