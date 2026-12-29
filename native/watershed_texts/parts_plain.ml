(* Section 8 a second time: parts of an area, their sum and the rest. Places: 1 op, 2 limit, 3 n, 4 the whole, and the parts from 6 on. *)
open Bigint
open Word_spec
open Plain

let[@def] parts_question (l : word list) : bool = 6Z <= amount l && is_number l 3Z && 0Z <= number_at l 3Z && amount l = 6Z + 2Z * number_at l 3Z
let[@def] parts_argument (l : word list) : bool = bad_argument l 1Z 1Z 6Z || bad_argument l 2Z 0Z 10_000_000_000_000_000Z
let[@def] parts_size (l : word list) : bool = outside 1Z (number_at l 3Z) 100Z
let[@def] parts_range (l : word list) : bool = some_bad l 4Z (amount l) 0Z 100_000_000_000_000Z

(* The share of [amount_], which is known when [reason] is 0, in the whole stands at place [o]. *)
let[@def] is_share (l : word list) (a : t option list) (o : t) (reason : t) (amount_ : t) : bool =
  is_quotient a o (or_else reason (or_else (why l 4Z) (no_answer_if (number_at l 4Z = 0Z)))) (amount_ * 1_000_000Z) (number_at l 4Z)
(* From place [o] on stand the shares of the parts from place [p] on. *)
let[@def] rec shares_say (l : word list) (a : t option list) (p : t) (stop : t) (o : t) : bool =
  stop <= p || (is_share l a o (why l p) (number_at l p) && shares_say l a (p + 2Z) stop (o + 2Z))
[@@decreases if p < stop then stop - p else 0Z]
(* What is left of the whole, and nothing when the parts are more. *)
let[@def] left_over (whole : t) (total : t) : t = if total < whole then whole - total else 0Z
let[@def] parts_says (l : word list) (a : t option list) : bool =
  let stop = amount l in let total = known_total l 6Z stop in let whole = number_at l 4Z in let parts = first_why l 6Z stop in let both = or_else parts (why l 4Z) in
  size a = stop + 7Z && is_figure a 1Z parts total && is_figure a 3Z parts (flag (satisfies (number_at l 1Z) total (number_at l 2Z)))
  && is_figure a 5Z both (left_over whole total) && is_figure a 7Z both (flag (whole < total)) && shares_say l a 6Z stop 9Z
  && is_share l a (stop + 3Z) parts total && is_share l a (stop + 5Z) parts (left_over whole total)
