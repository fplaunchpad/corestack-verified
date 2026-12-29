(* Section 3 a second time: how many of a group satisfy a condition. Places: 1 op, 2 limit, 3 c, 4 d, 5 edge, 6 gaps, 7 there, 8 n, and the members from 9 on. *)
open Bigint
open Word_spec
open Plain

let[@def] group_question (l : word list) : bool =
  9Z <= amount l && is_number l 7Z && is_number l 8Z && 0Z <= number_at l 8Z && amount l = 9Z + 2Z * number_at l 8Z && (number_at l 7Z = 1Z || (number_at l 7Z = 0Z && number_at l 8Z = 0Z))
let[@def] group_argument (l : word list) : bool =
  bad_argument l 1Z 1Z 6Z || bad_argument l 2Z (-100_000_000_000_000Z) 100_000_000_000_000Z || bad_argument l 4Z 1Z 1_000Z || bad_argument l 3Z 0Z (number_at l 4Z)
  || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1Z
let[@def] group_size (l : word list) : bool = 10_000_001Z <= number_at l 8Z
let[@def] group_range (l : word list) : bool = some_bad l 9Z (amount l) (-100_000_000_000_000Z) 100_000_000_000_000Z

(* How many of the cells from place [p] on are known and satisfy the condition. *)
let[@def] rec hit_count (l : word list) (op : t) (limit : t) (p : t) (stop : t) : t =
  if stop <= p then 0Z else hit_count l op limit (p + 2Z) stop + (if why l p = 0Z && satisfies op (number_at l p) limit then 1Z else 0Z)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] group_says (l : word list) (a : t option list) : bool =
  let stop = amount l in let k = known_count l 9Z stop in let h = hit_count l (number_at l 1Z) (number_at l 2Z) 9Z stop in let reason = why_list l (number_at l 6Z) 9Z stop in
  size a = 11Z
  && (if number_at l 7Z = 0Z then is_figure a 1Z 1Z 0Z && is_figure a 3Z 1Z 0Z && is_figure a 5Z 1Z 0Z && is_figure a 7Z 1Z 0Z && is_figure a 9Z 1Z 0Z
      else
        is_figure a 1Z 0Z (number_at l 8Z) && is_figure a 3Z 0Z k && is_figure a 5Z 0Z h && is_quotient a 7Z reason (h * 1_000_000Z) k
        && is_figure a 9Z reason (flag (satisfies (if number_at l 5Z = 0Z then 5Z else 3Z) (h * number_at l 4Z) (number_at l 3Z * k))))
