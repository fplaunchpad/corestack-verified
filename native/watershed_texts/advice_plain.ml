(* Section 17, entry 300, a second time: advice from the use of the land. Places: 4 trees, 5 shrubs, 6 farms, and from 7 on for each watershed five shares. *)
open Bigint
open Word_spec
open Plain
open Grid_plain

let[@def] crops_reason (l : word list) (p : t) : t = or_else (why l (p + 4Z)) (or_else (why l (p + 6Z)) (why l (p + 8Z)))
let[@def] crops_share (l : word list) (p : t) : t = number_at l (p + 4Z) + number_at l (p + 6Z) + number_at l (p + 8Z)
let[@def] rec advice_items (l : word list) (p : t) (n : t) (rest : item list) : item list =
  if n <= 0Z then rest
  else
    Figure (why l p, flag (number_at l 4Z < number_at l p), 1Z) :: Figure (why l (p + 2Z), flag (number_at l 5Z < number_at l (p + 2Z)), 1Z) :: Figure (crops_reason l p, flag (number_at l 6Z < crops_share l p), 1Z)
    :: advice_items l (p + 10Z) (n - 1Z) rest
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec crop_sum_items (l : word list) (p : t) (n : t) : item list = if n <= 0Z then [] else Figure (crops_reason l p, crops_share l p, 1Z) :: crop_sum_items l (p + 10Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] advice_argument (l : word list) : bool = bad_argument l 4Z 0Z 1_000_000Z || bad_argument l 5Z 0Z 1_000_000Z || bad_argument l 6Z 0Z 1_000_000Z
let[@def] advice_range (l : word list) : bool = some_bad l 7Z (amount l) 0Z 1_000_000Z
let[@def] advice_says (l : word list) (a : t option list) : bool = shows a 1Z (advice_items l 7Z (number_at l 2Z) (crop_sum_items l 7Z (number_at l 2Z)))
