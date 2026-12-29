(* Section 17, entry 300, a second time: advice from the use of the land. Places: 4 trees, 5 shrubs, 6 farms, 7 single, and from 8 on for each watershed seven cells:
   trees at p, shrubs at p + 2, one crop in kharif at p + 4 and outside it at p + 6, two crops at p + 8, three at p + 10, and the code of the landform at p + 12. *)
open Bigint
open Word_spec
open Plain
open Grid_plain

(* One crop outside kharif counts only with single = 1. *)
let[@def] farm_reason (l : word list) (p : t) : t = or_else (why l (p + 4Z)) (or_else (if number_at l 7Z = 1Z then why l (p + 6Z) else 0Z) (or_else (why l (p + 8Z)) (why l (p + 10Z))))
let[@def] farm_share (l : word list) (p : t) : t = number_at l (p + 4Z) + number_at l (p + 8Z) + number_at l (p + 10Z) + (if number_at l 7Z = 1Z then number_at l (p + 6Z) else 0Z)
let[@def] is_farmed (l : word list) (p : t) : bool = number_at l 6Z < farm_share l p
let[@def] is_hilly (l : word list) (p : t) : bool = why l (p + 12Z) = 0Z && (number_at l (p + 12Z) = 0Z || number_at l (p + 12Z) = 2Z)
(* Hilly land decides against the advice, and so does too little farmland, whatever the other is. *)
let[@def] is_settled (l : word list) (p : t) : bool = is_hilly l p || (farm_reason l p = 0Z && not (is_farmed l p))
let[@def] advice_reason (l : word list) (p : t) : t = if is_settled l p then 0Z else or_else (why l (p + 12Z)) (farm_reason l p)
let[@def] rec advice_items (l : word list) (p : t) (n : t) (rest : item list) : item list =
  if n <= 0Z then rest
  else
    Figure (why l p, flag (number_at l 4Z < number_at l p), 1Z) :: Figure (why l (p + 2Z), flag (number_at l 5Z < number_at l (p + 2Z)), 1Z) :: Figure (advice_reason l p, flag (not (is_settled l p)), 1Z)
    :: advice_items l (p + 14Z) (n - 1Z) rest
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec farm_items (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then [] else Figure (farm_reason l p, farm_share l p, 1Z) :: Figure (farm_reason l p, flag (is_farmed l p), 1Z) :: farm_items l (p + 14Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] advice_argument (l : word list) : bool = bad_argument l 4Z 0Z 1_000_000Z || bad_argument l 5Z 0Z 1_000_000Z || bad_argument l 6Z 0Z 1_000_000Z || bad_argument l 7Z 0Z 1Z
let[@def] advice_range (l : word list) : bool = some_bad l 8Z (amount l) 0Z 1_000_000Z || bad_in_watersheds l 20Z 2Z 1Z 14Z (number_at l 2Z) 0Z 3Z
let[@def] advice_says (l : word list) (a : t option list) : bool = shows a 1Z (advice_items l 8Z (number_at l 2Z) (farm_items l 8Z (number_at l 2Z)))
