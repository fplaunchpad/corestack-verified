(* Section 17, entry 307, a second time: the state of the groundwater. Places: 4 turn, 5 gaps, 6 crit, 7 zero, 8 flat, and the changes from 9 on. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

(* The changes of the watershed whose cells start at place [p]. *)
let[@def] changes (l : word list) (p : t) : row = { x = p; x_step = 2Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
let[@def] change_trend (l : word list) (p : t) : t = trend l (changes l p) (number_at l 4Z) (number_at l 6Z)
let[@def] trend_reason (l : word list) (p : t) : t = trend_why l (changes l p) (number_at l 4Z) (number_at l 5Z)
let[@def] ground_reason (l : word list) (p : t) : t = or_else (row_why l (changes l p) (number_at l 5Z)) (trend_reason l p)
(* The states 1 to 3 when the changes add up to more than 0, or to 0 with zero = 0; 4 to 6 when they add up to 0 otherwise; and 7 to 9 when to less. Of three the
   first is for a trend upwards, the second for none with flat = 1, and the third for the others. *)
let[@def] ground_state (l : word list) (p : t) : t =
  let sum = products l (changes l p) 1Z in let way = change_trend l p in
  (if sum < 0Z then 6Z else if sum = 0Z && number_at l 7Z <> 0Z then 3Z else 0Z) + (if 1Z <= way then 1Z else if way = 0Z && number_at l 8Z = 1Z then 2Z else 3Z)

(* The final figures of the [n] watersheds from place [p] on, and then those of the steps. *)
let[@def] rec ground_items (l : word list) (p : t) (n : t) (rest : item list) : item list =
  if n <= 0Z then rest else Figure (ground_reason l p, ground_state l p, 1Z) :: ground_items l (p + watershed_size l 0Z 1Z) (n - 1Z) rest
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec ground_steps (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then []
  else
    let r = changes l p in let why = row_why l r (number_at l 5Z) in let sum = products l r 1Z in let many = used_from l r 1Z in
    Figure (why, sum, 1Z) :: Figure (why, sum, many) :: Figure (trend_reason l p, change_trend l p, 1Z) :: Number many :: ground_steps l (p + watershed_size l 0Z 1Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] ground_argument (l : word list) : bool =
  bad_argument l 4Z 1Z 2Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1_000_000_000Z || bad_argument l 7Z 0Z 1Z || bad_argument l 8Z 0Z 1Z
let[@def] ground_range (l : word list) : bool = bad_amounts l 9Z 2Z (number_at l 3Z) (watershed_size l 0Z 1Z)
let[@def] ground_says (l : word list) (a : t option list) : bool = shows a 1Z (ground_items l 9Z (number_at l 2Z) (ground_steps l 9Z (number_at l 2Z)))
