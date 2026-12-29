(* Section 17, entry 297, a second time: the grade of the rain. Places: 4 gaps, 5 to 8 the four limits, and the rain from 9 on. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

(* The years of the watershed whose cells start at place [p], why their mean is missing, and what they add up to. *)
let[@def] rain_years (l : word list) (p : t) : row = { x = p; x_step = 2Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
let[@def] rain_reason (l : word list) (p : t) : t = row_why l (rain_years l p) (number_at l 4Z)
let[@def] rain_sum (l : word list) (p : t) : t = products l (rain_years l p) 1Z
let[@def] rain_count (l : word list) (p : t) : t = used_from l (rain_years l p) 1Z
(* The grade starts at 4 and loses one for each limit that is above the mean. *)
let[@def] misses (l : word list) (p : t) (i : t) : t = flag (rain_sum l p < rain_count l p * number_at l i)
let[@def] rain_class_at (l : word list) (p : t) : t = 4Z - misses l p 5Z - misses l p 6Z - misses l p 7Z - misses l p 8Z

let[@def] rec class_items (l : word list) (p : t) (n : t) (rest : item list) : item list =
  if n <= 0Z then rest else Figure (rain_reason l p, rain_class_at l p, 1Z) :: class_items l (p + watershed_size l 0Z 1Z) (n - 1Z) rest
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec mean_items (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then [] else Figure (rain_reason l p, rain_sum l p, rain_count l p) :: Number (rain_count l p) :: mean_items l (p + watershed_size l 0Z 1Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] bad_limit (l : word list) (i : t) : bool = bad_argument l i 0Z 100_000_000_000_000Z
let[@def] rain_argument (l : word list) : bool = bad_argument l 4Z 0Z 1Z || bad_limit l 5Z || bad_limit l 6Z || bad_limit l 7Z || bad_limit l 8Z
let[@def] rain_range (l : word list) : bool = bad_amounts l 9Z 2Z (number_at l 3Z) (watershed_size l 0Z 1Z)
let[@def] rain_says (l : word list) (a : t option list) : bool = shows a 1Z (class_items l 9Z (number_at l 2Z) (mean_items l 9Z (number_at l 2Z)))
