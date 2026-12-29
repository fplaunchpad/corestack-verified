(* Section 17, entry 305, a second time: water bodies. Places: 4 least, 5 gaps, 6 crit, and from 7 on for each body its area and the areas of its years. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

let[@def] body_size (l : word list) : t = watershed_size l 1Z 1Z
let[@def] body_years (l : word list) (p : t) : row = { x = p + 2Z; x_step = 2Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
let[@def] body_reason (l : word list) (p : t) : t = trend_why l (body_years l p) 1Z (number_at l 5Z)
let[@def] body_trend (l : word list) (p : t) : t = trend l (body_years l p) 1Z (number_at l 6Z)

(* Of the [n] bodies from place [p] on: those with a known area, those of them with one above [least], those with a trend, those whose trend is downwards, and why
   the first without a trend has none. *)
let[@def] rec known_bodies (l : word list) (p : t) (n : t) : t = if n <= 0Z then 0Z else known_bodies l (p + body_size l) (n - 1Z) + flag (why l p = 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec large_bodies (l : word list) (p : t) (n : t) : t = if n <= 0Z then 0Z else large_bodies l (p + body_size l) (n - 1Z) + flag (why l p = 0Z && number_at l 4Z < number_at l p)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec told_bodies (l : word list) (p : t) (n : t) : t = if n <= 0Z then 0Z else told_bodies l (p + body_size l) (n - 1Z) + flag (body_reason l p = 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec falling_bodies (l : word list) (p : t) (n : t) : t = if n <= 0Z then 0Z else falling_bodies l (p + body_size l) (n - 1Z) + flag (body_reason l p = 0Z && body_trend l p < 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec first_untold (l : word list) (p : t) (n : t) : t = if n <= 0Z then 0Z else or_else (body_reason l p) (first_untold l (p + body_size l) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec body_items (l : word list) (p : t) (n : t) : item list = if n <= 0Z then [] else Figure (body_reason l p, body_trend l p, 1Z) :: body_items l (p + body_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] bodies_argument (l : word list) : bool = bad_argument l 4Z 0Z 100_000_000_000_000Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1_000_000_000Z
let[@def] bodies_range (l : word list) : bool = bad_areas l 7Z 2Z 1Z (body_size l) || bad_areas l 9Z 2Z (number_at l 3Z) (body_size l)
let[@def] all_body_items (l : word list) : item list =
  let w = number_at l 2Z in let told = told_bodies l 7Z w in let falling = falling_bodies l 7Z w in
  Number (large_bodies l 7Z w) :: Figure ((if number_at l 5Z = 1Z && 1Z <= told then 0Z else first_untold l 7Z w), 1_000_000Z * falling, told) :: Number (known_bodies l 7Z w) :: Number falling :: Number told :: body_items l 7Z w
let[@def] bodies_says (l : word list) (a : t option list) : bool = shows a 1Z (all_body_items l)
