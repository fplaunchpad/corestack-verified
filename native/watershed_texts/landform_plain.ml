(* Section 17, entry 313, a second time: the landform of a group. Places: 4 gaps, 5 weigh, and from 6 on for each watershed seven cells, 14 places: the code, the area
   and the five shares. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

let[@def] form_codes (l : word list) : row = { x = 6Z; x_step = 14Z; y = -1Z; y_step = 0Z; n = number_at l 2Z }
(* Share [k] of all watersheds, from 1 plains to 5 hill slopes, beside their areas or alone. *)
let[@def] form_shares (l : word list) (k : t) : row = { x = 8Z + 2Z * k; x_step = 14Z; y = (if number_at l 5Z = 1Z then 8Z else -1Z); y_step = 14Z; n = number_at l 2Z }
let[@def] form_item (l : word list) (k : t) : item =
  let r = form_shares l k in let all = weights l r 1Z in Figure (or_else (row_why l r (number_at l 4Z)) (no_answer_if (all <= 0Z)), products l r 1Z, all)
let[@def] form_reason (l : word list) : t = row_why l (form_codes l) (number_at l 4Z)
(* The items when [v] is the code of the group. *)
let[@def] form_items (l : word list) (v : t) : item list =
  let r = form_codes l in
  [ Figure (form_reason l, v, 1Z); form_item l 1Z; form_item l 2Z; form_item l 3Z; form_item l 4Z; form_item l 5Z; Number (if form_reason l = 0Z then sharing l r 1Z v 1Z else 0Z); Number (used_from l r 1Z) ]

let[@def] landform_argument (l : word list) : bool = bad_argument l 4Z 0Z 1Z || bad_argument l 5Z 0Z 1Z
let[@def] bad_shares (l : word list) (p : t) (size : t) : bool = bad_in_watersheds l p 2Z 1Z size (number_at l 2Z) 0Z 1_000_000Z
let[@def] landform_range (l : word list) : bool =
  bad_in_watersheds l 6Z 2Z 1Z 14Z (number_at l 2Z) 0Z 100Z || bad_areas l 8Z 2Z 1Z 14Z || bad_shares l 10Z 14Z || bad_shares l 12Z 14Z || bad_shares l 14Z 14Z || bad_shares l 16Z 14Z || bad_shares l 18Z 14Z
(* The code is at place 1, and as many watersheds have it as any other, and of such codes it is the smallest. *)
let[@def] landform_says (l : word list) (a : t option list) : bool = shows a 1Z (form_items l (value a 1Z)) && (form_reason l <> 0Z || is_frequent l (form_codes l) (value a 1Z))
