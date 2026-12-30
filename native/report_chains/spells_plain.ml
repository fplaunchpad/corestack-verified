(* Section 3 a second time: the pattern of drought and the years. Places: 1 the entry, 2 W, 3 Y, 4 gaps, 5 unknown, 6 weeks, 7 edge, 8 later, 9 often, 10 spell,
   11 among, and from 12 on for each watershed its area and then year by year the moderate weeks, the severe ones and the length of the dry spells. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain
open Marked_plain

let[@def] spells_size (l : word list) : t = watershed_size l 1Z 3Z

(* {1 A year of a watershed}  Its moderate weeks stand at place [q]. *)

let[@def] year_place (p : t) (j : t) : t = p + 2Z + 6Z * (j - 1Z)
let[@def] weeks_gap (l : word list) (q : t) : t = or_else (why l q) (why l (q + 2Z))
(* There are enough weeks for a drought. With [above] = 1 just enough are too few. *)
let[@def] is_drought (l : word list) (q : t) (above : t) : bool =
  let spare = number_at l (q + 2Z) + number_at l q - number_at l 6Z in if above = 1Z then 1Z <= spare else 0Z <= spare
let[@def] rec drought_years (l : word list) (q : t) (n : t) : part list =
  if n <= 0Z then [] else { lack_ = weeks_gap l q; marked = is_drought l q (number_at l 7Z); area = 1Z } :: drought_years l (q + 6Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

(* {1 The two signs of a watershed}  Its area stands at place [p]. *)

let[@def] droughts (l : word list) (p : t) : part list = drought_years l (p + 2Z) (number_at l 3Z)
let[@def] droughts_reason (l : word list) (p : t) : t = parts_reason (number_at l 4Z) (droughts l p)
let[@def] dry_spells (l : word list) (p : t) : row = { x = p + 6Z; x_step = 6Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
let[@def] spells_reason (l : word list) (p : t) : t = row_why l (dry_spells l p) (number_at l 4Z)
let[@def] spells_sum (l : word list) (p : t) : t = worths l (dry_spells l p) 1Z
let[@def] spells_years (l : word list) (p : t) : t = used_from l (dry_spells l p) 1Z
let[@def] is_frequent_ (l : word list) (p : t) : condition = { open_ = droughts_reason l p; met = number_at l 9Z <= marked_area (droughts l p) }
let[@def] is_long (l : word list) (p : t) : condition = { open_ = spells_reason l p; met = number_at l 10Z * spells_years l p <= spells_sum l p }
let[@def] two_reason (l : word list) (p : t) : t = both_reason (number_at l 5Z) (is_frequent_ l p) (is_long l p)
let[@def] has_two (l : word list) (p : t) : bool = both_hold (is_frequent_ l p) (is_long l p)
(* One that is true decides, and with [unknown] = 1 a missing one is false. *)
let[@def] any_reason (unknown : t) (c : condition) (d : condition) : t = if unknown = 1Z || is_true c || is_true d then 0Z else or_else c.open_ d.open_
let[@def] one_reason (l : word list) (p : t) : t = any_reason (number_at l 5Z) (is_frequent_ l p) (is_long l p)
let[@def] has_one (l : word list) (p : t) : bool = is_true (is_frequent_ l p) || is_true (is_long l p)

(* {1 All watersheds}  The [n] from place [p] on. *)

let[@def] rec two_parts (l : word list) (p : t) (n : t) : part list =
  if n <= 0Z then [] else { lack_ = or_else (two_reason l p) (why l p); marked = has_two l p; area = number_at l p } :: two_parts l (p + spells_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* Those that are looked at in year [j]. A watershed that is known to have neither sign is left out when only those with one are asked for. *)
let[@def] is_out (l : word list) (p : t) : bool = number_at l 11Z = 1Z && one_reason l p = 0Z && not (has_one l p)
let[@def] year_lack (l : word list) (p : t) (j : t) : t = or_else (if number_at l 11Z = 1Z then one_reason l p else 0Z) (or_else (weeks_gap l (year_place p j)) (why l p))
let[@def] rec year_parts (l : word list) (j : t) (p : t) (n : t) : part list =
  if n <= 0Z then []
  else
    let rest = year_parts l j (p + spells_size l) (n - 1Z) in
    if is_out l p then rest else { lack_ = year_lack l p j; marked = is_drought l (year_place p j) (number_at l 8Z); area = number_at l p } :: rest
[@@decreases if n <= 0Z then 0Z else n]

(* {1 The figures} *)

let[@def] in_year_ (l : word list) (j : t) : part list = year_parts l j 12Z (number_at l 2Z)
let[@def] year_item (l : word list) (j : t) : item =
  let m = in_year_ l j in Figure (or_else (parts_reason (number_at l 4Z) m) (no_answer_if (used_area m <= 0Z)), 1_000_000Z * marked_area m, used_area m)
let[@def] rec share_items (l : word list) (j : t) (rest : item list) : item list = if number_at l 3Z < j then rest else year_item l j :: share_items l (j + 1Z) rest
[@@decreases if number_at l 3Z < j then 0Z else number_at l 3Z - j + 1Z]
let[@def] rec count_items (l : word list) (j : t) (rest : item list) : item list = if number_at l 3Z < j then rest else Number (used_parts (in_year_ l j)) :: count_items l (j + 1Z) rest
[@@decreases if number_at l 3Z < j then 0Z else number_at l 3Z - j + 1Z]
let[@def] rec sign_items (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then []
  else
    Figure (two_reason l p, flag (has_two l p), 1Z) :: Figure (one_reason l p, flag (has_one l p), 1Z) :: Figure (droughts_reason l p, marked_area (droughts l p), 1Z) :: Number (used_parts (droughts l p))
    :: Figure (spells_reason l p, spells_sum l p, 1Z) :: Figure (spells_reason l p, spells_years l p, 1Z) :: sign_items l (p + spells_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] spells_items (l : word list) : item list =
  marked_items (number_at l 4Z) (two_parts l 12Z (number_at l 2Z)) (share_items l 1Z (count_items l 1Z (sign_items l 12Z (number_at l 2Z))))

let[@def] spells_argument (l : word list) : bool =
  bad_argument l 4Z 0Z 1Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 100Z || bad_argument l 7Z 0Z 1Z || bad_argument l 8Z 0Z 1Z || bad_argument l 9Z 0Z 100Z
  || bad_argument l 10Z 0Z 100_000_000_000_000Z || bad_argument l 11Z 0Z 1Z
let[@def] spells_range (l : word list) : bool =
  let size = spells_size l in let w = number_at l 2Z in let y = number_at l 3Z in
  bad_areas l 12Z 2Z 1Z size || bad_in_watersheds l 14Z 6Z y size w 0Z 100Z || bad_in_watersheds l 16Z 6Z y size w 0Z 100Z || bad_areas l 18Z 6Z y size
let[@def] spells_says (l : word list) (a : t option list) : bool = shows a 1Z (spells_items l)
