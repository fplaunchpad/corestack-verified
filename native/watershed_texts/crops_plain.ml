(* Section 17, entry 304, a second time: crops. Places: 4 gaps, 5 low, 6 high, 7 c and 8 d, and from 9 on for each watershed its land and, year by year, the land with
   one, two and three crops. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

let[@def] crops_size (l : word list) : t = watershed_size l 1Z 3Z

(* {1 A year}  A field is a watershed in one year: why it is not used, 0 when it is, and its four areas. *)

type field = { no_field : t; once_ : t; twice : t; thrice : t; all_land : t }
(* The watershed starts at place [p], and the year is [y]. *)
let[@def] field_at (l : word list) (p : t) (y : t) : field =
  let q = p + 6Z * y in
  { no_field = or_else (why l (q - 4Z)) (or_else (why l (q - 2Z)) (or_else (why l q) (why l p))); once_ = number_at l (q - 4Z); twice = number_at l (q - 2Z); thrice = number_at l q; all_land = number_at l p }
let[@def] rec fields (l : word list) (p : t) (y : t) (n : t) : field list = if n <= 0Z then [] else field_at l p y :: fields l (p + crops_size l) y (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* [what] is 1, 2 or 3 for so many crops, and 0 for all the land. *)
let[@def] land_of (what : t) (f : field) : t = if what = 1Z then f.once_ else if what = 2Z then f.twice else if what = 3Z then f.thrice else f.all_land
let[@def] rec used_fields (f : field list) : t = match f with [] -> 0Z | x :: rest -> used_fields rest + flag (x.no_field = 0Z)
let[@def] rec first_no_field (f : field list) : t = match f with [] -> 0Z | x :: rest -> or_else x.no_field (first_no_field rest)
let[@def] rec land_total (what : t) (f : field list) : t = match f with [] -> 0Z | x :: rest -> land_total what rest + (if x.no_field = 0Z then land_of what x else 0Z)
let[@def] fields_reason (gaps : t) (f : field list) : t =
  or_else (match f with [] -> 5Z | _ :: _ -> if gaps = 1Z && 1Z <= used_fields f then 0Z else first_no_field f) (no_answer_if (land_total 0Z f <= 0Z))
let[@def] unused_land (f : field list) : t = let left = land_total 0Z f - land_total 1Z f - land_total 2Z f - land_total 3Z f in if left <= 0Z then 0Z else left
let[@def] rec crop_items (l : word list) (y : t) (rest : item list) : item list =
  if number_at l 3Z < y then rest
  else
    let f = fields l 9Z y (number_at l 2Z) in let r = fields_reason (number_at l 4Z) f in let all = land_total 0Z f in
    Figure (r, 1_000_000Z * land_total 1Z f, all) :: Figure (r, 1_000_000Z * land_total 2Z f, all) :: Figure (r, 1_000_000Z * land_total 3Z f, all) :: Figure (r, 1_000_000Z * unused_land f, all) :: crop_items l (y + 1Z) rest
[@@decreases if number_at l 3Z < y then 0Z else number_at l 3Z - y + 1Z]

(* {1 The classes}  A grade is why a watershed has none, 0 when it has one, and the number 1, 2 or 3. *)

type grade = { no_grade : t; grade : t }
(* The land with two crops of all years, each in the land of the watershed. *)
let[@def] two_crops (l : word list) (p : t) : row = { x = p + 4Z; x_step = 6Z; y = p; y_step = 0Z; n = number_at l 3Z }
let[@def] grade_at (l : word list) (p : t) : grade =
  let r = two_crops l p in let u = 1_000_000Z * worths l r 1Z in let v = weights l r 1Z in
  { no_grade = or_else (row_why l r (number_at l 4Z)) (no_answer_if (v <= 0Z)); grade = (if v * number_at l 5Z < u then (if u < v * number_at l 6Z then 2Z else 3Z) else 1Z) }
let[@def] rec grades (l : word list) (p : t) (n : t) : grade list = if n <= 0Z then [] else grade_at l p :: grades l (p + crops_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec with_grade (v : t) (g : grade list) : t = match g with [] -> 0Z | x :: rest -> with_grade v rest + flag (x.no_grade = 0Z && x.grade = v)
let[@def] rec graded (g : grade list) : t = match g with [] -> 0Z | x :: rest -> graded rest + flag (x.no_grade = 0Z)
let[@def] rec first_no_grade (g : grade list) : t = match g with [] -> 0Z | x :: rest -> or_else x.no_grade (first_no_grade rest)
let[@def] rec grade_items (g : grade list) : item list = match g with [] -> [] | x :: rest -> Figure (x.no_grade, x.grade, 1Z) :: grade_items rest
let[@def] has_quorum (l : word list) (v : t) (g : grade list) : bool = number_at l 7Z * graded g <= with_grade v g * number_at l 8Z
let[@def] common_grade (l : word list) (g : grade list) : t = if has_quorum l 1Z g then 1Z else if has_quorum l 2Z g then 2Z else if has_quorum l 3Z g then 3Z else 0Z

let[@def] all_crop_items (l : word list) : item list =
  let g = grades l 9Z (number_at l 2Z) in
  Figure ((if number_at l 4Z = 1Z && 1Z <= graded g then 0Z else first_no_grade g), common_grade l g, 1Z) :: Number (with_grade 1Z g) :: Number (with_grade 2Z g) :: Number (with_grade 3Z g) :: crop_items l 1Z (grade_items g)
let[@def] crops_argument (l : word list) : bool =
  bad_argument l 4Z 0Z 1Z || bad_argument l 5Z 0Z 1_000_000Z || bad_argument l 6Z 0Z 1_000_000Z || bad_argument l 7Z 0Z (number_at l 8Z) || bad_argument l 8Z 1Z 1_000Z
let[@def] crops_range (l : word list) : bool = some_bad l 9Z (amount l) 0Z 100_000_000_000_000Z
let[@def] crops_says (l : word list) (a : t option list) : bool = shows a 1Z (all_crop_items l)
