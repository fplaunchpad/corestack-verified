(* The rule a second time, first half: what the numbers of a line are by their places alone, which lines are a question, and why one is refused. The
   answers are in plain_answers.ml. Nothing of question_spec.ml or crop_spec.ml is used in these two files, and of land_spec.ml only the names of its types.
   Number 0 is the first of a line. *)
open Bigint
open Land_spec

(* {1 The numbers of a list} *)

let[@def] rec amount (l : t list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
(* 0 behind the end. *)
let[@def] rec number_at (l : t list) (i : t) : t = match l with [] -> 0Z | v :: rest -> if i <= 0Z then v else number_at rest (i - 1Z)
let[@def transparent] inside (low : t) (v : t) (high : t) = not (v < low) && not (high < v)

(* {1 Section 2}  [2 t W], then W watersheds, then N and [x y] for each of N points. *)

(* A ring at place [p]: how many corners, and then x and y of each. *)
let[@def] corner_at (l : t list) (p : t) : corner = { x = number_at l p; y = number_at l (p + 1Z) }
let[@def] rec corners_from (l : t list) (p : t) (n : t) : ring = if n < 1Z then [] else corner_at l p :: corners_from l (p + 2Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] ring_end (l : t list) (p : t) : t = p + 1Z + 2Z * number_at l p
(* A part: how many rings, and then the rings. A watershed: how many parts, and then the parts. [p] is the place of the first of [n]. *)
let[@def] rec rings_from (l : t list) (p : t) (n : t) : part = if n < 1Z then [] else corners_from l (p + 1Z) (number_at l p) :: rings_from l (ring_end l p) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec rings_end (l : t list) (p : t) (n : t) : t = if n < 1Z then p else rings_end l (ring_end l p) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec parts_from (l : t list) (p : t) (n : t) : shed = if n < 1Z then [] else rings_from l (p + 1Z) (number_at l p) :: parts_from l (rings_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec parts_end (l : t list) (p : t) (n : t) : t = if n < 1Z then p else parts_end l (rings_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec sheds_from (l : t list) (p : t) (n : t) : shed list =
  if n < 1Z then [] else parts_from l (p + 1Z) (number_at l p) :: sheds_from l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec sheds_end (l : t list) (p : t) (n : t) : t = if n < 1Z then p else sheds_end l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]

(* Every count is there and at least 0, and what it counts is there. *)
let[@def] rec rings_fit (l : t list) (p : t) (n : t) : bool = n = 0Z || (0Z < n && p < amount l && 0Z <= number_at l p && ring_end l p <= amount l && rings_fit l (ring_end l p) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec parts_fit (l : t list) (p : t) (n : t) : bool =
  n = 0Z || (0Z < n && p < amount l && rings_fit l (p + 1Z) (number_at l p) && parts_fit l (rings_end l (p + 1Z) (number_at l p)) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec sheds_fit (l : t list) (p : t) (n : t) : bool =
  n = 0Z || (0Z < n && p < amount l && parts_fit l (p + 1Z) (number_at l p) && sheds_fit l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]

(* The watersheds, the place of N, and N. *)
let[@def] land_of (l : t list) : shed list = sheds_from l 3Z (number_at l 2Z)
let[@def] points_place (l : t list) : t = sheds_end l 3Z (number_at l 2Z)
let[@def] points_count (l : t list) : t = number_at l (points_place l)

(* {1 Which lines are a question} *)

let[@def] is_question (l : t list) : bool =
  let n = amount l in let v (i : t) = number_at l i in let section = v 0Z in
  (section = 2Z && 4Z <= n && sheds_fit l 3Z (v 2Z) && points_place l < n && 0Z <= points_count l && n = points_place l + 1Z + 2Z * points_count l)
  || (section = 3Z && 4Z <= n && inside 0Z (v 1Z) 1Z && inside 0Z (v 2Z) 1Z && n = 4Z + 5Z * v 3Z)
  || (section = 4Z && n = 4Z)
  || (section = 5Z && 4Z <= n && inside 0Z (v 2Z) 1Z && n = 4Z + 9Z * v 3Z)
  || (section = 6Z && n = 3Z)

(* {1 Why a question is refused}  Each reason alone. *)

(* One of the numbers at the places [p], [p + step], [p + 2 step] and so on is out of the range, and not [but]. *)
let[@def] rec one_out (l : t list) (p : t) (step : t) (low : t) (high : t) (but : t) : bool =
  0Z < step && p < amount l && ((number_at l p <> but && not (inside low (number_at l p) high)) || one_out l (p + step) step low high but)
[@@decreases if p < amount l then amount l - p else 0Z]

(* A ring with fewer than 3 corners among [n]; a part of [n] without a ring or with such a ring; and the same for watersheds. *)
let[@def] rec thin_ring (l : t list) (p : t) (n : t) : bool = 1Z <= n && (number_at l p <= 2Z || thin_ring l (ring_end l p) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec thin_part (l : t list) (p : t) (n : t) : bool = 1Z <= n && (number_at l p <= 0Z || thin_ring l (p + 1Z) (number_at l p) || thin_part l (rings_end l (p + 1Z) (number_at l p)) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec thin_shed (l : t list) (p : t) (n : t) : bool = 1Z <= n && (number_at l p <= 0Z || thin_part l (p + 1Z) (number_at l p) || thin_shed l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] off_map (c : corner) : bool = c.x < -180_000_000_000_000_000Z || 180_000_000_000_000_000Z < c.x || c.y < -90_000_000_000_000_000Z || 90_000_000_000_000_000Z < c.y
let[@def] rec off_ring (r : ring) : bool = match r with [] -> false | c :: rest -> off_ring rest || off_map c
let[@def] rec off_part (p : part) : bool = match p with [] -> false | r :: rest -> off_part rest || off_ring r
let[@def] rec off_shed (o : shed) : bool = match o with [] -> false | p :: rest -> off_shed rest || off_part p
let[@def] rec off_land (l : shed list) : bool = match l with [] -> false | o :: rest -> off_land rest || off_shed o

(* For [but]: 0 where nothing can be missing, as 0 is in every range here, and the number for missing. *)
let[@def transparent] never (u : unit) : t = 0Z
let[@def transparent] gone (u : unit) : t = -1_000_000_000_000_000_000Z

(* Number [field] of a record or prediction, with [width] numbers each, is out of its range in one of them: a number that cannot be missing, and one that
   can. The first is number 4 of the line. *)
let[@def transparent] any (l : t list) (field : t) (width : t) (low : t) (high : t) : bool = one_out l (4Z + field) width low high (never ())
let[@def transparent] some (l : t list) (field : t) (width : t) (low : t) (high : t) : bool = one_out l (4Z + field) width low high (gone ())

let[@def] wrong (l : t list) (why : t) : bool =
  let v (i : t) = number_at l i in
  if why = 21Z then v 1Z < 0Z || 1_000_000_000_000Z < v 1Z
  else if why = 22Z then v 2Z = 0Z
  else if why = 23Z then thin_shed l 3Z (v 2Z)
  else if why = 24Z then off_land (land_of l)
  else if why = 25Z then
    one_out l (points_place l + 1Z) 2Z (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z (never ()) || one_out l (points_place l + 2Z) 2Z (-90_000_000_000_000_000Z) 90_000_000_000_000_000Z (never ())
  else if why = 31Z then any l 0Z 5Z 0Z 1_000_000_000Z
  else if why = 32Z then any l 1Z 5Z 0Z 1Z
  else if why = 33Z then some l 2Z 5Z (-1_000_000_000_000Z) 1_000_000_000_000Z || some l 3Z 5Z 0Z 1_000_000_000_000_000_000Z || some l 4Z 5Z 0Z 1_000_000_000_000_000_000Z
  else if why = 41Z then not (inside (-2_208_988_800Z) (v 1Z) 4_102_444_799Z) || not (inside (-2_208_988_800Z) (v 2Z) 4_102_444_799Z)
  else if why = 42Z then not (inside (-50_400Z) (v 3Z) 50_400Z)
  else if why = 51Z then not (inside (-50_400Z) (v 1Z) 50_400Z)
  else if why = 52Z then any l 0Z 9Z 0Z 1_000_000_000Z
  else if why = 53Z then any l 1Z 9Z (-2_208_988_800Z) 4_102_444_799Z || any l 2Z 9Z (-2_208_988_800Z) 4_102_444_799Z
  else if why = 54Z then any l 3Z 9Z 0Z 1_000_000_000Z || any l 4Z 9Z 0Z 1_000_000_000Z || any l 5Z 9Z 0Z 1_000_000_000Z
  else if why = 55Z then some l 6Z 9Z 0Z 1_000_000_000_000_000_000Z || some l 7Z 9Z 0Z 1_000_000_000_000_000_000Z || some l 8Z 9Z 0Z 1_000_000_000_000_000_000Z
  else if why = 61Z then not (inside (-25_567Z) (v 1Z) 47_481Z) || not (inside (-25_567Z) (v 2Z) 47_481Z)
  else false

(* The reasons of a section are numbered from ten times the section and 1 on, in the order of the rule. *)
let[@def] last_reason (section : t) : t = if section = 2Z then 25Z else if section = 3Z then 33Z else if section = 4Z then 42Z else if section = 5Z then 55Z else 61Z
(* None of the reasons [from] to [last] holds. *)
let[@def] rec none_holds (l : t list) (from : t) (last : t) : bool = last < from || (not (wrong l from) && none_holds l (from + 1Z) last)
[@@decreases if from <= last then last + 1Z - from else 0Z]
let[@def] is_refused (l : t list) (why : t) : bool =
  let first = 10Z * number_at l 0Z + 1Z in inside first why (last_reason (number_at l 0Z)) && wrong l why && none_holds l first (why - 1Z)
let[@def] is_accepted (l : t list) : bool = none_holds l (10Z * number_at l 0Z + 1Z) (last_reason (number_at l 0Z))
