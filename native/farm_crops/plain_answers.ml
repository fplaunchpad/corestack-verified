(* The rule a second time, second half: what the numbers of an answer have to be. [l] are the numbers of a line of the input, [a] those of the line that is
   given out for it, with the 0 in front. One thing is taken from the definition: [Gap_spec.free_square], of which the contract says in points of the plane
   when it finds a square. *)
open Bigint
open Land_spec
open Plain

(* {1 Section 2}  Number i of the answer is for point i, from 1. *)

(* The point is on the line of the edge, and not on the same side of both ends. *)
let[@def] on_side (p : corner) (c : corner) (x : t) (y : t) : bool =
  (y - p.y) * (c.x - p.x) = (x - p.x) * (c.y - p.y) && (x - p.x) * (x - c.x) <= 0Z && (y - p.y) * (y - c.y) <= 0Z
(* An edge from [p] to [c] passes the height [y] when one end is above it and the other is not, at the x of p.x + (y - p.y) (c.x - p.x) / (c.y - p.y). *)
let[@def] passes_east (p : corner) (c : corner) (x : t) (y : t) : bool =
  let rise = c.y - p.y in ((p.y <= y && y < c.y) || (c.y <= y && y < p.y)) && 0Z < (p.x * rise + (y - p.y) * (c.x - p.x) - x * rise) * rise
let[@def] rec last_corner (c : corner) (r : ring) : corner = match r with [] -> c | d :: rest -> last_corner d rest
(* [p] is the corner in front of the first. *)
let[@def] rec passing (p : corner) (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> passing c rest x y + (if passes_east p c x y then 1Z else 0Z)
let[@def] rec on_ring (p : corner) (r : ring) (x : t) (y : t) : bool = match r with [] -> false | c :: rest -> on_ring c rest x y || on_side p c x y
(* All edges of all rings of a part that pass east of the point. The point is in the part when their number is odd. *)
let[@def] rec part_passing (p : part) (x : t) (y : t) : t = match p with [] -> 0Z | r :: rest -> part_passing rest x y + (match r with [] -> 0Z | c :: later -> passing (last_corner c later) r x y)
let[@def] rec part_side (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> part_side rest x y || (match r with [] -> false | c :: later -> on_ring (last_corner c later) r x y)
let[@def] rec shed_point (o : shed) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> shed_point rest x y || part_side p x y || part_passing p x y mod 2Z = 1Z
let[@def] rec land_point (l : shed list) (x : t) (y : t) : bool = match l with [] -> false | o :: rest -> land_point rest x y || shed_point o x y

let[@def] point_at (l : t list) (i : t) : corner = let p = points_place l + 2Z * i - 1Z in { x = number_at l p; y = number_at l (p + 1Z) }
let[@def] kind_is (l : t list) (c : corner) (v : t) : bool =
  if land_point (land_of l) c.x c.y then v = 1Z else (match Gap_spec.free_square (number_at l 1Z) (land_of l) c with Some _ -> v = 0Z | None -> v = 2Z)
let[@def] rec kinds_are (l : t list) (a : t list) (i : t) : bool = points_count l < i || (kind_is l (point_at l i) (number_at a i) && kinds_are l a (i + 1Z))
[@@decreases let n = points_count l in if i <= n then n + 1Z - i else 0Z]

(* {1 Section 3}  [3 cut blank n], then [farm inside when sure area] for each of n records. [record l k i] is number i of record k, both from 1. *)

let[@def] record (l : t list) (k : t) (i : t) : t = number_at l (5Z * k + i - 2Z)
let[@def] is_cut_off (l : t list) (k : t) : bool = number_at l 1Z = 1Z && record l k 2Z = 0Z
let[@def] is_blank (l : t list) (k : t) : bool = number_at l 2Z = 0Z && record l k 1Z = 0Z
let[@def] is_left (l : t list) (k : t) : bool = not (is_cut_off l k) && not (is_blank l k)
(* Record [j] comes before record [k]. The number for missing is smaller than all others, so the larger number wins with it too. *)
let[@def] newer (l : t list) (j : t) (k : t) : bool =
  let more (i : t) = record l k i < record l j i in let same (i : t) = record l j i = record l k i in
  more 3Z || (same 3Z && more 4Z) || (same 3Z && same 4Z && more 5Z) || (same 3Z && same 4Z && same 5Z && j < k)
(* None of the records from [j] on is one of the same farm that comes before [k]. *)
let[@def] rec no_newer (l : t list) (k : t) (j : t) : bool = number_at l 3Z < j || (not (is_left l j && record l j 1Z = record l k 1Z && newer l j k) && no_newer l k (j + 1Z))
[@@decreases let n = number_at l 3Z in if j <= n then n + 1Z - j else 0Z]
let[@def] rec marks_are (l : t list) (a : t list) (k : t) : bool = number_at l 3Z < k || (number_at a k = (if is_left l k && no_newer l k 1Z then 1Z else 0Z) && marks_are l a (k + 1Z))
[@@decreases let n = number_at l 3Z in if k <= n then n + 1Z - k else 0Z]
(* The records of the farm of [k] before place [j]. A farm with more than one record has one second record. *)
let[@def] rec earlier (l : t list) (k : t) (j : t) : t = if j <= 1Z then 0Z else earlier l k (j - 1Z) + (if is_left l (j - 1Z) && record l (j - 1Z) 1Z = record l k 1Z then 1Z else 0Z)
[@@decreases if j <= 1Z then 0Z else j]
let[@def] rec second_records (l : t list) (k : t) : t = if number_at l 3Z < k then 0Z else second_records l (k + 1Z) + (if is_left l k && earlier l k k = 1Z then 1Z else 0Z)
[@@decreases let n = number_at l 3Z in if k <= n then n + 1Z - k else 0Z]
let[@def] rec blanks (l : t list) (k : t) : t = if number_at l 3Z < k then 0Z else blanks l (k + 1Z) + (if is_blank l k && not (is_cut_off l k) then 1Z else 0Z)
[@@decreases let n = number_at l 3Z in if k <= n then n + 1Z - k else 0Z]

(* {1 The calendar}  The day number of 1 January and of 1 July of a year in one step: a year has 365 days and every fourth one more, but not three of
   four full centuries. *)

let[@def] january (y : t) : t = 365Z * y + (y - 1Z) / 4Z - (y - 1Z) / 100Z + (y - 1Z) / 400Z - 719_527Z
let[@def] july (y : t) : t = 365Z * y + y / 4Z - y / 100Z + y / 400Z - 719_346Z

(* {1 Section 4}  [4 start end shift] *)

(* What is left of the period when the part before crop year [y] and the part behind it are taken away. *)
let[@def] shared (start : t) (stop : t) (shift : t) (y : t) : t =
  let opens = july y * 86_400Z - shift in let next = july (y + 1Z) * 86_400Z - shift in
  stop - start - (if start < opens then opens - start else 0Z) - (if next < stop then stop - next else 0Z)
(* Every crop year from [from] on is below [y] with a smaller part, or above it with none that is larger. *)
let[@def] rec none_larger (start : t) (stop : t) (shift : t) (y : t) (from : t) : bool =
  2099Z < from || ((if from < y then shared start stop shift from < shared start stop shift y else shared start stop shift from <= shared start stop shift y) && none_larger start stop shift y (from + 1Z))
[@@decreases if from <= 2099Z then 2100Z - from else 0Z]
let[@def] is_crop_year (start : t) (stop : t) (shift : t) (y : t) : bool = 1899Z <= y && y <= 2099Z && none_larger start stop shift y 1899Z

(* {1 Section 5}  [5 shift first n], then [farm start end c1 c2 c3 s1 s2 s3] for each of n predictions. *)

let[@def] item (l : t list) (k : t) (i : t) : t = number_at l (9Z * k + i - 6Z)
let[@def] item_part (l : t list) (k : t) (y : t) : t = shared (item l k 2Z) (item l k 3Z) (number_at l 1Z) y
(* Prediction [k] is a usable one of this farm and crop year. *)
let[@def] is_of (l : t list) (farm : t) (y : t) (k : t) : bool =
  item l k 1Z = farm && item l k 1Z <> 0Z && item l k 4Z <> 0Z && item l k 2Z < item l k 3Z && is_crop_year (item l k 2Z) (item l k 3Z) (number_at l 1Z) y
(* Prediction [j] comes before [k], both of crop year [y]. *)
let[@def] stronger (l : t list) (y : t) (j : t) (k : t) : bool =
  let p = item_part l j y - item_part l k y in let s = item l j 7Z - item l k 7Z in let start = item l k 2Z - item l j 2Z in
  let one = if number_at l 2Z = 0Z then p else s in let two = if number_at l 2Z = 0Z then s else p in
  0Z < one || (one = 0Z && 0Z < two) || (one = 0Z && two = 0Z && 0Z < start) || (one = 0Z && two = 0Z && start = 0Z && j < k)
let[@def] rec no_stronger (l : t list) (farm : t) (y : t) (k : t) (j : t) : bool = number_at l 3Z < j || (not (is_of l farm y j && stronger l y j k) && no_stronger l farm y k (j + 1Z))
[@@decreases let n = number_at l 3Z in if j <= n then n + 1Z - j else 0Z]
let[@def] rec count_of (l : t list) (farm : t) (y : t) (j : t) : t = if number_at l 3Z < j then 0Z else count_of l farm y (j + 1Z) + (if is_of l farm y j then 1Z else 0Z)
[@@decreases let n = number_at l 3Z in if j <= n then n + 1Z - j else 0Z]
(* [day] is the day of the local clock that the time is in. *)
let[@def] is_day (l : t list) (time : t) (day : t) : bool = let local = time + number_at l 1Z in day * 86_400Z <= local && local < day * 86_400Z + 86_400Z
(* The 13 numbers of a line from place [i] on. *)
let[@def] line_is (l : t list) (a : t list) (farm : t) (y : t) (i : t) : bool =
  let v (j : t) = number_at a (i + j) in let k = v 2Z in
  v 0Z = farm && v 1Z = y && 1Z <= k && k <= number_at l 3Z && is_of l farm y k && no_stronger l farm y k 1Z
  && v 3Z = item l k 4Z && v 4Z = item l k 5Z && v 5Z = item l k 6Z && v 6Z = item l k 7Z && v 7Z = item l k 8Z && v 8Z = item l k 9Z
  && is_day l (item l k 2Z) (v 9Z) && is_day l (item l k 3Z) (v 10Z) && v 11Z = item_part l k y && v 12Z = count_of l farm y 1Z
(* Every farm and every crop year from [farm] and [y] on, one after the other, has its line at [i] when it has a usable prediction, and else none, and
   nothing is behind the last line. *)
let[@def] rec lines_are (l : t list) (a : t list) (farm : t) (y : t) (i : t) : bool =
  if 1_000_000_000Z < farm then amount a = i
  else if 2099Z < y then lines_are l a (farm + 1Z) 1899Z i
  else if 1Z <= count_of l farm y 1Z then line_is l a farm y i && lines_are l a farm (y + 1Z) (i + 13Z) else lines_are l a farm (y + 1Z) i
[@@decreases (if farm <= 1_000_000_000Z then 1_000_000_001Z - farm else 0Z), (if y <= 2099Z then 2100Z - y else 0Z)]

(* {1 Section 6}  [6 first last]. The number of windows n, three numbers for each window, the day that is reached, and the dates. *)

let[@def] rec windows_are (first : t) (a : t list) (n : t) (w : t) : bool =
  n <= w || (let day = first + 364Z * w in let p = 2Z + 3Z * w in let y = number_at a (p + 2Z) in
    number_at a p = day && number_at a (p + 1Z) = day + 364Z && january y <= day && day < january (y + 1Z) && windows_are first a n (w + 1Z))
[@@decreases if w < n then n - w else 0Z]
let[@def] rec dates_are (first : t) (a : t list) (p : t) (n : t) (j : t) : bool = n <= j || (number_at a (p + j) = first + 14Z * j && dates_are first a p n (j + 1Z))
[@@decreases if j < n then n - j else 0Z]
let[@def] series_is (first : t) (last : t) (a : t list) : bool =
  let n = number_at a 1Z in let dates = if n = 0Z then 0Z else 26Z * n + 1Z in
  0Z <= n && (n = 0Z || first + 364Z * n <= last) && last < first + 364Z * n + 364Z && amount a = 3Z + 3Z * n + dates && windows_are first a n 0Z && number_at a (2Z + 3Z * n) = first + 364Z * n
  && dates_are first a (3Z + 3Z * n) dates 0Z

(* {1 All sections} *)

let[@def] answer_says (l : t list) (a : t list) : bool =
  let v (i : t) = number_at l i in let section = v 0Z in
  number_at a 0Z = 0Z
  && (if section = 2Z then amount a = 1Z + points_count l && kinds_are l a 1Z
      else if section = 3Z then amount a = v 3Z + 3Z && marks_are l a 1Z && number_at a (v 3Z + 1Z) = second_records l 1Z && number_at a (v 3Z + 2Z) = blanks l 1Z
      else if section = 4Z then
        (if v 2Z <= v 1Z then amount a = 2Z && number_at a 1Z = 0Z
         else amount a = 4Z && number_at a 1Z = 1Z && is_crop_year (v 1Z) (v 2Z) (v 3Z) (number_at a 2Z) && number_at a 3Z = shared (v 1Z) (v 2Z) (v 3Z) (number_at a 2Z))
      else if section = 5Z then lines_are l a 1Z 1899Z 1Z
      else series_is (v 1Z) (v 2Z) a)
