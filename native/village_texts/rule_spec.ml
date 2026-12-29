(* Sections 3 to 15 of the rule: the numbers that are given out. Definition. *)
open Bigint
open Cell_spec
open Words_spec

(* {1 Section 4, the sum of a season} *)

(* {2 Days}  A day is counted from 1 January of the year 1, which has the number 1. *)

let[@def] rec days_before (y : t) (m : t) : t = if m <= 1Z then 0Z else days_before y (m - 1Z) + month_days y (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] year_end (y : t) : t = 365Z * y + y / 4Z - y / 100Z + y / 400Z
let[@def] day_number (y : t) (m : t) (d : t) : t = year_end (y - 1Z) + days_before y m + d

(* The days from [first] up to and without [behind]. Season 0 is kharif, 1 rabi and 2 zaid. *)
type span = { first : t; behind : t }
let[@def] season (y : t) (s : t) : span =
  if s = 0Z then { first = day_number y 7Z 1Z; behind = day_number y 11Z 1Z }
  else if s = 1Z then { first = day_number y 11Z 1Z; behind = day_number (y + 1Z) 3Z 1Z }
  else { first = day_number (y + 1Z) 3Z 1Z; behind = day_number (y + 1Z) 7Z 1Z }
type period = { days : span; value : figure }
let[@def] period (x : line) : period = let b = day_number (field x.nums 0Z) (field x.nums 1Z) (field x.nums 2Z) in { days = { first = b; behind = b + field x.nums 3Z }; value = plain (field x.nums 4Z) }
let[@def] rec periods (l : line list) : period list = match l with [] -> [] | x :: rest -> period x :: periods rest

(* {2 The places of a season} *)

let[@def] larger (a : t) (b : t) : t = if a < b then b else a
let[@def] smaller (a : t) (b : t) : t = if a < b then a else b
(* How many days two spans have in common. *)
let[@def] common (a : span) (b : span) : t = larger 0Z (smaller a.behind b.behind - larger a.first b.first)
let[@def] begins_in (a : span) (b : span) : bool = b.first <= a.first && a.first < b.behind
let[@def] rec places (by_days : bool) (z : span) (l : period list) : period list =
  match l with [] -> [] | p :: rest -> if (if by_days then common p.days z > 0Z else begins_in p.days z) then p :: places by_days z rest else places by_days z rest
let[@def] rec values (l : period list) : figure list = match l with [] -> [] | p :: rest -> p.value :: values rest
let[@def] rec known_sum (l : figure list) : t = match l with [] -> 0Z | c :: rest -> (if c.why = 0Z then c.v else 0Z) + known_sum rest
(* The last known one, M when there is none. *)
let[@def] rec last_known (l : figure list) : t = match l with [] -> m () | c :: rest -> if knowns rest <> 0Z || c.why <> 0Z then last_known rest else c.v
(* The exact sum of value * days in the season / length, as one fraction. *)
type fraction = { over_ : t; under : t }
let[@def] rec by_days_sum (z : span) (l : period list) : fraction =
  match l with
  | [] -> { over_ = 0Z; under = 1Z }
  | p :: rest ->
    let f = by_days_sum z rest in
    if p.value.why <> 0Z then f else begin let n = p.days.behind - p.days.first in { over_ = f.over_ * n + p.value.v * common p.days z * f.under; under = f.under * n } end
(* The days of the season in a period with a known value. *)
let[@def] rec known_days (z : span) (l : period list) : t = match l with [] -> 0Z | p :: rest -> (if p.value.why = 0Z then common p.days z else 0Z) + known_days z rest

(* [set]: 0 start and 1 days. [take]: 0 sum and 1 last. *)
let[@def] season_figure (set : t) (take : t) (gaps : t) (z : span) (l : period list) (rest : t list) : t list =
  let by_days = set = 1Z && take = 0Z in
  let p = places by_days z l in let c = values p in
  let f = by_days_sum z p in
  put (over (gap_reason gaps c) (if take = 1Z then last_known c else if by_days then nearest f.over_ f.under else known_sum c)) (knowns c :: count c :: known_days z l :: z.behind - z.first :: rest)
let[@def] rec seasons (set : t) (take : t) (gaps : t) (l : period list) (y : t) (last : t) : t list =
  if y <= last then season_figure set take gaps (season y 0Z) l (season_figure set take gaps (season y 1Z) l (season_figure set take gaps (season y 2Z) l (seasons set take gaps l (y + 1Z) last))) else []
[@@decreases if y <= last then last - y + 1Z else 0Z]

(* {1 Section 5, villages where two groups are many} *)

let[@def] rec keys_of (l : line list) : t list = match l with [] -> [] | x :: rest -> key x :: keys_of rest
let[@def] rec without_number (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (v < 1Z) + without_number rest
(* Each number from 1 on once, where it stands first. [seen]: those in front. *)
let[@def] rec once (seen : t list) (l : t list) : t list = match l with [] -> [] | v :: rest -> if v < 1Z || is_in v seen then once seen rest else v :: once (v :: seen) rest

type village = { number : t; p : figure; a : figure; b : figure; level : figure }
let[@def] level_of (la : t) (lb : t) (p : figure) (a : figure) (b : figure) : figure =
  let why = first_missing [ p; a; b ] in
  if why <> 0Z then missing why else if p.v = 0Z || a.v + b.v > p.v then missing 5Z else known (one_if (10_000Z * a.v > la * p.v) + one_if (10_000Z * b.v > lb * p.v))
let[@def] village (la : t) (lb : t) (census : layer) (k : t) : village =
  let p = cell census k 1Z in let a = cell census k 2Z in let b = cell census k 3Z in { number = k; p; a; b; level = level_of la lb p a b }
let[@def] rec villages (la : t) (lb : t) (census : layer) (l : t list) : village list = match l with [] -> [] | k :: rest -> village la lb census k :: villages la lb census rest
let[@def] rec levels (l : village list) : figure list = match l with [] -> [] | x :: rest -> x.level :: levels rest
(* [need]: 0 both and 1 one. *)
let[@def] is_marked (need : t) (x : village) : bool = x.level.why = 0Z && (x.level.v = 2Z || (need = 1Z && x.level.v = 1Z))
(* What the marked villages have together: 0 how many there are, 1 people, 2 and 3 the two groups, 4 the others. *)
let[@def] people (what : t) (x : village) : t = if what = 0Z then 1Z else if what = 1Z then x.p.v else if what = 2Z then x.a.v else if what = 3Z then x.b.v else x.p.v - x.a.v - x.b.v
let[@def] rec marked (need : t) (what : t) (l : village list) : t = match l with [] -> 0Z | x :: rest -> (if is_marked need x then people what x else 0Z) + marked need what rest
let[@def] rec each_level (l : village list) : t list = match l with [] -> [] | x :: rest -> x.number :: put x.level (each_level rest)
let[@def] groups_answer (need : t) (gaps : t) (rows : t list) (l : village list) : t list =
  let c = levels l in let why = gap_reason gaps c in let sum (what : t) : figure = over why (marked need what l) in
  without_number rows :: put (sum 0Z) (put (sum 1Z) (put (sum 2Z) (put (sum 3Z) (put (sum 4Z) (knowns c :: count c :: each_level l)))))

(* {1 Section 6, the villages of marked watersheds} *)

(* The marks of the watersheds from [w] to [last] whose list is known and has the village. *)
let[@def] rec marks_of (lists : layer) (marks : layer) (village : t) (w : t) (last : t) : figure list =
  if w <= last then (match bag_cell lists w with Full l when is_in village l -> cell marks w 1Z :: marks_of lists marks village (w + 1Z) last | _ -> marks_of lists marks village (w + 1Z) last) else []
[@@decreases if w <= last then last - w + 1Z else 0Z]
(* The largest known one, M when there is none. *)
let[@def] rec largest (l : figure list) : t = match l with [] -> m () | c :: rest -> let r = largest rest in if c.why <> 0Z || c.v < r then r else c.v
type mark = { of_ : figure; k : t; n : t }
let[@def] mark (gaps : t) (l : figure list) : mark = { of_ = over (gap_reason gaps l) (largest l); k = knowns l; n = count l }
let[@def] rec all_marks (gaps : t) (lists : layer) (marks : layer) (last : t) (l : t list) : mark list = match l with [] -> [] | v :: rest -> mark gaps (marks_of lists marks v 1Z last) :: all_marks gaps lists marks last rest
let[@def] rec how_often (v : t) (l : mark list) : t = match l with [] -> 0Z | x :: rest -> one_if (x.of_.v = v) + how_often v rest
let[@def] rec without_list (lists : layer) (w : t) (last : t) : t = if w <= last then one_if (match bag_cell lists w with Blank -> true | Full _ -> false) + without_list lists (w + 1Z) last else 0Z
[@@decreases if w <= last then last - w + 1Z else 0Z]
let[@def] rec each_mark (l : mark list) : t list = match l with [] -> [] | x :: rest -> put x.of_ (x.k :: x.n :: each_mark rest)
let[@def] marks_answer (unlisted : t) (l : mark list) : t list = how_often 1Z l :: how_often 0Z l :: how_often (m ()) l :: unlisted :: each_mark l

(* {1 Section 7, good for fish} *)

let[@def] fish (limit : t) (r : figure) (z : figure) (trend : figure) (rest : t list) : t list =
  let why = first_missing [ r; z; trend ] in
  let a = r.v > limit in let b = z.v > limit in let c = trend.v <> -1Z in
  put (over why (34Z * one_if a + 33Z * one_if b + 33Z * one_if c)) (put (over why (one_if (a && b && c))) rest)

(* {1 Section 8, classes and scores} *)

let[@def] class_by_number (low : t) (high : t) (top : t) (v : t) : figure =
  if v = m () then missing 4Z else if v < low then known 3Z else if v > high || (top = 0Z && v = high) then known 1Z else known 2Z
(* [use]: 0 name, 1 number and 2 either. [top]: 0 in and 1 out. *)
let[@def] class_of (use : t) (low : t) (high : t) (top : t) (name : bag) (v : t) : figure =
  let a = class_by_name name in let b = class_by_number low high top v in if use = 0Z then a else if use = 1Z then b else if a.why = 4Z then b else a
let[@def] score (c : figure) : t = if c.why <> 0Z then m () else if c.v = 1Z then 100Z else if c.v = 2Z then 66Z else 33Z
let[@def] put_class (c : figure) (rest : t list) : t list = put c (score c :: rest)

(* {1 Section 9, classes of the distances to schools} *)

let[@def] schools (le : t) (lh : t) (e : figure) (h : figure) : figure =
  let why = first_missing [ e; h ] in over why (if e.v > le && h.v > lh then 3Z else if e.v < le && h.v < lh then 1Z else 2Z)

(* {1 Section 10, which records belong to one settlement} *)

let[@def] rec record_keys (l : line list) : t list list = match l with [] -> [] | x :: rest -> record_key x :: record_keys rest
(* The list with one more in its place, or as it is when it has it. *)
let[@def] rec insert (k : t list) (l : t list list) : t list list = match l with [] -> [ k ] | x :: rest -> let o = order k x in if o = 0Z then l else if o < 0Z then k :: l else x :: insert k rest
(* Each once, in their order. *)
let[@def] rec sorted (l : t list list) : t list list = match l with [] -> [] | k :: rest -> insert k (sorted rest)
let[@def] rec tally (l : t list list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + tally rest
(* Which place of the list has [k], when the first is [i], and 0 for none. *)
let[@def] rec place_in (k : t list) (i : t) (l : t list list) : t = match l with [] -> 0Z | x :: rest -> if order k x = 0Z then i else place_in k (i + 1Z) rest
let[@def] rec ranks_in (groups : t list list) (l : t list list) (rest : t list) : t list = match l with [] -> rest | k :: l -> place_in k 1Z groups :: ranks_in groups l rest
let[@def] settlements (keys : t list list) (groups : t list list) : t list = tally groups :: ranks_in groups keys (ranks_in keys groups [])

(* {1 Section 11, shares, and what is left} *)

(* The key of a share: the larger share comes first, and M behind all, and of equal ones the one with the smaller place. *)
let[@def] share_key (v : t) (i : t) : t list = [ - v; i ]
let[@def] rec share_keys (i : t) (l : t list) : t list list = match l with [] -> [] | v :: rest -> share_key v i :: share_keys (i + 1Z) rest
let[@def] percent (v : t) : t = nearest v 100Z
let[@def] rec each_share (l : t list list) : t list =
  match l with [] -> [] | k :: rest -> let v = - field k 0Z in field k 1Z :: (if v = m () then m () else percent v) :: each_share rest
let[@def] rec total (l : t list) : t = match l with [] -> 0Z | v :: rest -> v + total rest
let[@def] shares_answer (least : t) (l : t list) : t list =
  let why = (match l with [] -> 5Z | _ -> if is_in (m ()) l then 4Z else 0Z) in let left = 1_000_000Z - total l in
  put (over why (percent left)) (put (over why (one_if (left > least))) (put (over why (one_if (left < - least))) (each_share (sorted (share_keys 1Z l)))))

(* {1 Section 12, number of stress patterns} *)

let[@def] is_stress (x : line) : bool = field x.nums 1Z = 1Z
let[@def] entries (x : line) : t list = match x.one with Blank -> [] | Full l -> l
(* The numbers of the lines with kind 1; and of those that list the watershed. *)
let[@def] rec stresses (l : line list) : t list = match l with [] -> [] | x :: rest -> if is_stress x then key x :: stresses rest else stresses rest
let[@def] rec stresses_in (w : t) (l : line list) : t list = match l with [] -> [] | x :: rest -> if is_stress x && is_in w (entries x) then key x :: stresses_in w rest else stresses_in w rest
let[@def] rec different (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (not (is_in v rest)) + different rest
let[@def] rec each_watershed (patterns : layer) (w : t) (last : t) : t list =
  if w <= last then put (match patterns with Absent -> missing 1Z | Lines l -> known (different (stresses_in w l))) (each_watershed patterns (w + 1Z) last) else []
[@@decreases if w <= last then last - w + 1Z else 0Z]
let[@def] patterns_answer (patterns : layer) (last : t) : t list = put (match patterns with Absent -> missing 1Z | Lines l -> known (different (stresses l))) (each_watershed patterns 1Z last)

(* {1 Section 13, one group or several} *)

let[@def] is_present (c : figure) : bool = c.why = 0Z && c.v > 0Z
let[@def] presence (c : figure) : t = if c.why <> 0Z then m () else one_if (is_present c)
let[@def] rec present (l : figure list) : t = match l with [] -> 0Z | c :: rest -> one_if (is_present c) + present rest
let[@def] mixture (l : figure list) : figure =
  let g = present l in if g >= 2Z then known 2Z else if knowns l <> count l then missing 4Z else if g = 1Z then known 1Z else missing 5Z

(* {1 Section 14, hectares to acres and to km2} *)

(* Ten-thousandths of an acre, and hundredths of a square kilometre, from square metres. *)
let[@def] acres (v : t) : t = nearest (390_625_000Z * v) 158_080_329Z
let[@def] square_km (v : t) : t = nearest v 10_000Z

(* {1 Section 15, works by status} *)

(* The records of a side with this status that are not left out. M stands for no status. *)
let[@def] is_counted (side : t) (status : t) (x : line) : bool = key x = side && field x.nums 1Z = status && field x.nums 2Z = 0Z
let[@def] rec counted (side : t) (status : t) (l : line list) : t = match l with [] -> 0Z | x :: rest -> one_if (is_counted side status x) + counted side status rest
let[@def] rec left_out (l : line list) : t = match l with [] -> 0Z | x :: rest -> one_if (field x.nums 2Z = 1Z) + left_out rest
(* [as_]: 0 alone, 1 approved and 2 later. *)
let[@def] submitted (as_ : t) (n2 : t) (n3 : t) (n4 : t) (n5 : t) : t = if as_ = 0Z then n2 else if as_ = 1Z then n2 + n3 else n2 + n3 + n4 + n5
let[@def] side_numbers (as_ : t) (side : t) (l : line list) (rest : t list) : t list =
  let n (status : t) : t = counted side status l in
  n 1Z :: submitted as_ (n 2Z) (n 3Z) (n 4Z) (n 5Z) :: n 3Z :: n 4Z :: n 5Z :: n (m ()) :: rest
let[@def] status_answer (as_ : t) (l : line list) : t list = side_numbers as_ 1Z l (side_numbers as_ 2Z l [ left_out l ])
