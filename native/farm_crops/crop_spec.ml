(* Sections 3 to 6 of the rule: one record for each farm, the crop year of a period, one crop for each farm and year, and the windows of a series.
   Definition. All numbers are whole and without a bound. *)
open Bigint

(* -10^18 stands for a number that is missing. *)
let[@def] missing (u : unit) : t = -1_000_000_000_000_000_000Z

(* {1 The first of several}  An item has a key, three numbers of which a larger one comes first, and what is said about it when it is taken. *)

type item = { key : t; r1 : t; r2 : t; r3 : t; says : t list }
(* A missing number comes after every number. *)
let[@def] larger (a : t) (b : t) : bool = if a = missing () then false else if b = missing () then true else b < a
(* [a] stands earlier in the list than [b]. *)
let[@def] goes_first (a : item) (b : item) : bool =
  larger a.r1 b.r1 || (a.r1 = b.r1 && (larger a.r2 b.r2 || (a.r2 = b.r2 && (larger a.r3 b.r3 || a.r3 = b.r3))))
(* The item of a key that is taken, its place in the list, and how many items have the key. *)
type entry = { place : t; best : item; many : t }
let[@def] with_item (i : t) (a : item) (e : entry option) : entry =
  match e with
  | None -> { place = i; best = a; many = 1Z }
  | Some e -> if goes_first a e.best then { place = i; best = a; many = e.many + 1Z } else { place = e.place; best = e.best; many = e.many + 1Z }
(* [i] is the place of the first of the list. A record that is left out has no item. *)
let[@def] rec entry_of (k : t) (l : item option list) (i : t) : entry option =
  match l with
  | [] -> None
  | None :: rest -> entry_of k rest (i + 1Z)
  | Some a :: rest -> let e = entry_of k rest (i + 1Z) in if a.key = k then Some (with_item i a e) else e

(* {1 Section 3} *)

type shape = { farm : t; inside : t; seen : t; sure : t; area : t }
let[@def] shape_item (cut : bool) (drop : bool) (r : shape) : item option =
  if (cut && r.inside = 0Z) || (drop && r.farm = 0Z) then None else Some { key = r.farm; r1 = r.seen; r2 = r.sure; r3 = r.area; says = [] }
let[@def] rec shape_items (cut : bool) (drop : bool) (l : shape list) : item option list = match l with [] -> [] | r :: rest -> shape_item cut drop r :: shape_items cut drop rest
(* 1 for each record that is taken, and else 0. *)
let[@def] rec marks (whole : item option list) (l : item option list) (i : t) : t list =
  match l with
  | [] -> []
  | None :: rest -> 0Z :: marks whole rest (i + 1Z)
  | Some a :: rest -> (match entry_of a.key whole 1Z with None -> 0Z | Some e -> if e.place = i then 1Z else 0Z) :: marks whole rest (i + 1Z)
(* The farms with more than one record: each is counted at its last record but one. *)
let[@def] rec with_more (l : item option list) : t =
  match l with
  | [] -> 0Z
  | None :: rest -> with_more rest
  | Some a :: rest -> with_more rest + (match entry_of a.key rest 1Z with None -> 0Z | Some e -> if e.many = 1Z then 1Z else 0Z)
let[@def] rec without_number (cut : bool) (drop : bool) (l : shape list) : t =
  match l with [] -> 0Z | r :: rest -> without_number cut drop rest + (if drop && r.farm = 0Z && not (cut && r.inside = 0Z) then 1Z else 0Z)

(* {1 The calendar} *)

let[@def] is_leap (y : t) : bool = (y mod 4Z = 0Z && y mod 100Z <> 0Z) || y mod 400Z = 0Z
let[@def] days_in (y : t) : t = if is_leap y then 366Z else 365Z
(* The day number of 1 January, from 1970 on and back. *)
let[@def] rec first_day (y : t) : t = if y = 1970Z then 0Z else if 1970Z < y then first_day (y - 1Z) + days_in (y - 1Z) else first_day (y + 1Z) - days_in y
[@@decreases if 1970Z < y then y - 1970Z else 1970Z - y]
(* January to June have 31, 28 or 29, 31, 30, 31 and 30 days. *)
let[@def] first_of_july (y : t) : t = first_day y + (if is_leap y then 182Z else 181Z)
(* The year of a day that is not before 1 January of [y]. *)
let[@def] rec year_from (y : t) (first : t) (day : t) : t =
  let next = first + days_in y in ghost_ (days_in_def y); if next <= day then year_from (y + 1Z) next day else y
[@@decreases if first < day then day - first else 0Z]

(* {1 Section 4} *)

let[@def] begins (shift : t) (y : t) : t = first_of_july y * 86_400Z - shift
let[@def] overlap (shift : t) (start : t) (stop : t) (y : t) : t =
  let from = begins shift y in let upto = begins shift (y + 1Z) in (if stop < upto then stop else upto) - (if from < start then start else from)
type season = { year : t; part : t }
(* The largest overlap with a crop year from [y] to [last], and the earliest among equals. *)
let[@def] rec season_from (shift : t) (start : t) (stop : t) (y : t) (last : t) : season =
  let here = { year = y; part = overlap shift start stop y } in
  if y < last then (let later = season_from shift start stop (y + 1Z) last in if later.part <= here.part then here else later) else here
[@@decreases if y < last then last - y else 0Z]
let[@def] season_of (shift : t) (start : t) (stop : t) : season = season_from shift start stop 1899Z 2099Z

(* {1 Section 5} *)

type prediction = { field : t; from : t; upto : t; c1 : t; c2 : t; c3 : t; s1 : t; s2 : t; s3 : t }
type first = Long | Sure
let[@def] usable (p : prediction) : bool = p.field <> 0Z && p.c1 <> 0Z && p.from < p.upto
let[@def] day_of (shift : t) (time : t) : t = (time + shift) / 86_400Z
let[@def] prediction_says (shift : t) (p : prediction) (s : season) : t list = [ p.c1; p.c2; p.c3; p.s1; p.s2; p.s3; day_of shift p.from; day_of shift p.upto; s.part ]
(* The key is 10,000 times the farm and the year behind it. The smaller start comes first. *)
let[@def] prediction_item (first : first) (shift : t) (p : prediction) (s : season) : item =
  { key = 10_000Z * p.field + s.year; r1 = (match first with Long -> s.part | Sure -> p.s1); r2 = (match first with Long -> p.s1 | Sure -> s.part); r3 = 0Z - p.from; says = prediction_says shift p s }
let[@def] rec prediction_items (first : first) (shift : t) (l : prediction list) : item option list =
  match l with [] -> [] | p :: rest -> (if usable p then Some (prediction_item first shift p (season_of shift p.from p.upto)) else None) :: prediction_items first shift rest

let[@def] rec before (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: before rest b
let[@def] line (k : t) (e : entry) (later : t list) : t list = k / 10_000Z :: k mod 10_000Z :: e.place :: before e.best.says (e.many :: later)
(* The lines of all keys from [k] up to and without [stop], in front of [later]. *)
let[@def] rec lines (l : item option list) (k : t) (stop : t) (later : t list) : t list =
  if k < stop then (let more = lines l (k + 1Z) stop later in match entry_of k l 1Z with None -> more | Some e -> line k e more) else later
[@@decreases if k < stop then stop - k else 0Z]
(* Behind the last farm, 10^9. *)
let[@def] no_key (u : unit) : t = 10_000_000_010_000Z

(* {1 Section 6} *)

type window = { opens : t; closes : t; cover : t }
let[@def] calendar_year (day : t) : t = year_from 1900Z (first_day 1900Z) day
let[@def] rec windows (s : t) (last : t) : window list =
  if s + 364Z <= last then { opens = s; closes = s + 364Z; cover = calendar_year s } :: windows (s + 364Z) last else []
[@@decreases if s <= last then last - s + 1Z else 0Z]
let[@def] rec amount_of (l : window list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + amount_of rest
let[@def] rec reached (first : t) (l : window list) : t = match l with [] -> first | w :: rest -> reached w.closes rest
(* The dates of a window without its last, which is the first of the next one. *)
let[@def] rec steps (day : t) (n : t) (later : t list) : t list = if 0Z < n then day :: steps (day + 14Z) (n - 1Z) later else later
[@@decreases if 0Z < n then n else 0Z]
let[@def] rec dates (l : window list) : t list =
  match l with [] -> [] | w :: rest -> steps w.opens 26Z (match rest with [] -> [ w.closes ] | _ -> dates rest)
