(* Section 4 of rule_2.md: employment works by region, year and kind. Definition. The regions of a list and whether a position is in one are those of native/places, the
   year and the kind of a work those of native/village_texts, both unchanged. The questions of step 3 are those of step 7 of pipeline C, which native/villages has for tables:
   step_laws.ml says that the two are the same. *)
open Bigint
open Land_spec
open In_places
open Handed

(* A work: its position, its stamp and its kind. A text is a bag of native/village_texts: Blank, or the list of its characters, each as its number in Unicode. *)
type work = { where : Area_spec.corner option; stamp : In_texts.Cell_spec.bag; sort : In_texts.Cell_spec.bag }
(* A question: the years [from] and [upto], [unknown], [shared], and in [enough] the argument `least`. *)
type jobs = { from : t; upto : t; unknown : t; shared : t; enough : t; areas : shed list; works : work list }

(* {1 Step 1, the regions of a work}  Their numbers, in the order of the regions. *)

let[@def] rec holding (c : Form_spec.corner) (r : Region_spec.region list) : int list =
  match r with [] -> [] | g :: s -> if Shape_spec.inside c g.Region_spec.shape then g.Region_spec.number :: holding c s else holding c s
let[@def] lowest (l : int list) : int list = match l with [] -> [] | v :: _ -> [ v ]
let[@def] homes_of (shared : t) (r : Region_spec.region list) (p : Area_spec.corner option) : int list =
  match p with None -> [] | Some c -> let h = holding (corner_of c) r in if shared = 0Z then lowest h else h

(* {1 Steps 2 and 3, the year, the kind and what becomes of a work} *)

let[@def] year_in (b : In_texts.Cell_spec.bag) : t option = let y = In_texts.Words_spec.year_of b in if y.In_texts.Cell_spec.why = 0Z then Some y.In_texts.Cell_spec.v else None
(* 0 undated, 1 other years, 2 left out, 3 outside, 4 counted. *)
let[@def] fate (from : t) (upto : t) (unknown : t) (year : t option) (kind : t) (placed : bool) : t =
  match year with None -> 0Z | Some y -> if y < from || upto < y then 1Z else if kind = 0Z && unknown = 2Z then 2Z else if placed then 4Z else 3Z
let[@def] column (unknown : t) (kind : t) : t = if kind = 0Z && unknown = 1Z then 7Z else kind
(* A work after the three steps. *)
type settled = { fate_ : t; year : t option; column_ : t; homes : int list }
let[@def] settle (q : jobs) (r : Region_spec.region list) (w : work) : settled =
  let homes = homes_of q.shared r w.where in let year = year_in w.stamp in let kind = In_texts.Words_spec.kind_of w.sort in
  { fate_ = fate q.from q.upto q.unknown year kind (match homes with [] -> false | _ :: _ -> true); year; column_ = column q.unknown kind; homes }
let[@def] rec settle_all (q : jobs) (r : Region_spec.region list) (l : work list) : settled list = match l with [] -> [] | w :: s -> settle q r w :: settle_all q r s

(* {1 The counts}  1 for each of the regions of a counted work, in its year and kind. *)

let[@def] rec times (n : int) (l : int list) : t = match l with [] -> 0Z | v :: r -> (if of_int v = of_int n then 1Z else 0Z) + times n r
let[@def] is_year (y : t option) (v : t) : bool = match y with None -> false | Some y -> y = v
let[@def] rec count (n : int) (year : t) (k : t) (l : settled list) : t =
  match l with [] -> 0Z | s :: r -> (if s.fate_ = 4Z && is_year s.year year && s.column_ = k then times n s.homes else 0Z) + count n year k r
let[@def] rec with_fate (f : t) (l : settled list) : t = match l with [] -> 0Z | s :: r -> (if s.fate_ = f then 1Z else 0Z) + with_fate f r
let[@def] rec unplaced (l : work list) : t = match l with [] -> 0Z | w :: r -> (match w.where with None -> 1Z | Some _ -> 0Z) + unplaced r

(* {1 The answer}  For a region its counts by year, and in a year by kind from 0 to 7, each in front of [rest]; and what they add up to. *)

let[@def] rec kinds_out (n : int) (year : t) (k : t) (l : settled list) (rest : t option list) : t option list = if 7Z < k then rest else Some (count n year k l) :: kinds_out n year (k + 1Z) l rest
[@@decreases if 7Z < k then 0Z else 8Z - k]
let[@def] rec years_out (n : int) (year : t) (upto : t) (l : settled list) (rest : t option list) : t option list =
  if upto < year then rest else kinds_out n year 0Z l (years_out n (year + 1Z) upto l rest)
[@@decreases if upto < year then 0Z else upto + 1Z - year]
let[@def] rec kinds_sum (n : int) (year : t) (k : t) (l : settled list) : t = if 7Z < k then 0Z else count n year k l + kinds_sum n year (k + 1Z) l
[@@decreases if 7Z < k then 0Z else 8Z - k]
let[@def] rec years_sum (n : int) (year : t) (upto : t) (l : settled list) : t = if upto < year then 0Z else kinds_sum n year 0Z l + years_sum n (year + 1Z) upto l
[@@decreases if upto < year then 0Z else upto + 1Z - year]
let[@def] low (total : t) (enough : t) : t = if total < enough then 1Z else 0Z
let[@def] rec areas_out (q : jobs) (r : Region_spec.region list) (l : settled list) (rest : t option list) : t option list =
  match r with
  | [] -> rest
  | g :: s -> let n = g.Region_spec.number in let total = years_sum n q.from q.upto l in Some (of_int n) :: years_out n q.from q.upto l (Some total :: Some (low total q.enough) :: areas_out q s l rest)
let[@def] works_answer (q : jobs) : t option list =
  let r = Region_spec.regions (lines_of q.areas) in let l = settle_all q r q.works in
  Some (many r) :: areas_out q r l [ Some (with_fate 0Z l); Some (with_fate 1Z l); Some (with_fate 2Z l); Some (with_fate 3Z l); Some (with_fate 4Z l); Some (unplaced q.works) ]

(* {1 What is refused}  11 Argument, 12 Size and 13 Range, the first that holds, and 0 for none. *)

let[@def] is_short (b : In_texts.Cell_spec.bag) : bool = match b with In_texts.Cell_spec.Blank -> true | In_texts.Cell_spec.Full l -> many l <= 1_000Z
let[@def] rec all_short (l : work list) : bool = match l with [] -> true | w :: r -> is_short w.stamp && is_short w.sort && all_short r
let[@def] rec works_in (l : work list) : bool = match l with [] -> true | w :: r -> (match w.where with None -> true | Some c -> is_place c) && works_in r
let[@def] works_refusal (q : jobs) : t =
  if not (in_ 1_900Z q.from 2_200Z && in_ 1_900Z q.upto 2_200Z && q.from <= q.upto && q.upto - q.from <= 99Z && in_ 0Z q.unknown 2Z && in_ 0Z q.shared 1Z && in_ 0Z q.enough 1_000_000Z) then 11Z
  else if not (many q.areas <= 10_000_000Z && many q.works <= 1_000_000Z && Villages_spec.sheds_size q.areas <= 100_000_000Z && all_short q.works) then 12Z
  else if not (Villages_spec.sheds_in q.areas && works_in q.works) then 13Z else 0Z
