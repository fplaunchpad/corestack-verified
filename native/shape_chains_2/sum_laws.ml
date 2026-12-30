(* No work is lost: the five numbers add up to all works, and the total of a region is the number of the counted works that count for it. *)
open Bigint
open Land_spec
open Works_spec

let rec (five_add_up @ total) (q : jobs) (r : In_places.Region_spec.region list) (m : work list) :
    {u : unit | let l = settle_all q r m in with_fate 0Z l + with_fate 1Z l + with_fate 2Z l + with_fate 3Z l + with_fate 4Z l = many m} =
  let l = settle_all q r m in settle_all_def q r m; many_def m; with_fate_def 0Z l; with_fate_def 1Z l; with_fate_def 2Z l; with_fate_def 3Z l; with_fate_def 4Z l;
  match m with
  | [] -> ()
  | w :: s ->
    five_add_up q r s; settle_def q r w; let homes = homes_of q.shared r w.where in
    fate_def q.from q.upto q.unknown (year_in w.stamp) (In_texts.Words_spec.kind_of w.sort) (match homes with [] -> false | _ :: _ -> true)

(* How often the counted works count for the region [n]. *)
let[@def] rec reach (n : int) (l : settled list) : t = match l with [] -> 0Z | s :: r -> (if s.fate_ = 4Z then times n s.homes else 0Z) + reach n r
let rec (kinds_split @ total) (n : int) (year : t) (k : t) (s : settled) (r : settled list) :
    {u : unit | kinds_sum n year k (s :: r) = kinds_sum n year k r + (if s.fate_ = 4Z && is_year s.year year && k <= s.column_ && s.column_ <= 7Z then times n s.homes else 0Z)} =
  kinds_sum_def n year k (s :: r); kinds_sum_def n year k r; count_def n year k (s :: r); if 7Z < k then () else kinds_split n year (k + 1Z) s r
[@@decreases if 7Z < k then 0Z else 8Z - k]
let[@def] in_years (year : t option) (from : t) (upto : t) : bool = match year with None -> false | Some y -> from <= y && y <= upto
let rec (years_split @ total) (n : int) (year : t) (upto : t) (s : settled) (r : settled list) :
    {u : unit | years_sum n year upto (s :: r) = years_sum n year upto r + (if s.fate_ = 4Z && in_years s.year year upto && 0Z <= s.column_ && s.column_ <= 7Z then times n s.homes else 0Z)} =
  years_sum_def n year upto (s :: r); years_sum_def n year upto r; in_years_def s.year year upto; in_years_def s.year (year + 1Z) upto; is_year_def s.year year;
  if upto < year then () else begin kinds_split n year 0Z s r; years_split n (year + 1Z) upto s r end
[@@decreases if upto < year then 0Z else upto + 1Z - year]
let rec (no_sum @ total) (n : int) (year : t) (k : t) : {u : unit | kinds_sum n year k [] = 0Z} = kinds_sum_def n year k []; count_def n year k []; if 7Z < k then () else no_sum n year (k + 1Z)
[@@decreases if 7Z < k then 0Z else 8Z - k]
let rec (no_sums @ total) (n : int) (year : t) (upto : t) : {u : unit | years_sum n year upto [] = 0Z} = years_sum_def n year upto []; if upto < year then () else begin no_sum n year 0Z; no_sums n (year + 1Z) upto end
[@@decreases if upto < year then 0Z else upto + 1Z - year]
let rec (kind_range @ total) (k : {k : t | 1Z <= k}) (name : t list) : {u : unit | let v = In_texts.Words_spec.kind_from k name in 0Z <= v && v <= 7Z} = In_texts.Words_spec.kind_from_def k name; if 7Z < k then () else kind_range (k + 1Z) name
[@@decreases if 7Z < k then 0Z else 8Z - k]
let rec (total_is @ total) (q : jobs) (r : In_places.Region_spec.region list) (n : int) (m : work list) : {u : unit | let l = settle_all q r m in years_sum n q.from q.upto l = reach n l} =
  let l = settle_all q r m in settle_all_def q r m; reach_def n l;
  match m with
  | [] -> no_sums n q.from q.upto
  | w :: s ->
    let e = settle q r w in total_is q r n s; years_split n q.from q.upto e (settle_all q r s); settle_def q r w; in_years_def e.year q.from q.upto; let kind = In_texts.Words_spec.kind_of w.sort in
    In_texts.Words_spec.kind_of_def w.sort; (match w.sort with In_texts.Cell_spec.Blank -> () | In_texts.Cell_spec.Full t -> kind_range 1Z (In_texts.Words_spec.tidy t)); column_def q.unknown kind;
    let homes = homes_of q.shared r w.where in fate_def q.from q.upto q.unknown (year_in w.stamp) kind (match homes with [] -> false | _ :: _ -> true)
(* The same of the numbers of an answer, in the words of the second statement: for any works and any regions they add up to the number of works. *)
let rec (five_told @ total) (q : jobs) (l : In_places.Form_spec.line list) (m : work list) :
    {u : unit | Works_plain.how_many q l 0Z m + Works_plain.how_many q l 1Z m + Works_plain.how_many q l 2Z m + Works_plain.how_many q l 3Z m + Works_plain.how_many q l 4Z m = Works_plain.how_many_works m} =
  Works_plain.how_many_def q l 0Z m; Works_plain.how_many_def q l 1Z m; Works_plain.how_many_def q l 2Z m; Works_plain.how_many_def q l 3Z m; Works_plain.how_many_def q l 4Z m; Works_plain.how_many_works_def m;
  match m with
  | [] -> ()
  | w :: r ->
    five_told q l r; Works_plain.is_case_def q l 0Z w; Works_plain.is_case_def q l 1Z w; Works_plain.is_case_def q l 2Z w; Works_plain.is_case_def q l 3Z w; Works_plain.is_case_def q l 4Z w; Works_plain.in_time_def q w
