(* The code for section 4. The regions, the boxes around them and whether a position is in one are the code of native/places. Each count of the definition goes through all
   works. Here each work puts one number for each of its regions into a tree, made of the region, the year and the kind, and a count is looked up there. *)
open Land_spec
open Handed
open Works_spec
open In_places

(* {1 The works, settled} *)

let rec (quick_holding @ total) (c : Form_spec.corner) (h : Site_code.held list) (l : Region_spec.region list @ ghost) (fact : {u : unit | Site_code.all_held h l} @ ghost) : {r : int list | r === holding c l} =
  ghost_ (Site_code.all_held_def h l; holding_def c l);
  match h with
  | [] -> []
  | k :: later ->
    let rest = quick_holding c later (ghost_ (match l with [] -> [] | _ :: more -> more)) (ghost_ ()) in
    if Shape_code.inside_of c k.Site_code.b then k.Site_code.g.Region_spec.number :: rest else rest
let (quick_settle @ total) (q : jobs) (h : Site_code.held list) (l : Region_spec.region list @ ghost) (fact : {u : unit | Site_code.all_held h l} @ ghost) (w : work) : {r : settled | r === settle q l w} =
  ghost_ (settle_def q l w; homes_of_def q.shared l w.where);
  let homes = (match w.where with None -> [] | Some c -> let h = quick_holding (corner_of c) h (ghost_ l) (ghost_ ()) in if Bigint.equal q.shared 0Z then lowest h else h) in
  let year = year_in w.stamp in let kind = In_texts.Words_spec.kind_of w.sort in
  { fate_ = fate q.from q.upto q.unknown year kind (match homes with [] -> false | _ :: _ -> true); year; column_ = column q.unknown kind; homes }
let rec (quick_settle_all @ total) (q : jobs) (h : Site_code.held list) (l : Region_spec.region list @ ghost) (fact : {u : unit | Site_code.all_held h l} @ ghost) (m : work list) : {r : settled list | r === settle_all q l m} =
  ghost_ (settle_all_def q l m); match m with [] -> [] | w :: s -> let e = quick_settle q h (ghost_ l) (ghost_ ()) w in e :: quick_settle_all q h (ghost_ l) (ghost_ ()) s

(* {1 The tree}  One number for a region from 1 to 10^9, a year from 1900 to 2299 and a kind from 0 to 7, and -1 for what is not in these ranges. *)

let[@def] is_key (n : int) (y : int) (k : int) : bool = 1 <= n && n <= 1_000_000_000 && 1900 <= y && y <= 2299 && 0 <= k && k <= 7
let[@def] key (n : int) (y : int) (k : int) : int = 3200 * n + 8 * (y - 1900) + k
let (one_key @ total) (n : int) (y : int) (k : {k : int | is_key n y k}) (m : int) (z : int) (j : {j : int | is_key m z j}) : {u : unit | 0 <= key n y k && (key n y k = key m z j) = (n = m && y = z && k = j)} =
  is_key_def n y k; is_key_def m z j; key_def n y k; key_def m z j
let[@def] rec put_all (t : Tally.tree) (y : int) (k : int) (l : int list) : Tally.tree = match l with [] -> t | n :: s -> let t = put_all t y k s in if is_key n y k then Tally.add t (key n y k) else t
let rec (all_put @ total) (t : Tally.tree) (y : int) (k : int) (l : int list) (m : int) (z : int) (j : {j : int | is_key m z j}) :
    {u : unit | Tally.look (put_all t y k l) (key m z j) = Bigint.add (if y = z && k = j then times m l else 0Z) (Tally.look t (key m z j))} =
  put_all_def t y k l; times_def m l; one_key m z j m z j;
  match l with [] -> () | n :: s -> all_put t y k s m z j; is_key_def m z j; if is_key n y k then begin one_key n y k m z j; Tally.added (put_all t y k s) (key n y k) (key m z j) end else is_key_def n y k
(* The number is one of the machine. *)
let[@def] fits (v : Bigint.t) : bool = Bigint.equal (Bigint.of_int (small v)) v
let[@def] put_one (t : Tally.tree) (s : settled) : Tally.tree =
  if Bigint.equal s.fate_ 4Z then (match s.year with None -> t | Some y -> if fits y && fits s.column_ then put_all t (small y) (small s.column_) s.homes else t) else t
let[@def] rec tallied (l : settled list) : Tally.tree = match l with [] -> Tally.Leaf | s :: r -> put_one (tallied r) s
let rec (is_tallied @ total) (l : settled list) (m : int) (z : int) (j : {j : int | is_key m z j}) : {u : unit | Tally.look (tallied l) (key m z j) = count m (Bigint.of_int z) (Bigint.of_int j) l} =
  tallied_def l; count_def m (Bigint.of_int z) (Bigint.of_int j) l; let k = key m z j in Tally.look_def Tally.Leaf k;
  match l with
  | [] -> ()
  | s :: r ->
    is_tallied r m z j; let t = tallied r in put_one_def t s; is_year_def s.year (Bigint.of_int z); is_key_def m z j; small_def (Bigint.of_int z); small_def (Bigint.of_int j); small_def s.column_; fits_def s.column_;
    (match s.year with None -> () | Some y -> small_def y; fits_def y; all_put t (small y) (small s.column_) s.homes m z j)

(* {1 The answer} *)

(* A count that has no number in the tree is counted by the definition. No accepted question has one. *)
let (quick_count @ total) (l : settled list) (t : {t : Tally.tree | t === tallied l}) (n : int) (year : Bigint.t) (k : Bigint.t) : {r : Bigint.t | r = count n year k l} =
  let y = small year in let j = small k in ghost_ (fits_def year; fits_def k);
  if fits year && fits k && is_key n y j then begin ghost_ (is_tallied l n y j); Tally.look t (key n y j) end else count n year k l
let rec (quick_kinds @ total) (l : settled list) (t : {t : Tally.tree | t === tallied l}) (n : int) (year : Bigint.t) (k : Bigint.t) (rest : Bigint.t option list) : {r : Bigint.t option list | r === kinds_out n year k l rest} =
  ghost_ (kinds_out_def n year k l rest); if Bigint.( < ) 7Z k then rest else let v = quick_count l t n year k in Some v :: quick_kinds l t n year (Bigint.add k 1Z) rest
[@@decreases if Bigint.( < ) 7Z k then 0Z else Bigint.sub 8Z k]
let rec (quick_years @ total) (l : settled list) (t : {t : Tally.tree | t === tallied l}) (n : int) (year : Bigint.t) (upto : Bigint.t) (rest : Bigint.t option list) : {r : Bigint.t option list | r === years_out n year upto l rest} =
  ghost_ (years_out_def n year upto l rest); if Bigint.( < ) upto year then rest else let later = quick_years l t n (Bigint.add year 1Z) upto rest in quick_kinds l t n year 0Z later
[@@decreases if Bigint.( < ) upto year then 0Z else Bigint.sub (Bigint.add upto 1Z) year]
let rec (kinds_total @ total) (l : settled list) (t : {t : Tally.tree | t === tallied l}) (n : int) (year : Bigint.t) (k : Bigint.t) : {r : Bigint.t | r = kinds_sum n year k l} =
  ghost_ (kinds_sum_def n year k l); if Bigint.( < ) 7Z k then 0Z else let v = quick_count l t n year k in Bigint.add v (kinds_total l t n year (Bigint.add k 1Z))
[@@decreases if Bigint.( < ) 7Z k then 0Z else Bigint.sub 8Z k]
let rec (years_total @ total) (l : settled list) (t : {t : Tally.tree | t === tallied l}) (n : int) (year : Bigint.t) (upto : Bigint.t) : {r : Bigint.t | r = years_sum n year upto l} =
  ghost_ (years_sum_def n year upto l); if Bigint.( < ) upto year then 0Z else let v = kinds_total l t n year 0Z in Bigint.add v (years_total l t n (Bigint.add year 1Z) upto)
[@@decreases if Bigint.( < ) upto year then 0Z else Bigint.sub (Bigint.add upto 1Z) year]
let rec (quick_areas @ total) (q : jobs) (r : Region_spec.region list) (l : settled list) (t : {t : Tally.tree | t === tallied l}) (rest : Bigint.t option list) : {a : Bigint.t option list | a === areas_out q r l rest} =
  ghost_ (areas_out_def q r l rest);
  match r with
  | [] -> rest
  | g :: s ->
    let later = quick_areas q s l t rest in let n = g.Region_spec.number in let total = years_total l t n q.from q.upto in
    Some (Bigint.of_int n) :: quick_years l t n q.from q.upto (Some total :: Some (low total q.enough) :: later)
let (quick_works @ total) (q : jobs) : {a : Bigint.t option list | a === works_answer q} =
  ghost_ (works_answer_def q);
  let r = Region_code.regions_of (lines_of q.areas) in let l = quick_settle_all q (Site_code.held_of r) (ghost_ r) (ghost_ ()) q.works in
  Some (many r) :: quick_areas q r l (tallied l) [ Some (with_fate 0Z l); Some (with_fate 1Z l); Some (with_fate 2Z l); Some (with_fate 3Z l); Some (with_fate 4Z l); Some (unplaced q.works) ]
