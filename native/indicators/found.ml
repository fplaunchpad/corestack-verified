(* When enough years are there, the figures of onset and drought are real ones: the best year exists, and
   its score is the largest or smallest of all years. *)
open Values
open Tools
open Report_spec
open Bounds

type year = {y : int | 0 <= y && y < 100}

(* {1 Onset} *)

let (day_range @ total) (v : {v : int | is_day v}) : {u : unit | 1 <= before (month_of v) + day_of v && before (month_of v) + day_of v <= 365} =
  is_day_def v; let m = month_of v in between_def 3 12 m; between_def 1 (days_in m) (day_of v);
  before_def 12; before_def 11; before_def 10; before_def 9; before_def 8; before_def 7; before_def 6; before_def 5; before_def 4; before_def 3; before_def 2; before_def 1;
  days_in_def 12; days_in_def 11; days_in_def 10; days_in_def 9; days_in_def 8; days_in_def 7; days_in_def 6; days_in_def 5; days_in_def 4; days_in_def 3; days_in_def 2; days_in_def 1;
  if m = 3 || m = 4 || m = 5 || m = 6 || m = 7 || m = 8 || m = 9 || m = 10 || m = 11 then () else ()

(* A place with a present value. *)
let rec (some_known @ total) (r : range) (a : int iarray) (n : {n : years | 0 < Means.count r a 0 n}) : {y : int | 0 <= y && y < n && known r a y} =
  ghost_ (Means.count_def r a 0 n);
  if n = 0 then 0 else if known r a (n - 1) then n - 1 else some_known r a (n - 1)
[@@decreases let n : int = n in n]

(* The day number is from 1 to 365 for a year with an onset, and 0 for any other. *)
let (day_of_year @ total) (i : {i : input | valid i}) (y : {y : int | 0 <= y && y < i.n}) :
    {u : unit | if known days i.onset y then 1 <= day_number i.onset y && day_number i.onset y <= 365 else day_number i.onset y = 0} =
  onset_or_missing i y; valid_def i; let a = i.onset in day_number_def a y;
  Fill.every_at onset_entry a y 0 i.n; let v = Iarray.Refined.get a y in onset_entry_def y v; item_def a y;
  if v = missing then () else day_range v

(* The years of the first and the last onset have one, and no onset of the watershed is before or after. *)
let (first_and_last @ total) (i : {i : input | valid i && 0 < onset_present i.onset i.n}) (y : {y : int | 0 <= y && y < i.n && known days i.onset y}) :
    {u : unit | let a = i.onset in let first : int = onset_year false a i.n in let last : int = onset_year true a i.n in
      0 <= first && first < i.n && known days a first && 0 <= last && last < i.n && known days a last
      && day_number a first <= day_number a y && day_number a y <= day_number a last} =
  valid_def i; between_def 1 100 i.n; let a = i.onset in
  let score = day_number a in
  onset_year_def false a i.n; onset_year_def true a i.n; day_of_year i y;
  let r = { low = 1; high = 365 } in present_def r (score y);
  let small = { Best.largest = false; tie = Best.First; range = r } in let large = { Best.largest = true; tie = Best.First; range = r } in
  Best.none_better small score score i.n y; Best.none_better large score score i.n y;
  Best.best_range small score score i.n; Best.best_range large score score i.n;
  let first = Best.best small score score i.n in let last = Best.best large score score i.n in
  Best.best_means small score score i.n y first; Best.best_means large score score i.n y last;
  day_of_year i first; day_of_year i last; present_def r (score first); present_def r (score last)

(* {1 Drought} *)

(* A known year has from 0 to 53 moderate and severe weeks, together too. *)
let (weeks_range @ total) (i : {i : input | valid i}) (y : {y : int | 0 <= y && y < i.n && known_year i.labels y}) :
    {u : unit | 0 <= weeks_of i.labels 2 y && weeks_of i.labels 2 y <= 53 && 0 <= weeks_of i.labels 3 y && weeks_of i.labels 3 y <= 53
      && weeks_of i.labels 2 y + weeks_of i.labels 3 y <= 53} =
  valid_def i; known_year_def i.labels y; weeks_of_def i.labels 2 y; weeks_of_def i.labels 3 y;
  Fill.every_at label_entry i.labels y 0 i.n; Vox_iarray.at_get i.labels y;
  let l = Iarray.Refined.get i.labels y in label_entry_def y l;
  Mode.votes_range l 2 (Iarray.length l); Mode.votes_range l 3 (Iarray.length l); Mode.apart l 2 3 (Iarray.length l)

(* When some year has a score in the range, the largest is one of the scores and none is larger. *)
let (largest_is @ total) (r : range) (score : (int -> int) @ total) (n : years) (y : {y : int | 0 <= y && y < n && present r (score y)}) :
    {u : unit | present r (largest r score n) && score y <= largest r score n} =
  let rule = { Best.largest = true; tie = Best.First; range = r } in
  largest_def r score n; Best.none_better rule score score n y; Best.best_range rule score score n;
  Best.best_means rule score score n y (Best.best rule score score n)

let (most_weeks @ total) (i : {i : input | valid i}) (y : {y : int | 0 <= y && y < i.n && known_year i.labels y}) :
    {u : unit | let l = i.labels in
      weeks_of l 2 y <= largest spells (moderate l) i.n && largest spells (moderate l) i.n <= 53
      && weeks_of l 3 y <= largest spells (severe l) i.n && largest spells (severe l) i.n <= 53
      && weeks_of l 2 y + weeks_of l 3 y <= largest spells (dry_weeks l) i.n && largest spells (dry_weeks l) i.n <= 53} =
  valid_def i; between_def 1 100 i.n; let l = i.labels in weeks_range i y;
  let m = moderate l in let s = severe l in let both = dry_weeks l in
  moderate_def l y; severe_def l y; dry_weeks_def l y; present_def spells (m y); present_def spells (s y); present_def spells (both y);
  largest_is spells m i.n y; largest_is spells s i.n y; largest_is spells both i.n y;
  present_def spells (largest spells m i.n); present_def spells (largest spells s i.n); present_def spells (largest spells both i.n)
