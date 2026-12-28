(* Small examples of drought, onset and seasons, proved in numbers. Here too the code runs the definition. *)
open Values
open Tools
open Report_spec

(* {1 Drought}  Of four years one has 2 moderate and 2 severe weeks, one 3 moderate weeks and a mild one,
   one a week without a class, and one no labels. *)

let first : int iarray = [: 2; 3; 3; 2 :]
let second : int iarray = [: 2; 2; 2; 1 :]
let third : int iarray = [: 3; -1 :]
let fourth : int iarray = [: :]
let labels : int iarray iarray = [: first; second; third; fourth :]

let (classes @ total) (l : int iarray) (i : {i : int | 0 <= i && i < Iarray.length l}) :
    {u : unit | (match Vox_iarray.at l i with Some v -> v = item l i | None -> false) && is_class i (item l i) = (0 <= item l i && item l i <= 3)} =
  Vox_iarray.at_get l i; item_def l i; is_class_def i (item l i); between_def 0 3 (item l i)

let (first_year @ total) () : {u : unit | known_year labels 0 && weeks_of labels 2 0 = 2 && weeks_of labels 3 0 = 2} =
  Vox_iarray.at_get labels 0; known_year_def labels 0; weeks_of_def labels 2 0; weeks_of_def labels 3 0;
  let l = first in item_def l 0; item_def l 1; item_def l 2; item_def l 3; classes l 0; classes l 1; classes l 2; classes l 3;
  Fill.every_def is_class l 0 4; Fill.every_def is_class l 1 4; Fill.every_def is_class l 2 4; Fill.every_def is_class l 3 4; Fill.every_def is_class l 4 4;
  Mode.votes_def l 2 4; Mode.votes_def l 2 3; Mode.votes_def l 2 2; Mode.votes_def l 2 1; Mode.votes_def l 2 0;
  Mode.votes_def l 3 4; Mode.votes_def l 3 3; Mode.votes_def l 3 2; Mode.votes_def l 3 1; Mode.votes_def l 3 0

let (second_year @ total) () : {u : unit | known_year labels 1 && weeks_of labels 2 1 = 3 && weeks_of labels 3 1 = 0} =
  Vox_iarray.at_get labels 1; known_year_def labels 1; weeks_of_def labels 2 1; weeks_of_def labels 3 1;
  let l = second in item_def l 0; item_def l 1; item_def l 2; item_def l 3; classes l 0; classes l 1; classes l 2; classes l 3;
  Fill.every_def is_class l 0 4; Fill.every_def is_class l 1 4; Fill.every_def is_class l 2 4; Fill.every_def is_class l 3 4; Fill.every_def is_class l 4 4;
  Mode.votes_def l 2 4; Mode.votes_def l 2 3; Mode.votes_def l 2 2; Mode.votes_def l 2 1; Mode.votes_def l 2 0;
  Mode.votes_def l 3 4; Mode.votes_def l 3 3; Mode.votes_def l 3 2; Mode.votes_def l 3 1; Mode.votes_def l 3 0

let (unknown_years @ total) () : {u : unit | not (known_year labels 2) && not (known_year labels 3)} =
  Vox_iarray.at_get labels 2; Vox_iarray.at_get labels 3; known_year_def labels 2; known_year_def labels 3;
  let l = third in item_def l 0; item_def l 1; classes l 0; classes l 1; Fill.every_def is_class l 0 2; Fill.every_def is_class l 1 2;
  item_def fourth 0

let (years @ total) () : {u : unit | how_many (known_year labels) 4 = 2 && how_many ((dry_year labels) 3) 4 = 2 && how_many ((dry_year labels) 4) 4 = 1 && how_many ((dry_year labels) 5) 4 = 0} =
  first_year (); second_year (); unknown_years ();
  let known = known_year labels in let three = (dry_year labels) 3 in let four = (dry_year labels) 4 in let five = (dry_year labels) 5 in
  dry_year_def labels 5 0; dry_year_def labels 5 1; dry_year_def labels 5 2; dry_year_def labels 5 3;
  how_many_def five 4; how_many_def five 3; how_many_def five 2; how_many_def five 1; how_many_def five 0;
  dry_year_def labels 3 0; dry_year_def labels 3 1; dry_year_def labels 3 2; dry_year_def labels 3 3;
  dry_year_def labels 4 0; dry_year_def labels 4 1; dry_year_def labels 4 2; dry_year_def labels 4 3;
  how_many_def known 4; how_many_def known 3; how_many_def known 2; how_many_def known 1; how_many_def known 0;
  how_many_def three 4; how_many_def three 3; how_many_def three 2; how_many_def three 1; how_many_def three 0;
  how_many_def four 4; how_many_def four 3; how_many_def four 2; how_many_def four 1; how_many_def four 0

(* With at least 4 weeks there is one drought year, and of the two unknown years one could be the second. With at
   least 3 there are two, which is as many as count. *)
let (category @ total) () : {u : unit | drought_category labels 4 2 4 0 = 1 && drought_category labels 4 2 4 1 = missing && drought_category labels 4 2 5 0 = 0
    && drought_category labels 4 2 3 1 = 2 && drought_category labels 4 3 4 0 = missing && up_to_two 1 = 1 && up_to_two 2 = 2 && up_to_two 3 = 2} =
  years (); up_to_two_def 0; up_to_two_def 1; up_to_two_def 2; up_to_two_def 3;
  up_to_two_def 4; drought_category_def labels 4 2 4 0; drought_category_def labels 4 2 4 1; drought_category_def labels 4 2 5 0; drought_category_def labels 4 2 3 1; drought_category_def labels 4 3 4 0

let (best_of_four @ total) (score : (int -> int) @ total) (a : {a : int | a = score 0 && 0 <= a && a <= 53}) (b : {b : int | b = score 1 && 0 <= b && b <= 53})
    (none : {u : unit | score 2 < 0 && score 3 < 0}) : {u : unit | largest spells score 4 = (if a < b then b else a)} =
  let rule = { Best.largest = true; tie = Best.First; range = spells } in
  largest_def spells score 4; Best.best_def rule score score 4; Best.best_def rule score score 3; Best.best_def rule score score 2; Best.best_def rule score score 1; Best.best_def rule score score 0;
  present_def spells (score 0); present_def spells (score 1); present_def spells (score 2); present_def spells (score 3); Best.better_def rule score score 1 0

(* 3 moderate weeks in one year and 2 severe ones in another, but no year has more than 4 of both. *)
let (weeks @ total) () : {u : unit | drought_weeks labels 4 2 0 = 5 && drought_weeks labels 4 2 1 = 4 && drought_weeks labels 4 3 0 = missing} =
  years (); first_year (); second_year (); unknown_years ();
  moderate_def labels 0; moderate_def labels 1; moderate_def labels 2; moderate_def labels 3;
  severe_def labels 0; severe_def labels 1; severe_def labels 2; severe_def labels 3;
  dry_weeks_def labels 0; dry_weeks_def labels 1; dry_weeks_def labels 2; dry_weeks_def labels 3;
  best_of_four (moderate labels) 2 3 (); best_of_four (severe labels) 2 0 (); best_of_four (dry_weeks labels) 4 3 ();
  drought_weeks_def labels 4 2 0; drought_weeks_def labels 4 2 1; drought_weeks_def labels 4 3 0

(* One week is enough for a year. A 4 or a -1 in any week makes it unknown. *)
let good_week : int iarray = [: 0 :]
let high_first : int iarray = [: 4; 3 :]
let high_last : int iarray = [: 3; 4 :]
let low_first : int iarray = [: -1; 0 :]
let single_years : int iarray iarray = [: good_week; high_first; high_last; low_first :]

let (known_years @ total) () : {u : unit | known_year single_years 0 && not (known_year single_years 1) && not (known_year single_years 2) && not (known_year single_years 3)} =
  let y = single_years in
  Vox_iarray.at_get y 0; Vox_iarray.at_get y 1; Vox_iarray.at_get y 2; Vox_iarray.at_get y 3; known_year_def y 0; known_year_def y 1; known_year_def y 2; known_year_def y 3;
  item_def good_week 0; item_def high_first 0; item_def high_first 1; item_def high_last 0; item_def high_last 1; item_def low_first 0;
  classes good_week 0; classes high_first 0; classes high_last 0; classes high_last 1; classes low_first 0;
  Fill.every_def is_class good_week 0 1; Fill.every_def is_class good_week 1 1; Fill.every_def is_class high_first 0 2; Fill.every_def is_class low_first 0 2;
  Fill.every_def is_class high_last 0 2; Fill.every_def is_class high_last 1 2

(* {1 Onset}  24 June, none, 31 May: the days 175 and 151. *)

let onset : int iarray = [: 624; -1_000_000_000_000; 531 :]

let (days_of_onset @ total) () : {u : unit | day_number onset 0 = 175 && day_number onset 1 = 0 && day_number onset 2 = 151} =
  let _none : {m : int | m = missing && m = -1_000_000_000_000} = missing in
  item_def onset 0; item_def onset 1; item_def onset 2; day_number_def onset 0; day_number_def onset 1; day_number_def onset 2;
  month_of_def 624; day_of_def 624; month_of_def 531; day_of_def 531;
  before_def 6; before_def 5; before_def 4; before_def 3; before_def 2; before_def 1; days_in_def 1; days_in_def 2; days_in_def 3; days_in_def 4; days_in_def 5

let (onsets @ total) () : {u : unit | onset_range onset 3 2 = 24 && onset_at false onset 3 2 = 531 && onset_at true onset 3 2 = 624 && onset_range onset 3 3 = missing && onset_at true onset 3 3 = missing && onset_at false onset 3 3 = missing} =
  days_of_onset (); item_def onset 0; item_def onset 1; item_def onset 2;
  let r = { low = 1; high = 365 } in let score = day_number onset in
  present_def r 175; present_def r 0; present_def r 151;
  let (best @ total) (last : bool) : {u : unit | onset_year last onset 3 = (if last then 0 else 2)} =
    let rule = { Best.largest = last; tie = Best.First; range = r } in
    onset_year_def last onset 3; Best.best_def rule score score 3; Best.best_def rule score score 2; Best.best_def rule score score 1; Best.best_def rule score score 0; Best.better_def rule score score 2 0 in
  best true; best false;
  known_def days onset 0; known_def days onset 1; known_def days onset 2; present_def days 624; present_def days missing; present_def days 531;
  onset_present_def onset 3; Means.count_def days onset 0 3; Means.count_def days onset 0 2; Means.count_def days onset 0 1; Means.count_def days onset 0 0;
  onset_range_def onset 3 2; onset_range_def onset 3 3; onset_at_def false onset 3 2; onset_at_def true onset 3 2; onset_at_def true onset 3 3; onset_at_def false onset 3 3

(* {1 Seasons}  A season may stay or rise, but not fall, and is one of the years. *)

let falls : int iarray = [: 1; 2; 1; 2; 3 :]
let (seasons @ total) () : {u : unit | ((season_entry 2) falls) 0 1 && ((season_entry 2) falls) 1 2 && not (((season_entry 2) falls) 2 1) && not (((season_entry 2) falls) 4 3)} =
  item_def falls 0; item_def falls 1; item_def falls 3; between_def 1 2 1; between_def 1 2 2; between_def 1 2 3;
  season_entry_def 2 falls 0 1; season_entry_def 2 falls 1 2; season_entry_def 2 falls 2 1; season_entry_def 2 falls 4 3
