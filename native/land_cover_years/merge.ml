(* Part A as it runs, and the same said a second time. *)
open Values
open Merge_spec

let (maps_check @ total) (m : maps) : {u : bool | u = maps_good m} =
  ghost_ (maps_good_def m);
  let ok (v : int) (low : int) (high : int) : {u : bool | u = (v = -1 || v = 0 || (low <= v && v <= high))} = v = -1 || v = 0 || (low <= v && v <= high) in
  ok m.built 1 1 && ok m.water 2 4 && ok m.bare 7 7 && ok m.plant 5 6 && -1 <= m.usual && m.usual <= 8

let (crop_check @ total) (crop : int) : {u : bool | u = crop_good crop} =
  ghost_ (crop_good_def crop); crop = -1 || (8 <= crop && crop <= 11)

(* What comes from the map of plants, when no other map has a class. *)
let (planted @ total) (plant : int) (crop : int) (usual : int) :
    {c : int | c = (if plant = 5 then (if crop = -1 then 0 else if crop = 8 && usual = 5 then 12 else crop) else if 0 < plant then plant else 0)} =
  if plant = 5 then (if crop = -1 then 0 else if crop = 8 && usual = 5 then 12 else crop) else if 0 < plant then plant else 0

let (class_of @ total) (m : {m : maps | maps_good m}) (crop : {c : int | crop_good c}) : {c : int | c = merged m crop} =
  ghost_ (merged_def m crop; first_above_def m; maps_good_def m; crop_good_def crop);
  if m.built <> 0 then (if m.built = 1 then 1 else 0)
  else if 0 < m.water then m.water
  else if 0 < m.bare then m.bare
  else planted m.plant crop m.usual

let (run @ total) (m : maps) (crop : int) : {o : int option | o === merge m crop} =
  ghost_ (merge_def m crop);
  if maps_check m && crop_check crop then Some (class_of m crop) else None

let (run_extended @ total) (year : int) (of_2017 : maps) (own : maps) (crop : int) : {o : int option | o === extended year of_2017 own crop} =
  ghost_ (extended_def year of_2017 own crop); if year < 2017 then run of_2017 crop else run own crop

let (run_old @ total) (last : int iarray) (crop : int) : {o : int option | o === old_variant last crop} =
  ghost_ (old_variant_def last crop; three_good_def last);
  let ok (i : int) : {u : bool | u = (0 <= item last i && item last i <= 12)} = let v = get last i in 0 <= v && v <= 12 in
  if Iarray.length last = 3 && ok 0 && ok 1 && ok 2 && crop_check crop then begin
    let c = Mode.mode_of last ascending 0 in
    Some (if c <> 5 then c else if crop = -1 then 0 else crop)
  end else None

(* {1 The second wording}  Every accepted input is one of these lines, and what is not accepted has a value
   that is none of those allowed. *)

let[@def] value_good (m : maps) (crop : int) =
  (match m.built with -1 | 0 | 1 -> true | _ -> false) && (match m.water with -1 | 0 | 2 | 3 | 4 -> true | _ -> false)
  && (match m.bare with -1 | 0 | 7 -> true | _ -> false) && (match m.plant with -1 | 0 | 5 | 6 -> true | _ -> false)
  && (match m.usual with -1 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 -> true | _ -> false) && (match crop with -1 | 8 | 9 | 10 | 11 -> true | _ -> false)

let[@def] merge_says (m : maps) (crop : int) (c : int) =
  match m.built, m.water, m.bare, m.plant with
  | -1, _, _, _ -> c = 0
  | 1, _, _, _ -> c = 1
  | _, 2, _, _ -> c = 2
  | _, 3, _, _ -> c = 3
  | _, 4, _, _ -> c = 4
  | _, _, 7, _ -> c = 7
  | _, _, _, 6 -> c = 6
  | _, _, _, 5 -> (match crop with
    | -1 -> c = 0
    | 8 -> if m.usual = 5 then c = 12 else c = 8
    | 9 -> c = 9 | 10 -> c = 10 | _ -> c = 11)
  | _ -> c = 0

let (merge_told @ total) (m : maps) (crop : int) (o : {o : int option | o === merge m crop}) :
    {u : unit | match o with Some c -> value_good m crop && merge_says m crop c | None -> not (value_good m crop)} =
  merge_def m crop; maps_good_def m; crop_good_def crop; value_good_def m crop; merged_def m crop; first_above_def m;
  match o with Some c -> merge_says_def m crop c | None -> ()

(* For 2016 and before, all but the crop class is of 2017, and what the maps of the year itself hold does not
   matter. From 2017 on it is the other way round. *)
let (extended_told @ total) (year : int) (of_2017 : maps) (own : maps) (crop : int) (o : {o : int option | o === extended year of_2017 own crop}) :
    {u : unit | match o with
      | Some c -> if year <= 2016 then value_good of_2017 crop && merge_says of_2017 crop c else value_good own crop && merge_says own crop c
      | None -> if year <= 2016 then not (value_good of_2017 crop) else not (value_good own crop)} =
  extended_def year of_2017 own crop; merge_told of_2017 crop (merge of_2017 crop); merge_told own crop (merge own crop)

(* Three classes that the old variant accepts. *)
let[@def] three_fine (last : int iarray) (crop : int) =
  let ok (v : int) = 0 <= v && v < 13 in
  Iarray.length last = 3 && ok (item last 0) && ok (item last 1) && ok (item last 2) && (match crop with -1 | 8 | 9 | 10 | 11 -> true | _ -> false)

let[@def] three_say (a : int) (b : int) (c : int) (crop : int) (o : int) =
  let usual = if a = b || a = c then a else if b = c then b else if a < b && a < c then a else if b < c then b else c in
  if usual = 5 then (if crop = -1 then o = 0 else o = crop) else o = usual

let (votes_3 @ total) (last : {l : int iarray | Iarray.length l = 3}) (k : int) :
    {u : unit | Mode.votes last k 3 = (if item last 0 = k then 1 else 0) + (if item last 1 = k then 1 else 0) + (if item last 2 = k then 1 else 0)} =
  Mode.votes_def last k 3; Mode.votes_def last k 2; Mode.votes_def last k 1; Mode.votes_def last k 0

let (old_told @ total) (last : int iarray) (crop : int) (o : {o : int option | o === old_variant last crop}) :
    {u : unit |
      let a = item last 0 in let b = item last 1 in let c = item last 2 in
      match o with Some v -> three_fine last crop && three_say a b c crop v | None -> not (three_fine last crop)} =
  three_fine_def last crop; old_variant_def last crop; three_good_def last; crop_good_def crop;
  match o with
  | None -> ()
  | Some v ->
    let a = item last 0 in let b = item last 1 in let c = item last 2 in
    let w = Mode.winner last ascending 13 in
    three_say_def a b c crop v; Mode.mode_def last ascending 0; place_of 0;
    let k (k : {k : int | 0 <= k && k <= 12}) : {u : unit | item ascending k = k
        && Mode.votes_for last ascending k = (if a = k then 1 else 0) + (if b = k then 1 else 0) + (if c = k then 1 else 0)} =
      place_of k; Mode.votes_for_def last ascending k; votes_3 last k in
    k a; k b; k c;
    Mode.winner_range last ascending 13;
    Mode.most_frequent last ascending 0 a; Mode.most_frequent last ascending 0 b; Mode.most_frequent last ascending 0 c; k w
