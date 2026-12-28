(* The worked examples 17 to 28 of the rule, proved for parts A and B. *)
open Years_spec
open Merge_spec
open Three_spec
module P = Plain_three

(* {1 Part A} *)

(* The six maps in the order of the rule. *)
let (merged_is @ total) (built : int) (water : int) (bare : int) (plant : int) (crop : int) (usual : int)
    (c : {c : int | let m = { built; water; bare; plant; usual } in Merge.value_good m crop && Merge.merge_says m crop c}) :
    {u : unit | merge { built; water; bare; plant; usual } crop === Some c} =
  let m = { built; water; bare; plant; usual } in
  Merge.merge_told m crop (merge m crop); merge_def m crop;
  match merge m crop with None -> () | Some d -> Merge.merge_says_def m crop c; Merge.merge_says_def m crop d; Merge.value_good_def m crop

let (values @ total) (built : int) (water : int) (bare : int) (plant : int) (crop : int) (usual : int) (c : int) : {u : unit | let m = { built; water; bare; plant; usual } in
    Merge.value_good m crop = ((built = -1 || built = 0 || built = 1) && (water = -1 || water = 0 || (2 <= water && water <= 4)) && (bare = -1 || bare = 0 || bare = 7)
      && (plant = -1 || plant = 0 || plant = 5 || plant = 6) && (-1 <= usual && usual <= 8) && (crop = -1 || (8 <= crop && crop <= 11)))} =
  Merge.value_good_def { built; water; bare; plant; usual } crop

let (says @ total) (built : int) (water : int) (bare : int) (plant : int) (crop : int) (usual : int) (c : int) : {u : unit | let m = { built; water; bare; plant; usual } in
    Merge.merge_says m crop c = (match built, water, bare, plant with
      | -1, _, _, _ -> c = 0 | 1, _, _, _ -> c = 1 | _, 2, _, _ -> c = 2 | _, 3, _, _ -> c = 3 | _, 4, _, _ -> c = 4 | _, _, 7, _ -> c = 7 | _, _, _, 6 -> c = 6
      | _, _, _, 5 -> if crop = -1 then c = 0 else if crop = 8 then (if usual = 5 then c = 12 else c = 8) else if crop = 9 then c = 9 else if crop = 10 then c = 10 else c = 11
      | _ -> c = 0)} =
  Merge.merge_says_def { built; water; bare; plant; usual } crop c

let (ex_17 @ total) () : {u : unit | merge { built = 1; water = 3; bare = 7; plant = 5; usual = 4 } 10 === Some 1
    && merge { built = 0; water = 3; bare = 7; plant = 5; usual = 4 } 10 === Some 3
    && merge { built = 0; water = 0; bare = 7; plant = 5; usual = 4 } 10 === Some 7
    && merge { built = 0; water = 0; bare = 0; plant = 6; usual = 5 } 10 === Some 6} =
  values 1 3 7 5 10 4 1; says 1 3 7 5 10 4 1; merged_is 1 3 7 5 10 4 1;
  values 0 3 7 5 10 4 3; says 0 3 7 5 10 4 3; merged_is 0 3 7 5 10 4 3;
  values 0 0 7 5 10 4 7; says 0 0 7 5 10 4 7; merged_is 0 0 7 5 10 4 7;
  values 0 0 0 6 10 5 6; says 0 0 0 6 10 5 6; merged_is 0 0 0 6 10 5 6

let (ex_18 @ total) () : {u : unit | merge { built = 0; water = 0; bare = 0; plant = 5; usual = 5 } 10 === Some 10
    && merge { built = 0; water = 0; bare = 0; plant = 5; usual = 5 } 8 === Some 12
    && merge { built = 0; water = 0; bare = 0; plant = 5; usual = -1 } 8 === Some 8
    && merge { built = 0; water = 0; bare = 0; plant = 5; usual = 5 } (-1) === Some 0} =
  values 0 0 0 5 10 5 10; says 0 0 0 5 10 5 10; merged_is 0 0 0 5 10 5 10;
  values 0 0 0 5 8 5 12; says 0 0 0 5 8 5 12; merged_is 0 0 0 5 8 5 12;
  values 0 0 0 5 8 (-1) 8; says 0 0 0 5 8 (-1) 8; merged_is 0 0 0 5 8 (-1) 8;
  values 0 0 0 5 (-1) 5 0; says 0 0 0 5 (-1) 5 0; merged_is 0 0 0 5 (-1) 5 0

let (ex_19 @ total) () : {u : unit | merge { built = 0; water = -1; bare = -1; plant = 5; usual = 4 } 8 === Some 8
    && merge { built = 0; water = 0; bare = 0; plant = -1; usual = 4 } 8 === Some 0
    && merge { built = -1; water = 3; bare = 7; plant = 5; usual = 4 } 8 === Some 0} =
  values 0 (-1) (-1) 5 8 4 8; says 0 (-1) (-1) 5 8 4 8; merged_is 0 (-1) (-1) 5 8 4 8;
  values 0 0 0 (-1) 8 4 0; says 0 0 0 (-1) 8 4 0; merged_is 0 0 0 (-1) 8 4 0;
  values (-1) 3 7 5 8 4 0; says (-1) 3 7 5 8 4 0; merged_is (-1) 3 7 5 8 4 0

(* The maps of 2017 are used up to 2016, and the crop class is the one of the year. *)
let (years_before @ total) () : {u : unit |
    let of_2017 = { built = 0; water = 0; bare = 0; plant = 5; usual = 4 } in let own = { built = 1; water = 0; bare = 0; plant = 6; usual = 5 } in
    let wrong = { built = 9; water = 9; bare = 9; plant = 9; usual = 9 } in
    extended 2016 of_2017 own 10 === Some 10 && extended 2017 of_2017 own 10 === Some 1
    && extended 2010 of_2017 wrong 10 === Some 10 && extended 2017 of_2017 wrong 10 === None && extended 2016 wrong own 10 === None && extended 2017 wrong own 10 === Some 1} =
  let of_2017 = { built = 0; water = 0; bare = 0; plant = 5; usual = 4 } in let own = { built = 1; water = 0; bare = 0; plant = 6; usual = 5 } in
  let wrong = { built = 9; water = 9; bare = 9; plant = 9; usual = 9 } in
  extended_def 2016 of_2017 own 10; extended_def 2017 of_2017 own 10; extended_def 2010 of_2017 wrong 10; extended_def 2017 of_2017 wrong 10;
  extended_def 2016 wrong own 10; extended_def 2017 wrong own 10; merge_def of_2017 10; merge_def own 10; merge_def wrong 10;
  maps_good_def of_2017; maps_good_def own; maps_good_def wrong; crop_good_def 10;
  merged_def of_2017 10; first_above_def of_2017; merged_def own 10; first_above_def own

let last_a : int iarray = [: 9; 9; 8 :]
let last_b : int iarray = [: 10; 8; 9 :]
let last_c : int iarray = [: 5; 5; 8 :]
let last_d : int iarray = [: 0; 0; 8 :]
let last_e : int iarray = [: 0; 8; 9 :]

let (old_is @ total) (last : int iarray) (crop : int) (v : {v : int | Iarray.length last = 3 && 0 <= Values.item last 0 && Values.item last 0 < 13 && 0 <= Values.item last 1 && Values.item last 1 < 13
      && 0 <= Values.item last 2 && Values.item last 2 < 13 && (crop = -1 || (7 < crop && crop < 12)) && Merge.three_say (Values.item last 0) (Values.item last 1) (Values.item last 2) crop v}) :
    {u : unit | old_variant last crop === Some v} =
  let a = Values.item last 0 in let b = Values.item last 1 in let c = Values.item last 2 in
  Merge.old_told last crop (old_variant last crop);
  Merge.three_fine_def last crop;
  match old_variant last crop with None -> () | Some w -> Merge.three_say_def a b c crop v; Merge.three_say_def a b c crop w

let (ex_20 @ total) () : {u : unit | old_variant last_a (-1) === Some 9 && old_variant last_b (-1) === Some 8 && old_variant last_c 11 === Some 11 && old_variant last_c (-1) === Some 0
    && old_variant last_d (-1) === Some 0 && old_variant last_e (-1) === Some 0} =
  Values.item_def last_a 0; Values.item_def last_a 1; Values.item_def last_a 2; Values.item_def last_b 0; Values.item_def last_b 1; Values.item_def last_b 2;
  Values.item_def last_c 0; Values.item_def last_c 1; Values.item_def last_c 2;
  Merge.three_say_def 9 9 8 (-1) 9; Merge.three_say_def 10 8 9 (-1) 8; Merge.three_say_def 5 5 8 11 11; Merge.three_say_def 5 5 8 (-1) 0;
  Values.item_def last_d 0; Values.item_def last_d 1; Values.item_def last_d 2; Values.item_def last_e 0; Values.item_def last_e 1; Values.item_def last_e 2;
  Merge.three_say_def 0 0 8 (-1) 0; Merge.three_say_def 0 8 9 (-1) 0; old_is last_d (-1) 0; old_is last_e (-1) 0;
  old_is last_a (-1) 9; old_is last_b (-1) 8; old_is last_c 11 11; old_is last_c (-1) 0

(* {1 Part B} *)

(* A list with [v] in front of [m]. *)
let (front @ total) (v : int) (m : int list) : {u : unit | let l = v :: m in
    Plain.nth l 0 = v && Plain.nth l 1 = Plain.nth m 0 && Plain.nth l 2 = Plain.nth m 1 && Plain.nth l 3 = Plain.nth m 2 && Plain.nth l 4 = Plain.nth m 3
    && Plain.nth l 5 = Plain.nth m 4 && Plain.nth l 6 = Plain.nth m 5 && size l = (if 40 <= size m then 41 else size m + 1)
    && classes_3_good l = (P.good_class_3 v && classes_3_good m) && Corrected.crops_good l = (Plain.good_crop v && Corrected.crops_good m)} =
  classes_3_good_def (v :: m); is_class_def v; P.good_class_3_def v; Edges.front v m

let (empty @ total) () : {u : unit | size [] = 0 && classes_3_good [] && Corrected.crops_good []} = Edges.empty (); classes_3_good_def []

(* A visit to a year that is not odd. *)
let (calm @ total) (g : args) (all : bool) (l : {l : int list | size l <= 40}) (crop : int list) (n : {n : Three_laws.years | n = size l})
    (t : {t : int | not (P.is_odd g (Plain.group (Plain.nth l (t - 2))) (Plain.group (Plain.nth l (t - 1))) (Plain.group (Plain.nth l t)))}) :
    {u : unit | P.all_after g all l crop n t 1 === l} =
  Three_laws.after_at g all l crop n t 1 1;
  Three_laws.same_list l (P.all_after g all l crop n t 1) (fun u -> Three_laws.after_at g all l crop n t 1 u; P.after_def g all l crop n t u; Agree.nth_is l u)

(* The answer, when the second wording gives [o]. *)
let (given @ total) (g : {g : args | args_good g}) (h : {h : history | history_3_good h}) (o : {o : int list | P.version_3_says g h.y h.crop (size h.y) === o}) :
    {u : unit | answer_3 g h === Some o} =
  answer_3_def g h; Three_laws.whole g h

(* 21. Gaps only. *)
let (ex_21_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [8; 0; 6; 8; 8]; crop = [9; 10; 11; 8; 9] } === Some [8; 6; 6; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [8; 0; 6; 8; 8] in let crop = [9; 10; 11; 8; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 0; P.good_class_3_def 6; P.good_class_3_def 8; P.is_odd_def g 6 6 8; P.is_odd_def g 6 8 8;
  P.is_odd_def g 8 6 6; front 8 []; front 8 [8]; front 6 [8; 8]; front 0 [6; 8; 8]; front 8 [0; 6; 8; 8];
  front 9 []; front 8 [9]; front 11 [8; 9]; front 10 [11; 8; 9]; front 9 [10; 11; 8; 9]; P.gap_filled_def y 5 1;
  P.gaps_filled_def y 5 1; P.gap_filled_def y 5 2; P.gaps_filled_def y 5 2; P.gap_filled_def y 5 3; P.gaps_filled_def y 5 3; P.gap_filled_def y 5 4;
  P.gaps_filled_def y 5 4; P.gap_filled_def y 5 5; P.gaps_filled_def y 5 5; P.gaps_filled_def y 5 6; front 8 []; front 8 [8];
  front 6 [8; 8]; front 6 [6; 8; 8]; front 8 [6; 6; 8; 8]; P.how_many_def g [8; 6; 6; 8; 8] 5 2; P.how_many_def g [8; 6; 6; 8; 8] 5 3; P.how_many_def g [8; 6; 6; 8; 8] 5 4;
  P.how_many_def g [8; 6; 6; 8; 8] 5 5; P.corrected_3_def g [8; 6; 6; 8; 8] crop 5; P.first_says_def [8; 6; 6; 8; 8] crop; P.version_3_says_def g y crop 5;
  history_3_good_def { y; crop }; given g { y; crop } [8; 6; 6; 8; 8]

let (ex_21_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [8; 6; 0; 8; 8]; crop = [9; 10; 11; 8; 9] } === Some [8; 6; 6; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [8; 6; 0; 8; 8] in let crop = [9; 10; 11; 8; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 0; P.good_class_3_def 6; P.good_class_3_def 8; P.is_odd_def g 6 6 8; P.is_odd_def g 6 8 8;
  P.is_odd_def g 8 6 6; front 8 []; front 8 [8]; front 0 [8; 8]; front 6 [0; 8; 8]; front 8 [6; 0; 8; 8];
  front 9 []; front 8 [9]; front 11 [8; 9]; front 10 [11; 8; 9]; front 9 [10; 11; 8; 9]; P.gap_filled_def y 5 1;
  P.gaps_filled_def y 5 1; P.gap_filled_def y 5 2; P.gaps_filled_def y 5 2; P.gap_filled_def y 5 3; P.gaps_filled_def y 5 3; P.gap_filled_def y 5 4;
  P.gaps_filled_def y 5 4; P.gap_filled_def y 5 5; P.gaps_filled_def y 5 5; P.gaps_filled_def y 5 6; front 8 []; front 8 [8];
  front 6 [8; 8]; front 6 [6; 8; 8]; front 8 [6; 6; 8; 8]; P.how_many_def g [8; 6; 6; 8; 8] 5 2; P.how_many_def g [8; 6; 6; 8; 8] 5 3; P.how_many_def g [8; 6; 6; 8; 8] 5 4;
  P.how_many_def g [8; 6; 6; 8; 8] 5 5; P.corrected_3_def g [8; 6; 6; 8; 8] crop 5; P.first_says_def [8; 6; 6; 8; 8] crop; P.version_3_says_def g y crop 5;
  history_3_good_def { y; crop }; given g { y; crop } [8; 6; 6; 8; 8]

let (ex_21_c @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [0; 0; 8; 8; 0]; crop = [9; 10; 11; 8; 9] } === Some [0; 0; 8; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [0; 0; 8; 8; 0] in let crop = [9; 10; 11; 8; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 0; P.good_class_3_def 8; P.is_odd_def g 0 0 8; P.is_odd_def g 0 8 8; P.is_odd_def g 8 8 8;
  front 0 []; front 8 [0]; front 8 [8; 0]; front 0 [8; 8; 0]; front 0 [0; 8; 8; 0]; front 9 [];
  front 8 [9]; front 11 [8; 9]; front 10 [11; 8; 9]; front 9 [10; 11; 8; 9]; P.gap_filled_def y 5 1; P.gaps_filled_def y 5 1;
  P.gap_filled_def y 5 2; P.gaps_filled_def y 5 2; P.gap_filled_def y 5 3; P.gaps_filled_def y 5 3; P.gap_filled_def y 5 4; P.gaps_filled_def y 5 4;
  P.gap_filled_def y 5 5; P.gaps_filled_def y 5 5; P.gaps_filled_def y 5 6; front 8 []; front 8 [8]; front 8 [8; 8];
  front 0 [8; 8; 8]; front 0 [0; 8; 8; 8]; P.how_many_def g [0; 0; 8; 8; 8] 5 2; P.how_many_def g [0; 0; 8; 8; 8] 5 3; P.how_many_def g [0; 0; 8; 8; 8] 5 4; P.how_many_def g [0; 0; 8; 8; 8] 5 5;
  P.corrected_3_def g [0; 0; 8; 8; 8] crop 5; P.first_says_def [0; 0; 8; 8; 8] crop; P.version_3_says_def g y crop 5;
  history_3_good_def { y; crop }; given g { y; crop } [0; 0; 8; 8; 8]

let (ex_21_d @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [8; 0; 0; 8; 0]; crop = [9; 10; 11; 8; 9] } === Some [8; 0; 0; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [8; 0; 0; 8; 0] in let crop = [9; 10; 11; 8; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 0; P.good_class_3_def 8; P.is_odd_def g 0 0 8; P.is_odd_def g 0 8 8; P.is_odd_def g 8 0 0;
  front 0 []; front 8 [0]; front 0 [8; 0]; front 0 [0; 8; 0]; front 8 [0; 0; 8; 0]; front 9 [];
  front 8 [9]; front 11 [8; 9]; front 10 [11; 8; 9]; front 9 [10; 11; 8; 9]; P.gap_filled_def y 5 1; P.gaps_filled_def y 5 1;
  P.gap_filled_def y 5 2; P.gaps_filled_def y 5 2; P.gap_filled_def y 5 3; P.gaps_filled_def y 5 3; P.gap_filled_def y 5 4; P.gaps_filled_def y 5 4;
  P.gap_filled_def y 5 5; P.gaps_filled_def y 5 5; P.gaps_filled_def y 5 6; front 8 []; front 8 [8]; front 0 [8; 8];
  front 0 [0; 8; 8]; front 8 [0; 0; 8; 8]; P.how_many_def g [8; 0; 0; 8; 8] 5 2; P.how_many_def g [8; 0; 0; 8; 8] 5 3; P.how_many_def g [8; 0; 0; 8; 8] 5 4; P.how_many_def g [8; 0; 0; 8; 8] 5 5;
  P.corrected_3_def g [8; 0; 0; 8; 8] crop 5; P.first_says_def [8; 0; 0; 8; 8] crop; P.version_3_says_def g y crop 5;
  history_3_good_def { y; crop }; given g { y; crop } [8; 0; 0; 8; 8]

let (ex_21_e @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [0; 6; 0; 8; 0]; crop = [9; 10; 11; 8; 9] } === Some [6; 6; 6; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [0; 6; 0; 8; 0] in let crop = [9; 10; 11; 8; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 0; P.good_class_3_def 6; P.good_class_3_def 8; P.is_odd_def g 6 6 6; P.is_odd_def g 6 6 8;
  P.is_odd_def g 6 8 8; front 0 []; front 8 [0]; front 0 [8; 0]; front 6 [0; 8; 0]; front 0 [6; 0; 8; 0];
  front 9 []; front 8 [9]; front 11 [8; 9]; front 10 [11; 8; 9]; front 9 [10; 11; 8; 9]; P.gap_filled_def y 5 1;
  P.gaps_filled_def y 5 1; P.gap_filled_def y 5 2; P.gaps_filled_def y 5 2; P.gap_filled_def y 5 3; P.gaps_filled_def y 5 3; P.gap_filled_def y 5 4;
  P.gaps_filled_def y 5 4; P.gap_filled_def y 5 5; P.gaps_filled_def y 5 5; P.gaps_filled_def y 5 6; front 8 []; front 8 [8];
  front 6 [8; 8]; front 6 [6; 8; 8]; front 6 [6; 6; 8; 8]; P.how_many_def g [6; 6; 6; 8; 8] 5 2; P.how_many_def g [6; 6; 6; 8; 8] 5 3; P.how_many_def g [6; 6; 6; 8; 8] 5 4;
  P.how_many_def g [6; 6; 6; 8; 8] 5 5; P.corrected_3_def g [6; 6; 6; 8; 8] crop 5; P.first_says_def [6; 6; 6; 8; 8] crop; P.version_3_says_def g y crop 5;
  history_3_good_def { y; crop }; given g { y; crop } [6; 6; 6; 8; 8]

(* 22. A year in crops, without a crop class, and in the third year. *)
let (ex_22_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [8; 8; 8; 12; 8; 8; 8]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [8; 8; 8; 8; 8; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [8; 8; 8; 12; 8; 8; 8] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 8; P.good_class_3_def 12; P.is_odd_def g 8 8 8; P.is_odd_def g 8 8 12; P.is_odd_def g 8 12 8;
  P.is_odd_def g 12 8 8; front 8 []; front 8 [8]; front 8 [8; 8]; front 12 [8; 8; 8]; front 8 [12; 8; 8; 8];
  front 8 [8; 12; 8; 8; 8]; front 8 [8; 8; 12; 8; 8; 8]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11];
  front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2;
  P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5;
  P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8;
  P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 2; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 3; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 4; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 5; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 6; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 7;
  P.corrected_3_def g [8; 8; 8; 12; 8; 8; 8] crop 7; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 1; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 2; calm g false [8; 8; 8; 12; 8; 8; 8] crop 7 2; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 3; calm g false [8; 8; 8; 12; 8; 8; 8] crop 7 3;
  P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 1; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 1; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 1; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 2; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 2;
  P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 2; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 3; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 3; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 3; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 4; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 4;
  P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 4; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 5; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 5; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 5; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 6; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 6;
  P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 6; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 7; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 7; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 7; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 8; front 8 [];
  front 8 [8]; front 8 [8; 8]; front 8 [8; 8; 8]; front 8 [8; 8; 8; 8]; front 8 [8; 8; 8; 8; 8]; front 8 [8; 8; 8; 8; 8; 8];
  P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 5; calm g false [8; 8; 8; 8; 8; 8; 8] crop 7 5; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 6; calm g false [8; 8; 8; 8; 8; 8; 8] crop 7 6; P.first_says_def [8; 8; 8; 8; 8; 8; 8] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [8; 8; 8; 8; 8; 8; 8]

let (ex_22_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [8; 8; 8; 12; 8; 8; 8]; crop = [9; 10; 11; 0; 9; 10; 11] } === Some [8; 8; 8; 12; 8; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [8; 8; 8; 12; 8; 8; 8] in let crop = [9; 10; 11; 0; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 8; P.good_class_3_def 12; P.is_odd_def g 8 8 8; P.is_odd_def g 8 8 12; P.is_odd_def g 8 12 8;
  P.is_odd_def g 12 8 8; front 8 []; front 8 [8]; front 8 [8; 8]; front 12 [8; 8; 8]; front 8 [12; 8; 8; 8];
  front 8 [8; 12; 8; 8; 8]; front 8 [8; 8; 12; 8; 8; 8]; front 11 []; front 10 [11]; front 9 [10; 11]; front 0 [9; 10; 11];
  front 11 [0; 9; 10; 11]; front 10 [11; 0; 9; 10; 11]; front 9 [10; 11; 0; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2;
  P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5;
  P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8;
  P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 2; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 3; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 4; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 5; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 6; P.how_many_def g [8; 8; 8; 12; 8; 8; 8] 7 7;
  P.corrected_3_def g [8; 8; 8; 12; 8; 8; 8] crop 7; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 1; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 2; calm g false [8; 8; 8; 12; 8; 8; 8] crop 7 2; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 3; calm g false [8; 8; 8; 12; 8; 8; 8] crop 7 3;
  P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 1; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 1; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 1; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 2; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 2;
  P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 2; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 3; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 3; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 3; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 4; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 4;
  P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 4; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 5; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 5; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 5; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 6; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 6;
  P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 6; P.after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 7; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 7; P.crop_or_def [8; 8; 8; 12; 8; 8; 8] crop 7; P.all_after_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 4 8; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 5;
  calm g false [8; 8; 8; 12; 8; 8; 8] crop 7 5; P.visited_def g false [8; 8; 8; 12; 8; 8; 8] crop 7 6; calm g false [8; 8; 8; 12; 8; 8; 8] crop 7 6; P.first_says_def [8; 8; 8; 12; 8; 8; 8] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [8; 8; 8; 12; 8; 8; 8]

let (ex_22_c @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [8; 8; 12; 8; 8; 8; 8]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [8; 8; 12; 8; 8; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [8; 8; 12; 8; 8; 8; 8] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 8; P.good_class_3_def 12; P.is_odd_def g 8 8 8; P.is_odd_def g 8 8 12; P.is_odd_def g 8 12 8;
  P.is_odd_def g 12 8 8; front 8 []; front 8 [8]; front 8 [8; 8]; front 8 [8; 8; 8]; front 12 [8; 8; 8; 8];
  front 8 [12; 8; 8; 8; 8]; front 8 [8; 12; 8; 8; 8; 8]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11];
  front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2;
  P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5;
  P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8;
  P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 2; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 3; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 4; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 5; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 6; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 7;
  P.corrected_3_def g [8; 8; 12; 8; 8; 8; 8] crop 7; P.visited_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 1; P.visited_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 2; calm g false [8; 8; 12; 8; 8; 8; 8] crop 7 2; P.visited_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3; P.after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 1;
  P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 1; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 1; P.after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 2; P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 2; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 2; P.after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 3;
  P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 3; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 3; P.after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 4; P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 4; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 4; P.after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 5;
  P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 5; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 5; P.after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 6; P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 6; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 6; P.after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 7;
  P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 7; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 7; P.all_after_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 3 8; P.visited_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 4; calm g false [8; 8; 12; 8; 8; 8; 8] crop 7 4; P.visited_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 5;
  calm g false [8; 8; 12; 8; 8; 8; 8] crop 7 5; P.visited_def g false [8; 8; 12; 8; 8; 8; 8] crop 7 6; calm g false [8; 8; 12; 8; 8; 8; 8] crop 7 6; P.first_says_def [8; 8; 12; 8; 8; 8; 8] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [8; 8; 12; 8; 8; 8; 8]

let (ex_22_d @ total) () : {u : unit | answer_3 { third = 1; wet = 0; town = 0 } { y = [8; 8; 12; 8; 8; 8; 8]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [8; 8; 11; 8; 8; 8; 8]} =
  let g = { third = 1; wet = 0; town = 0 } in let y = [8; 8; 12; 8; 8; 8; 8] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 1; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 8; P.good_class_3_def 12; P.is_odd_def g 8 8 8; P.is_odd_def g 8 8 12; P.is_odd_def g 8 12 8;
  P.is_odd_def g 12 8 8; front 8 []; front 8 [8]; front 8 [8; 8]; front 8 [8; 8; 8]; front 12 [8; 8; 8; 8];
  front 8 [12; 8; 8; 8; 8]; front 8 [8; 12; 8; 8; 8; 8]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11];
  front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2;
  P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5;
  P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8;
  P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 2; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 3; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 4; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 5; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 6; P.how_many_def g [8; 8; 12; 8; 8; 8; 8] 7 7;
  P.corrected_3_def g [8; 8; 12; 8; 8; 8; 8] crop 7; P.visited_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 1; P.visited_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 2; calm g true [8; 8; 12; 8; 8; 8; 8] crop 7 2; P.visited_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3; P.after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 1;
  P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 1; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 1; P.after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 2; P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 2; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 2; P.after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 3;
  P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 3; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 3; P.after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 4; P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 4; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 4; P.after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 5;
  P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 5; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 5; P.after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 6; P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 6; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 6; P.after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 7;
  P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 7; P.crop_or_def [8; 8; 12; 8; 8; 8; 8] crop 7; P.all_after_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 3 8; front 8 []; front 8 [8]; front 8 [8; 8];
  front 8 [8; 8; 8]; front 11 [8; 8; 8; 8]; front 8 [11; 8; 8; 8; 8]; front 8 [8; 11; 8; 8; 8; 8]; P.visited_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 4; calm g true [8; 8; 11; 8; 8; 8; 8] crop 7 4;
  P.visited_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 5; calm g true [8; 8; 11; 8; 8; 8; 8] crop 7 5; P.visited_def g true [8; 8; 12; 8; 8; 8; 8] crop 7 6; calm g true [8; 8; 11; 8; 8; 8; 8] crop 7 6; P.first_says_def [8; 8; 11; 8; 8; 8; 8] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [8; 8; 11; 8; 8; 8; 8]

(* 23. A crop year in water. *)
let (ex_23_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [3; 3; 3; 8; 3; 3; 3]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [3; 3; 3; 7; 3; 3; 3]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [3; 3; 3; 8; 3; 3; 3] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 3; Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10;
  Plain.group_def 11; Plain.group_def 12; P.good_class_3_def 3; P.good_class_3_def 8; P.is_odd_def g 2 2 2; P.is_odd_def g 2 2 8;
  P.is_odd_def g 2 8 2; P.is_odd_def g 7 2 2; P.is_odd_def g 8 2 2; front 3 []; front 3 [3]; front 3 [3; 3];
  front 8 [3; 3; 3]; front 3 [8; 3; 3; 3]; front 3 [3; 8; 3; 3; 3]; front 3 [3; 3; 8; 3; 3; 3]; front 11 []; front 10 [11];
  front 9 [10; 11]; front 8 [9; 10; 11]; front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1;
  P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4;
  P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7;
  P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 2; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 3; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 4; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 5;
  P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 6; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 7; P.corrected_3_def g [3; 3; 3; 8; 3; 3; 3] crop 7; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 1; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 2; calm g false [3; 3; 3; 8; 3; 3; 3] crop 7 2;
  P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 3; calm g false [3; 3; 3; 8; 3; 3; 3] crop 7 3; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 1; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 1; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 1;
  P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 2; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 2; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 2; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 3; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 3; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 3;
  P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 4; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 4; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 4; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 5; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 5; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 5;
  P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 6; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 6; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 6; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 7; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 7; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 7;
  P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 8; front 3 []; front 3 [3]; front 3 [3; 3]; front 7 [3; 3; 3]; front 3 [7; 3; 3; 3];
  front 3 [3; 7; 3; 3; 3]; front 3 [3; 3; 7; 3; 3; 3]; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 5; calm g false [3; 3; 3; 7; 3; 3; 3] crop 7 5; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 6; calm g false [3; 3; 3; 7; 3; 3; 3] crop 7 6;
  P.first_says_def [3; 3; 3; 7; 3; 3; 3] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [3; 3; 3; 7; 3; 3; 3]

let (ex_23_b @ total) () : {u : unit | answer_3 { third = 0; wet = 1; town = 0 } { y = [3; 3; 3; 8; 3; 3; 3]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [3; 3; 3; 8; 3; 3; 3]} =
  let g = { third = 0; wet = 1; town = 0 } in let y = [3; 3; 3; 8; 3; 3; 3] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 3; Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10;
  Plain.group_def 11; Plain.group_def 12; P.good_class_3_def 3; P.good_class_3_def 8; P.is_odd_def g 2 2 2; P.is_odd_def g 2 2 8;
  P.is_odd_def g 2 8 2; P.is_odd_def g 8 2 2; front 3 []; front 3 [3]; front 3 [3; 3]; front 8 [3; 3; 3];
  front 3 [8; 3; 3; 3]; front 3 [3; 8; 3; 3; 3]; front 3 [3; 3; 8; 3; 3; 3]; front 11 []; front 10 [11]; front 9 [10; 11];
  front 8 [9; 10; 11]; front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1;
  P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4;
  P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7;
  P.gaps_filled_def y 7 8; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 2; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 3; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 4; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 5; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 6;
  P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 7; P.corrected_3_def g [3; 3; 3; 8; 3; 3; 3] crop 7; P.first_says_def [3; 3; 3; 8; 3; 3; 3] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [3; 3; 3; 8; 3; 3; 3]

let (ex_23_c @ total) () : {u : unit | answer_3 { third = 0; wet = 2; town = 0 } { y = [3; 3; 3; 8; 3; 3; 3]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [3; 3; 3; 3; 3; 3; 3]} =
  let g = { third = 0; wet = 2; town = 0 } in let y = [3; 3; 3; 8; 3; 3; 3] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 3; Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10;
  Plain.group_def 11; Plain.group_def 12; P.good_class_3_def 3; P.good_class_3_def 8; P.is_odd_def g 2 2 2; P.is_odd_def g 2 2 8;
  P.is_odd_def g 2 8 2; P.is_odd_def g 8 2 2; front 3 []; front 3 [3]; front 3 [3; 3]; front 8 [3; 3; 3];
  front 3 [8; 3; 3; 3]; front 3 [3; 8; 3; 3; 3]; front 3 [3; 3; 8; 3; 3; 3]; front 11 []; front 10 [11]; front 9 [10; 11];
  front 8 [9; 10; 11]; front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1;
  P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4;
  P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7;
  P.gaps_filled_def y 7 8; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 2; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 3; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 4; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 5; P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 6;
  P.how_many_def g [3; 3; 3; 8; 3; 3; 3] 7 7; P.corrected_3_def g [3; 3; 3; 8; 3; 3; 3] crop 7; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 1; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 2; calm g false [3; 3; 3; 8; 3; 3; 3] crop 7 2; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 3;
  calm g false [3; 3; 3; 8; 3; 3; 3] crop 7 3; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 1; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 1; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 1; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 2;
  P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 2; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 2; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 3; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 3; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 3; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 4;
  P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 4; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 4; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 5; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 5; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 5; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 6;
  P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 6; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 6; P.after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 7; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 7; P.crop_or_def [3; 3; 3; 8; 3; 3; 3] crop 7; P.all_after_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 4 8;
  front 3 []; front 3 [3]; front 3 [3; 3]; front 3 [3; 3; 3]; front 3 [3; 3; 3; 3]; front 3 [3; 3; 3; 3; 3];
  front 3 [3; 3; 3; 3; 3; 3]; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 5; calm g false [3; 3; 3; 3; 3; 3; 3] crop 7 5; P.visited_def g false [3; 3; 3; 8; 3; 3; 3] crop 7 6; calm g false [3; 3; 3; 3; 3; 3; 3] crop 7 6; P.first_says_def [3; 3; 3; 3; 3; 3; 3] crop;
  P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [3; 3; 3; 3; 3; 3; 3]

(* 24. A crop year in a town. *)
let (ex_24_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [1; 1; 1; 8; 1; 1; 1]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [1; 1; 11; 8; 9; 1; 1]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [1; 1; 1; 8; 1; 1; 1] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 8; P.is_odd_def g 1 1 1; P.is_odd_def g 1 1 8; P.is_odd_def g 1 8 1;
  P.is_odd_def g 8 1 1; P.is_odd_def g 8 8 1; front 1 []; front 1 [1]; front 1 [1; 1]; front 8 [1; 1; 1];
  front 1 [8; 1; 1; 1]; front 1 [1; 8; 1; 1; 1]; front 1 [1; 1; 8; 1; 1; 1]; front 11 []; front 10 [11]; front 9 [10; 11];
  front 8 [9; 10; 11]; front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1;
  P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4;
  P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7;
  P.gaps_filled_def y 7 8; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 2; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 3; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 4; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 5; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 6;
  P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 7; P.corrected_3_def g [1; 1; 1; 8; 1; 1; 1] crop 7; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 1; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 2; calm g false [1; 1; 1; 8; 1; 1; 1] crop 7 2; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 3;
  calm g false [1; 1; 1; 8; 1; 1; 1] crop 7 3; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 1; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 1; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 1; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 2;
  P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 2; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 2; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 3; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 3; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 3; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 4;
  P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 4; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 4; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 5; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 5; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 5; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 6;
  P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 6; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 6; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 7; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 7; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 7; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 8;
  front 1 []; front 1 [1]; front 9 [1; 1]; front 8 [9; 1; 1]; front 11 [8; 9; 1; 1]; front 1 [11; 8; 9; 1; 1];
  front 1 [1; 11; 8; 9; 1; 1]; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 5; calm g false [1; 1; 11; 8; 9; 1; 1] crop 7 5; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 6; calm g false [1; 1; 11; 8; 9; 1; 1] crop 7 6; P.first_says_def [1; 1; 11; 8; 9; 1; 1] crop;
  P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [1; 1; 11; 8; 9; 1; 1]

let (ex_24_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 1 } { y = [1; 1; 1; 8; 1; 1; 1]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [1; 1; 1; 1; 1; 1; 1]} =
  let g = { third = 0; wet = 0; town = 1 } in let y = [1; 1; 1; 8; 1; 1; 1] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 1; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 8; P.is_odd_def g 1 1 1; P.is_odd_def g 1 1 8; P.is_odd_def g 1 8 1;
  P.is_odd_def g 8 1 1; front 1 []; front 1 [1]; front 1 [1; 1]; front 8 [1; 1; 1]; front 1 [8; 1; 1; 1];
  front 1 [1; 8; 1; 1; 1]; front 1 [1; 1; 8; 1; 1; 1]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11];
  front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2;
  P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5;
  P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8;
  P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 2; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 3; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 4; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 5; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 6; P.how_many_def g [1; 1; 1; 8; 1; 1; 1] 7 7;
  P.corrected_3_def g [1; 1; 1; 8; 1; 1; 1] crop 7; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 1; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 2; calm g false [1; 1; 1; 8; 1; 1; 1] crop 7 2; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 3; calm g false [1; 1; 1; 8; 1; 1; 1] crop 7 3;
  P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 1; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 1; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 1; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 2; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 2;
  P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 2; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 3; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 3; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 3; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 4; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 4;
  P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 4; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 5; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 5; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 5; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 6; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 6;
  P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 6; P.after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 7; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 7; P.crop_or_def [1; 1; 1; 8; 1; 1; 1] crop 7; P.all_after_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 4 8; front 1 [];
  front 1 [1]; front 1 [1; 1]; front 1 [1; 1; 1]; front 1 [1; 1; 1; 1]; front 1 [1; 1; 1; 1; 1]; front 1 [1; 1; 1; 1; 1; 1];
  P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 5; calm g false [1; 1; 1; 1; 1; 1; 1] crop 7 5; P.visited_def g false [1; 1; 1; 8; 1; 1; 1] crop 7 6; calm g false [1; 1; 1; 1; 1; 1; 1] crop 7 6; P.first_says_def [1; 1; 1; 1; 1; 1; 1] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [1; 1; 1; 1; 1; 1; 1]

(* 25. A tree year in a town. *)
let (ex_25_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [1; 1; 1; 6; 1; 1; 1]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [1; 1; 1; 1; 1; 1; 1]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [1; 1; 1; 6; 1; 1; 1] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 6; P.is_odd_def g 1 1 1; P.is_odd_def g 1 1 6; P.is_odd_def g 1 6 1;
  P.is_odd_def g 6 1 1; front 1 []; front 1 [1]; front 1 [1; 1]; front 6 [1; 1; 1]; front 1 [6; 1; 1; 1];
  front 1 [1; 6; 1; 1; 1]; front 1 [1; 1; 6; 1; 1; 1]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11];
  front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2;
  P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5;
  P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8;
  P.how_many_def g [1; 1; 1; 6; 1; 1; 1] 7 2; P.how_many_def g [1; 1; 1; 6; 1; 1; 1] 7 3; P.how_many_def g [1; 1; 1; 6; 1; 1; 1] 7 4; P.how_many_def g [1; 1; 1; 6; 1; 1; 1] 7 5; P.how_many_def g [1; 1; 1; 6; 1; 1; 1] 7 6; P.how_many_def g [1; 1; 1; 6; 1; 1; 1] 7 7;
  P.corrected_3_def g [1; 1; 1; 6; 1; 1; 1] crop 7; P.visited_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 1; P.visited_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 2; calm g false [1; 1; 1; 6; 1; 1; 1] crop 7 2; P.visited_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 3; calm g false [1; 1; 1; 6; 1; 1; 1] crop 7 3;
  P.visited_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4; P.after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 1; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 1; P.crop_or_def [1; 1; 1; 6; 1; 1; 1] crop 1; P.after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 2; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 2;
  P.crop_or_def [1; 1; 1; 6; 1; 1; 1] crop 2; P.after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 3; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 3; P.crop_or_def [1; 1; 1; 6; 1; 1; 1] crop 3; P.after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 4; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 4;
  P.crop_or_def [1; 1; 1; 6; 1; 1; 1] crop 4; P.after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 5; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 5; P.crop_or_def [1; 1; 1; 6; 1; 1; 1] crop 5; P.after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 6; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 6;
  P.crop_or_def [1; 1; 1; 6; 1; 1; 1] crop 6; P.after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 7; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 7; P.crop_or_def [1; 1; 1; 6; 1; 1; 1] crop 7; P.all_after_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 4 8; front 1 [];
  front 1 [1]; front 1 [1; 1]; front 1 [1; 1; 1]; front 1 [1; 1; 1; 1]; front 1 [1; 1; 1; 1; 1]; front 1 [1; 1; 1; 1; 1; 1];
  P.visited_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 5; calm g false [1; 1; 1; 1; 1; 1; 1] crop 7 5; P.visited_def g false [1; 1; 1; 6; 1; 1; 1] crop 7 6; calm g false [1; 1; 1; 1; 1; 1; 1] crop 7 6; P.first_says_def [1; 1; 1; 1; 1; 1; 1] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [1; 1; 1; 1; 1; 1; 1]

let (ex_25_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [1; 6; 1; 1; 1; 1; 1]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [1; 6; 1; 1; 1; 1; 1]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [1; 6; 1; 1; 1; 1; 1] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 6; P.is_odd_def g 1 1 1; P.is_odd_def g 1 6 1; P.is_odd_def g 6 1 1;
  front 1 []; front 1 [1]; front 1 [1; 1]; front 1 [1; 1; 1]; front 1 [1; 1; 1; 1]; front 6 [1; 1; 1; 1; 1];
  front 1 [6; 1; 1; 1; 1; 1]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11]; front 11 [8; 9; 10; 11];
  front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2;
  P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5;
  P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8; P.how_many_def g [1; 6; 1; 1; 1; 1; 1] 7 2;
  P.how_many_def g [1; 6; 1; 1; 1; 1; 1] 7 3; P.how_many_def g [1; 6; 1; 1; 1; 1; 1] 7 4; P.how_many_def g [1; 6; 1; 1; 1; 1; 1] 7 5; P.how_many_def g [1; 6; 1; 1; 1; 1; 1] 7 6; P.how_many_def g [1; 6; 1; 1; 1; 1; 1] 7 7; P.corrected_3_def g [1; 6; 1; 1; 1; 1; 1] crop 7;
  P.visited_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 1; P.visited_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2; P.after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 1; P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 1; P.crop_or_def [1; 6; 1; 1; 1; 1; 1] crop 1; P.after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 2;
  P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 2; P.crop_or_def [1; 6; 1; 1; 1; 1; 1] crop 2; P.after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 3; P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 3; P.crop_or_def [1; 6; 1; 1; 1; 1; 1] crop 3; P.after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 4;
  P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 4; P.crop_or_def [1; 6; 1; 1; 1; 1; 1] crop 4; P.after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 5; P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 5; P.crop_or_def [1; 6; 1; 1; 1; 1; 1] crop 5; P.after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 6;
  P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 6; P.crop_or_def [1; 6; 1; 1; 1; 1; 1] crop 6; P.after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 7; P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 7; P.crop_or_def [1; 6; 1; 1; 1; 1; 1] crop 7; P.all_after_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 2 8;
  P.visited_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 3; calm g false [1; 6; 1; 1; 1; 1; 1] crop 7 3; P.visited_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 4; calm g false [1; 6; 1; 1; 1; 1; 1] crop 7 4; P.visited_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 5; calm g false [1; 6; 1; 1; 1; 1; 1] crop 7 5;
  P.visited_def g false [1; 6; 1; 1; 1; 1; 1] crop 7 6; calm g false [1; 6; 1; 1; 1; 1; 1] crop 7 6; P.first_says_def [1; 6; 1; 1; 1; 1; 1] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [1; 6; 1; 1; 1; 1; 1]

(* 26. Three odd years, five, and two of five years. *)
let (ex_26_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [6; 12; 6; 8; 6; 1; 6]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [6; 6; 6; 6; 6; 6; 6]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [6; 12; 6; 8; 6; 1; 6] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 6; P.good_class_3_def 8; P.good_class_3_def 12; P.is_odd_def g 6 1 6;
  P.is_odd_def g 6 6 1; P.is_odd_def g 6 6 6; P.is_odd_def g 6 6 8; P.is_odd_def g 6 8 6; P.is_odd_def g 6 12 6; P.is_odd_def g 8 6 1;
  P.is_odd_def g 12 6 8; front 6 []; front 1 [6]; front 6 [1; 6]; front 8 [6; 1; 6]; front 6 [8; 6; 1; 6];
  front 12 [6; 8; 6; 1; 6]; front 6 [12; 6; 8; 6; 1; 6]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11];
  front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2;
  P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5;
  P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8;
  P.how_many_def g [6; 12; 6; 8; 6; 1; 6] 7 2; P.how_many_def g [6; 12; 6; 8; 6; 1; 6] 7 3; P.how_many_def g [6; 12; 6; 8; 6; 1; 6] 7 4; P.how_many_def g [6; 12; 6; 8; 6; 1; 6] 7 5; P.how_many_def g [6; 12; 6; 8; 6; 1; 6] 7 6; P.how_many_def g [6; 12; 6; 8; 6; 1; 6] 7 7;
  P.corrected_3_def g [6; 12; 6; 8; 6; 1; 6] crop 7; P.visited_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 1; P.visited_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2; P.after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 1; P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 1; P.crop_or_def [6; 12; 6; 8; 6; 1; 6] crop 1;
  P.after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 2; P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 2; P.crop_or_def [6; 12; 6; 8; 6; 1; 6] crop 2; P.after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 3; P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 3; P.crop_or_def [6; 12; 6; 8; 6; 1; 6] crop 3;
  P.after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 4; P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 4; P.crop_or_def [6; 12; 6; 8; 6; 1; 6] crop 4; P.after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 5; P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 5; P.crop_or_def [6; 12; 6; 8; 6; 1; 6] crop 5;
  P.after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 6; P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 6; P.crop_or_def [6; 12; 6; 8; 6; 1; 6] crop 6; P.after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 7; P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 7; P.crop_or_def [6; 12; 6; 8; 6; 1; 6] crop 7;
  P.all_after_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 2 8; front 6 []; front 1 [6]; front 6 [1; 6]; front 8 [6; 1; 6]; front 6 [8; 6; 1; 6];
  front 6 [6; 8; 6; 1; 6]; front 6 [6; 6; 8; 6; 1; 6]; P.visited_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 3; calm g false [6; 6; 6; 8; 6; 1; 6] crop 7 3; P.visited_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 4; P.after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 1;
  P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 1; P.crop_or_def [6; 6; 6; 8; 6; 1; 6] crop 1; P.after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 2; P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 2; P.crop_or_def [6; 6; 6; 8; 6; 1; 6] crop 2; P.after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 3;
  P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 3; P.crop_or_def [6; 6; 6; 8; 6; 1; 6] crop 3; P.after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 4; P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 4; P.crop_or_def [6; 6; 6; 8; 6; 1; 6] crop 4; P.after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 5;
  P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 5; P.crop_or_def [6; 6; 6; 8; 6; 1; 6] crop 5; P.after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 6; P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 6; P.crop_or_def [6; 6; 6; 8; 6; 1; 6] crop 6; P.after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 7;
  P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 7; P.crop_or_def [6; 6; 6; 8; 6; 1; 6] crop 7; P.all_after_def g false [6; 6; 6; 8; 6; 1; 6] crop 7 4 8; front 6 []; front 1 [6]; front 6 [1; 6];
  front 6 [6; 1; 6]; front 6 [6; 6; 1; 6]; front 6 [6; 6; 6; 1; 6]; front 6 [6; 6; 6; 6; 1; 6]; P.visited_def g false [6; 12; 6; 8; 6; 1; 6] crop 7 5; calm g false [6; 6; 6; 6; 6; 1; 6] crop 7 5;
  P.visited_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 1; P.visited_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 2; calm g false [6; 6; 6; 6; 6; 1; 6] crop 7 2; P.visited_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 3; calm g false [6; 6; 6; 6; 6; 1; 6] crop 7 3; P.visited_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 4;
  calm g false [6; 6; 6; 6; 6; 1; 6] crop 7 4; P.visited_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 5; calm g false [6; 6; 6; 6; 6; 1; 6] crop 7 5; P.visited_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6; P.after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 1; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 1;
  P.crop_or_def [6; 6; 6; 6; 6; 1; 6] crop 1; P.after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 2; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 2; P.crop_or_def [6; 6; 6; 6; 6; 1; 6] crop 2; P.after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 3; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 3;
  P.crop_or_def [6; 6; 6; 6; 6; 1; 6] crop 3; P.after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 4; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 4; P.crop_or_def [6; 6; 6; 6; 6; 1; 6] crop 4; P.after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 5; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 5;
  P.crop_or_def [6; 6; 6; 6; 6; 1; 6] crop 5; P.after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 6; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 6; P.crop_or_def [6; 6; 6; 6; 6; 1; 6] crop 6; P.after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 7; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 7;
  P.crop_or_def [6; 6; 6; 6; 6; 1; 6] crop 7; P.all_after_def g false [6; 6; 6; 6; 6; 1; 6] crop 7 6 8; front 6 []; front 6 [6]; front 6 [6; 6]; front 6 [6; 6; 6];
  front 6 [6; 6; 6; 6]; front 6 [6; 6; 6; 6; 6]; front 6 [6; 6; 6; 6; 6; 6]; P.first_says_def [6; 6; 6; 6; 6; 6; 6] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [6; 6; 6; 6; 6; 6; 6]

let (ex_26_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [6; 8; 6; 8; 6; 8; 6]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [6; 8; 6; 8; 6; 8; 6]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [6; 8; 6; 8; 6; 8; 6] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 6; P.good_class_3_def 8; P.is_odd_def g 6 8 6; P.is_odd_def g 8 6 8; front 6 [];
  front 8 [6]; front 6 [8; 6]; front 8 [6; 8; 6]; front 6 [8; 6; 8; 6]; front 8 [6; 8; 6; 8; 6]; front 6 [8; 6; 8; 6; 8; 6];
  front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11]; front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11];
  front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3;
  P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6;
  P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8; P.how_many_def g [6; 8; 6; 8; 6; 8; 6] 7 2; P.how_many_def g [6; 8; 6; 8; 6; 8; 6] 7 3;
  P.how_many_def g [6; 8; 6; 8; 6; 8; 6] 7 4; P.how_many_def g [6; 8; 6; 8; 6; 8; 6] 7 5; P.how_many_def g [6; 8; 6; 8; 6; 8; 6] 7 6; P.how_many_def g [6; 8; 6; 8; 6; 8; 6] 7 7; P.corrected_3_def g [6; 8; 6; 8; 6; 8; 6] crop 7; P.first_says_def [6; 8; 6; 8; 6; 8; 6] crop;
  P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [6; 8; 6; 8; 6; 8; 6]

let (ex_26_c @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [6; 12; 6; 8; 6]; crop = [9; 10; 11; 8; 9] } === Some [6; 12; 6; 8; 6]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [6; 12; 6; 8; 6] in let crop = [9; 10; 11; 8; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 6; P.good_class_3_def 8; P.good_class_3_def 12; P.is_odd_def g 6 8 6; P.is_odd_def g 6 12 6;
  P.is_odd_def g 12 6 8; front 6 []; front 8 [6]; front 6 [8; 6]; front 12 [6; 8; 6]; front 6 [12; 6; 8; 6];
  front 9 []; front 8 [9]; front 11 [8; 9]; front 10 [11; 8; 9]; front 9 [10; 11; 8; 9]; P.gap_filled_def y 5 1;
  P.gaps_filled_def y 5 1; P.gap_filled_def y 5 2; P.gaps_filled_def y 5 2; P.gap_filled_def y 5 3; P.gaps_filled_def y 5 3; P.gap_filled_def y 5 4;
  P.gaps_filled_def y 5 4; P.gap_filled_def y 5 5; P.gaps_filled_def y 5 5; P.gaps_filled_def y 5 6; P.how_many_def g [6; 12; 6; 8; 6] 5 2; P.how_many_def g [6; 12; 6; 8; 6] 5 3;
  P.how_many_def g [6; 12; 6; 8; 6] 5 4; P.how_many_def g [6; 12; 6; 8; 6] 5 5; P.corrected_3_def g [6; 12; 6; 8; 6] crop 5; P.first_says_def [6; 12; 6; 8; 6] crop; P.version_3_says_def g y crop 5;
  history_3_good_def { y; crop }; given g { y; crop } [6; 12; 6; 8; 6]

(* 27. The first year. *)
let (ex_27_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [1; 6; 6; 6; 6; 6; 6]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [6; 6; 6; 6; 6; 6; 6]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [1; 6; 6; 6; 6; 6; 6] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 6; P.is_odd_def g 1 6 6; P.is_odd_def g 6 6 6; front 6 [];
  front 6 [6]; front 6 [6; 6]; front 6 [6; 6; 6]; front 6 [6; 6; 6; 6]; front 6 [6; 6; 6; 6; 6]; front 1 [6; 6; 6; 6; 6; 6];
  front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11]; front 11 [8; 9; 10; 11]; front 10 [11; 8; 9; 10; 11];
  front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3;
  P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6;
  P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8; P.how_many_def g [1; 6; 6; 6; 6; 6; 6] 7 2; P.how_many_def g [1; 6; 6; 6; 6; 6; 6] 7 3;
  P.how_many_def g [1; 6; 6; 6; 6; 6; 6] 7 4; P.how_many_def g [1; 6; 6; 6; 6; 6; 6] 7 5; P.how_many_def g [1; 6; 6; 6; 6; 6; 6] 7 6; P.how_many_def g [1; 6; 6; 6; 6; 6; 6] 7 7; P.corrected_3_def g [1; 6; 6; 6; 6; 6; 6] crop 7; P.first_says_def [1; 6; 6; 6; 6; 6; 6] crop;
  P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [6; 6; 6; 6; 6; 6; 6]

let (ex_27_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [1; 9; 8; 8; 8; 8; 8]; crop = [9; 10; 11; 8; 9; 10; 11] } === Some [9; 9; 8; 8; 8; 8; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [1; 9; 8; 8; 8; 8; 8] in let crop = [9; 10; 11; 8; 9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 8; P.good_class_3_def 9; P.is_odd_def g 1 8 8; P.is_odd_def g 8 8 8;
  front 8 []; front 8 [8]; front 8 [8; 8]; front 8 [8; 8; 8]; front 8 [8; 8; 8; 8]; front 9 [8; 8; 8; 8; 8];
  front 1 [9; 8; 8; 8; 8; 8]; front 11 []; front 10 [11]; front 9 [10; 11]; front 8 [9; 10; 11]; front 11 [8; 9; 10; 11];
  front 10 [11; 8; 9; 10; 11]; front 9 [10; 11; 8; 9; 10; 11]; P.gap_filled_def y 7 1; P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2;
  P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4; P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5;
  P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7; P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8; P.how_many_def g [1; 9; 8; 8; 8; 8; 8] 7 2;
  P.how_many_def g [1; 9; 8; 8; 8; 8; 8] 7 3; P.how_many_def g [1; 9; 8; 8; 8; 8; 8] 7 4; P.how_many_def g [1; 9; 8; 8; 8; 8; 8] 7 5; P.how_many_def g [1; 9; 8; 8; 8; 8; 8] 7 6; P.how_many_def g [1; 9; 8; 8; 8; 8; 8] 7 7; P.corrected_3_def g [1; 9; 8; 8; 8; 8; 8] crop 7;
  P.first_says_def [1; 9; 8; 8; 8; 8; 8] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [9; 9; 8; 8; 8; 8; 8]

(* 28. Three years. *)
let (ex_28_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [8; 12; 8]; crop = [9; 10; 11] } === Some [8; 10; 8]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [8; 12; 8] in let crop = [9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 8; P.good_class_3_def 12; P.is_odd_def g 8 12 8; front 8 []; front 12 [8];
  front 8 [12; 8]; front 11 []; front 10 [11]; front 9 [10; 11]; P.gap_filled_def y 3 1; P.gaps_filled_def y 3 1;
  P.gap_filled_def y 3 2; P.gaps_filled_def y 3 2; P.gap_filled_def y 3 3; P.gaps_filled_def y 3 3; P.gaps_filled_def y 3 4; P.how_many_def g [8; 12; 8] 3 2;
  P.how_many_def g [8; 12; 8] 3 3; P.corrected_3_def g [8; 12; 8] crop 3; P.visited_def g false [8; 12; 8] crop 3 1; P.visited_def g false [8; 12; 8] crop 3 2; P.after_def g false [8; 12; 8] crop 3 2 1; P.all_after_def g false [8; 12; 8] crop 3 2 1;
  P.crop_or_def [8; 12; 8] crop 1; P.after_def g false [8; 12; 8] crop 3 2 2; P.all_after_def g false [8; 12; 8] crop 3 2 2; P.crop_or_def [8; 12; 8] crop 2; P.after_def g false [8; 12; 8] crop 3 2 3; P.all_after_def g false [8; 12; 8] crop 3 2 3;
  P.crop_or_def [8; 12; 8] crop 3; P.all_after_def g false [8; 12; 8] crop 3 2 4; front 8 []; front 10 [8]; front 8 [10; 8]; P.first_says_def [8; 10; 8] crop;
  P.version_3_says_def g y crop 3;
  history_3_good_def { y; crop }; given g { y; crop } [8; 10; 8]

let (ex_28_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [1; 8; 9]; crop = [9; 10; 11] } === Some [9; 8; 9]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [1; 8; 9] in let crop = [9; 10; 11] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Plain.group_def 9; Plain.group_def 10; Plain.group_def 11;
  Plain.group_def 12; P.good_class_3_def 1; P.good_class_3_def 8; P.good_class_3_def 9; P.is_odd_def g 1 8 8; front 9 [];
  front 8 [9]; front 1 [8; 9]; front 11 []; front 10 [11]; front 9 [10; 11]; P.gap_filled_def y 3 1;
  P.gaps_filled_def y 3 1; P.gap_filled_def y 3 2; P.gaps_filled_def y 3 2; P.gap_filled_def y 3 3; P.gaps_filled_def y 3 3; P.gaps_filled_def y 3 4;
  P.how_many_def g [1; 8; 9] 3 2; P.how_many_def g [1; 8; 9] 3 3; P.corrected_3_def g [1; 8; 9] crop 3; P.first_says_def [1; 8; 9] crop; P.version_3_says_def g y crop 3;
  history_3_good_def { y; crop }; given g { y; crop } [9; 8; 9]

(* Section 6: one more year changes the years before it. *)
let (one_more_a @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [6; 1; 6; 1; 6; 2]; crop = [9; 9; 9; 9; 9; 9] } === Some [6; 1; 6; 1; 6; 2]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [6; 1; 6; 1; 6; 2] in let crop = [9; 9; 9; 9; 9; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 2; Plain.group_def 6; Plain.group_def 7; Plain.group_def 9; Plain.group_def 12; P.good_class_3_def 1;
  P.good_class_3_def 2; P.good_class_3_def 6; P.is_odd_def g 1 6 1; P.is_odd_def g 1 6 2; P.is_odd_def g 6 1 6; front 2 [];
  front 6 [2]; front 1 [6; 2]; front 6 [1; 6; 2]; front 1 [6; 1; 6; 2]; front 6 [1; 6; 1; 6; 2]; front 9 [];
  front 9 [9]; front 9 [9; 9]; front 9 [9; 9; 9]; front 9 [9; 9; 9; 9]; front 9 [9; 9; 9; 9; 9]; P.gap_filled_def y 6 1;
  P.gaps_filled_def y 6 1; P.gap_filled_def y 6 2; P.gaps_filled_def y 6 2; P.gap_filled_def y 6 3; P.gaps_filled_def y 6 3; P.gap_filled_def y 6 4;
  P.gaps_filled_def y 6 4; P.gap_filled_def y 6 5; P.gaps_filled_def y 6 5; P.gap_filled_def y 6 6; P.gaps_filled_def y 6 6; P.gaps_filled_def y 6 7;
  P.how_many_def g [6; 1; 6; 1; 6; 2] 6 2; P.how_many_def g [6; 1; 6; 1; 6; 2] 6 3; P.how_many_def g [6; 1; 6; 1; 6; 2] 6 4; P.how_many_def g [6; 1; 6; 1; 6; 2] 6 5; P.how_many_def g [6; 1; 6; 1; 6; 2] 6 6; P.corrected_3_def g [6; 1; 6; 1; 6; 2] crop 6;
  P.first_says_def [6; 1; 6; 1; 6; 2] crop; P.version_3_says_def g y crop 6;
  history_3_good_def { y; crop }; given g { y; crop } [6; 1; 6; 1; 6; 2]

let (one_more_b @ total) () : {u : unit | answer_3 { third = 0; wet = 0; town = 0 } { y = [6; 1; 6; 1; 6; 2; 1]; crop = [9; 9; 9; 9; 9; 9; 9] } === Some [6; 6; 6; 6; 6; 2; 1]} =
  let g = { third = 0; wet = 0; town = 0 } in let y = [6; 1; 6; 1; 6; 2; 1] in let crop = [9; 9; 9; 9; 9; 9; 9] in
  empty (); args_good_def g; Corrected.yes_or_no_def 0; Corrected.yes_or_no_def 0; Plain.group_def 0; Plain.group_def 1;
  Plain.group_def 2; Plain.group_def 6; Plain.group_def 7; Plain.group_def 9; Plain.group_def 12; P.good_class_3_def 1;
  P.good_class_3_def 2; P.good_class_3_def 6; P.is_odd_def g 1 6 1; P.is_odd_def g 1 6 2; P.is_odd_def g 6 1 6; P.is_odd_def g 6 2 1;
  P.is_odd_def g 6 6 1; P.is_odd_def g 6 6 2; P.is_odd_def g 6 6 6; front 1 []; front 2 [1]; front 6 [2; 1];
  front 1 [6; 2; 1]; front 6 [1; 6; 2; 1]; front 1 [6; 1; 6; 2; 1]; front 6 [1; 6; 1; 6; 2; 1]; front 9 []; front 9 [9];
  front 9 [9; 9]; front 9 [9; 9; 9]; front 9 [9; 9; 9; 9]; front 9 [9; 9; 9; 9; 9]; front 9 [9; 9; 9; 9; 9; 9]; P.gap_filled_def y 7 1;
  P.gaps_filled_def y 7 1; P.gap_filled_def y 7 2; P.gaps_filled_def y 7 2; P.gap_filled_def y 7 3; P.gaps_filled_def y 7 3; P.gap_filled_def y 7 4;
  P.gaps_filled_def y 7 4; P.gap_filled_def y 7 5; P.gaps_filled_def y 7 5; P.gap_filled_def y 7 6; P.gaps_filled_def y 7 6; P.gap_filled_def y 7 7;
  P.gaps_filled_def y 7 7; P.gaps_filled_def y 7 8; P.how_many_def g [6; 1; 6; 1; 6; 2; 1] 7 2; P.how_many_def g [6; 1; 6; 1; 6; 2; 1] 7 3; P.how_many_def g [6; 1; 6; 1; 6; 2; 1] 7 4; P.how_many_def g [6; 1; 6; 1; 6; 2; 1] 7 5;
  P.how_many_def g [6; 1; 6; 1; 6; 2; 1] 7 6; P.how_many_def g [6; 1; 6; 1; 6; 2; 1] 7 7; P.corrected_3_def g [6; 1; 6; 1; 6; 2; 1] crop 7; P.visited_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 1; P.visited_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2; P.after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 1;
  P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 1; P.crop_or_def [6; 1; 6; 1; 6; 2; 1] crop 1; P.after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 2; P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 2; P.crop_or_def [6; 1; 6; 1; 6; 2; 1] crop 2; P.after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 3;
  P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 3; P.crop_or_def [6; 1; 6; 1; 6; 2; 1] crop 3; P.after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 4; P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 4; P.crop_or_def [6; 1; 6; 1; 6; 2; 1] crop 4; P.after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 5;
  P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 5; P.crop_or_def [6; 1; 6; 1; 6; 2; 1] crop 5; P.after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 6; P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 6; P.crop_or_def [6; 1; 6; 1; 6; 2; 1] crop 6; P.after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 7;
  P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 7; P.crop_or_def [6; 1; 6; 1; 6; 2; 1] crop 7; P.all_after_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 2 8; front 1 []; front 2 [1]; front 6 [2; 1];
  front 1 [6; 2; 1]; front 6 [1; 6; 2; 1]; front 6 [6; 1; 6; 2; 1]; front 6 [6; 6; 1; 6; 2; 1]; P.visited_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 3; calm g false [6; 6; 6; 1; 6; 2; 1] crop 7 3;
  P.visited_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 4; P.after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 1; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 1; P.crop_or_def [6; 6; 6; 1; 6; 2; 1] crop 1; P.after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 2; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 2;
  P.crop_or_def [6; 6; 6; 1; 6; 2; 1] crop 2; P.after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 3; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 3; P.crop_or_def [6; 6; 6; 1; 6; 2; 1] crop 3; P.after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 4; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 4;
  P.crop_or_def [6; 6; 6; 1; 6; 2; 1] crop 4; P.after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 5; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 5; P.crop_or_def [6; 6; 6; 1; 6; 2; 1] crop 5; P.after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 6; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 6;
  P.crop_or_def [6; 6; 6; 1; 6; 2; 1] crop 6; P.after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 7; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 7; P.crop_or_def [6; 6; 6; 1; 6; 2; 1] crop 7; P.all_after_def g false [6; 6; 6; 1; 6; 2; 1] crop 7 4 8; front 1 [];
  front 2 [1]; front 6 [2; 1]; front 6 [6; 2; 1]; front 6 [6; 6; 2; 1]; front 6 [6; 6; 6; 2; 1]; front 6 [6; 6; 6; 6; 2; 1];
  P.visited_def g false [6; 1; 6; 1; 6; 2; 1] crop 7 5; calm g false [6; 6; 6; 6; 6; 2; 1] crop 7 5; P.visited_def g false [6; 6; 6; 6; 6; 2; 1] crop 7 1; P.visited_def g false [6; 6; 6; 6; 6; 2; 1] crop 7 2; calm g false [6; 6; 6; 6; 6; 2; 1] crop 7 2; P.visited_def g false [6; 6; 6; 6; 6; 2; 1] crop 7 3;
  calm g false [6; 6; 6; 6; 6; 2; 1] crop 7 3; P.visited_def g false [6; 6; 6; 6; 6; 2; 1] crop 7 4; calm g false [6; 6; 6; 6; 6; 2; 1] crop 7 4; P.visited_def g false [6; 6; 6; 6; 6; 2; 1] crop 7 5; calm g false [6; 6; 6; 6; 6; 2; 1] crop 7 5; P.visited_def g false [6; 6; 6; 6; 6; 2; 1] crop 7 6;
  calm g false [6; 6; 6; 6; 6; 2; 1] crop 7 6; P.first_says_def [6; 6; 6; 6; 6; 2; 1] crop; P.version_3_says_def g y crop 7;
  history_3_good_def { y; crop }; given g { y; crop } [6; 6; 6; 6; 6; 2; 1]

