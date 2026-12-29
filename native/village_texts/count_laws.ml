(* Section 12, the different stresses of all watersheds and of each, and section 15, the works by status, by the places of the lines. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws

(* {1 Section 12} *)

(* The numbers of the stresses that count: with [w] = 0 of all lines, else of those that list the watershed. *)
let[@def transparent] chosen (w : t) (xs : line list) : t list = if w = 0Z then stresses xs else stresses_in w xs
let (stress_is @ total) (l : word list) (w : t) (p : t) (xs : {xs : line list | lines_stand l p 2Z 1Z xs}) :
    {u : unit | match xs with [] -> how_many xs = 0Z && chosen w xs === []
      | x :: r -> how_many xs = 1Z + how_many r && 0Z <= how_many r && lines_stand l (behind_line l p 2Z 1Z) 2Z 1Z r && chosen w xs === (if is_stress_in l w p then number_at l p :: chosen w r else chosen w r)} =
  first_line l p 2Z 1Z xs; stresses_def xs; stresses_in_def w xs;
  match xs with
  | [] -> ()
  | x :: _ ->
    line_stands_def l p 2Z 1Z x; key_is l p 2Z 1Z x; field_at l p x.nums 1Z; is_stress_def x; entries_def x; is_stress_in_def l w p; bag_stands_def l (p + 2Z) x.one;
    (match x.one with Blank -> is_among_def l w (p + 3Z) (p + 3Z); is_in_def w [] | Full a -> among_is l w (p + 3Z) a)
let rec (once_is @ total) (l : word list) (w : t) (v : t) (p : t) (xs : {xs : line list | lines_stand l p 2Z 1Z xs}) : {u : unit | once_more l w v p (how_many xs) === is_in v (chosen w xs)} =
  stress_is l w p xs; once_more_def l w v p (how_many xs); is_in_def v (chosen w xs); match xs with [] -> () | _ :: r -> once_is l w v (behind_line l p 2Z 1Z) r
let rec (stresses_are @ total) (l : word list) (w : t) (p : t) (xs : {xs : line list | lines_stand l p 2Z 1Z xs}) : {u : unit | stresses_at l w p (how_many xs) = different (chosen w xs)} =
  stress_is l w p xs; stresses_at_def l w p (how_many xs); different_def (chosen w xs);
  match xs with [] -> () | _ :: r -> let next = behind_line l p 2Z 1Z in stresses_are l w next r; once_is l w (number_at l p) next r; one_if_def (not (is_in (number_at l p) (chosen w r)))
let[@def] has_patterns (l : word list) (layer : layer) : bool @ ghost = ghost_ (layer_stands l 6Z 2Z 1Z layer && line_count l 6Z = how_many (lines_in layer))
let (one_figure @ total) (l : word list) (layer : {x : layer | has_patterns l x}) (w : t) :
    {u : unit | let f = (match layer with Absent -> missing 1Z | Lines xs -> known (different (chosen w xs))) in let reason = if number_at l 6Z = 0Z then 1Z else 0Z in f.why = reason && f.v = (if reason = 0Z then stresses_at l w 8Z (line_count l 6Z) else gone ())} =
  has_patterns_def l layer; layer_stands_def l 6Z 2Z 1Z layer; lines_in_def layer; missing_def 1Z; match layer with Absent -> () | Lines xs -> stresses_are l w 8Z xs; known_def (different (chosen w xs))
let rec (watersheds_told @ total) (l : word list) (layer : {x : layer | has_patterns l x}) (w : {w : t | 1Z <= w}) (a : t list) (o : {o : t | is_tail a o (each_watershed layer w (number_at l 1Z))}) : {u : unit | patterns_say l w a o} =
  let last = number_at l 1Z in each_watershed_def layer w last; patterns_say_def l w a o; is_tail_def a o [];
  if w <= last then begin
    one_figure l layer w; let f = (match layer with Absent -> missing 1Z | Lines xs -> known (different (stresses_in w xs))) in
    figure_told a o f (each_watershed layer (w + 1Z) last) (if number_at l 6Z = 0Z then 1Z else 0Z) (stresses_at l w 8Z (line_count l 6Z)); watersheds_told l layer (w + 1Z) a (o + 2Z) end
  else ()
[@@decreases if w <= number_at l 1Z then number_at l 1Z - w + 1Z else 0Z]
let (patterns_told @ total) (l : word list) (layer : {x : layer | has_patterns l x && 0Z <= number_at l 1Z}) (a : t list) (o : {o : t | is_tail a o (patterns_answer layer (number_at l 1Z))}) : {u : unit | patterns_say l 0Z a o} =
  let last = number_at l 1Z in patterns_answer_def layer last; patterns_say_def l 0Z a o; one_figure l layer 0Z; let f = (match layer with Absent -> missing 1Z | Lines xs -> known (different (stresses xs))) in
  figure_told a o f (each_watershed layer 1Z last) (if number_at l 6Z = 0Z then 1Z else 0Z) (stresses_at l 0Z 8Z (line_count l 6Z)); watersheds_told l layer 1Z a (o + 2Z)

(* {1 Section 15} *)

(* Each record says with 1 or 0 whether it is left out. *)
let[@def] rec are_works (xs : line list) : bool = match xs with [] -> true | x :: r -> (field x.nums 2Z = 0Z || field x.nums 2Z = 1Z) && are_works r
let rec (works_right @ total) (last : t) (xs : {xs : line list | lines_right 15Z 1Z last xs}) (l : word list) (p : {p : t | lines_stand l p 3Z 0Z xs}) : {u : unit | are_works xs} =
  first_line l p 3Z 0Z xs; lines_right_def 15Z 1Z last xs; are_works_def xs;
  match xs with
  | [] -> ()
  | x :: r ->
    works_right last r l (behind_line l p 3Z 0Z); let a = x.nums in length_def a; field_def a 2Z; numbers_right_def 15Z 1Z 0Z a;
    (match a with [] -> () | _ :: a -> length_def a; field_def a 1Z; numbers_right_def 15Z 1Z 1Z a; (match a with [] -> () | _ :: a -> length_def a; field_def a 0Z; numbers_right_def 15Z 1Z 2Z a;
      (match a with [] -> () | v :: _ -> range_of_def 15Z 1Z 2Z; fits_def (range_of 15Z 1Z 2Z) v; from_to_def 0Z v 1Z)))
let (work_is @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 3Z 0Z xs && are_works xs}) :
    {u : unit | match xs with [] -> how_many xs = 0Z
      | x :: r -> how_many xs = 1Z + how_many r && 0Z <= how_many r && lines_stand l (p + 3Z) 3Z 0Z r && are_works r && key x = number_at l p && field x.nums 1Z = number_at l (p + 1Z) && field x.nums 2Z = number_at l (p + 2Z) && (number_at l (p + 2Z) = 0Z || number_at l (p + 2Z) = 1Z)} =
  first_line l p 3Z 0Z xs; are_works_def xs; match xs with [] -> () | x :: _ -> line_stands_def l p 3Z 0Z x; key_is l p 3Z 0Z x; field_at l p x.nums 1Z; field_at l p x.nums 2Z
let rec (one_status @ total) (l : word list) (side : t) (s : t) (p : t) (xs : {xs : line list | lines_stand l p 3Z 0Z xs && are_works xs}) : {u : unit | with_status l side s s p (how_many xs) = counted side s xs} =
  work_is l p xs; with_status_def l side s s p (how_many xs); counted_def side s xs; match xs with [] -> () | x :: r -> is_counted_def side s x; one_if_def (is_counted side s x); one_status l side s (p + 3Z) r
let rec (more_status @ total) (l : word list) (side : t) (low : t) (high : {h : t | low < h}) (p : t) (m : t) : {u : unit | with_status l side low high p m = with_status l side low low p m + with_status l side (low + 1Z) high p m} =
  with_status_def l side low high p m; with_status_def l side low low p m; with_status_def l side (low + 1Z) high p m; if m <= 0Z then () else more_status l side low high (p + 3Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let rec (outs_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 3Z 0Z xs && are_works xs}) : {u : unit | outs l p (how_many xs) = left_out xs} =
  work_is l p xs; outs_def l p (how_many xs); left_out_def xs; match xs with [] -> () | x :: r -> one_if_def (field x.nums 2Z = 1Z); outs_are l (p + 3Z) r

let[@def] are_all_works (l : word list) (xs : line list) : bool @ ghost = ghost_ (lines_stand l 8Z 3Z 0Z xs && are_works xs && number_at l 7Z = how_many xs && 0Z <= number_at l 1Z && number_at l 1Z <= 2Z)
let (side_told @ total) (l : word list) (side : t) (xs : {xs : line list | are_all_works l xs}) (a : t list) (o : t) (rest : {r : t list | is_tail a o (side_numbers (number_at l 1Z) side xs r)}) : {u : unit | side_says l side a o && is_tail a (o + 6Z) rest} =
  let as_ = number_at l 1Z in let m1 = how_many xs in are_all_works_def l xs; side_numbers_def as_ side xs rest; side_says_def l side a o;
  let n1 = counted side 1Z xs in let n2 = counted side 2Z xs in let n3 = counted side 3Z xs in let n4 = counted side 4Z xs in let n5 = counted side 5Z xs in let none = counted side (m ()) xs in
  one_status l side 1Z 8Z xs; one_status l side 2Z 8Z xs; one_status l side 3Z 8Z xs; one_status l side 4Z 8Z xs; one_status l side 5Z 8Z xs; one_status l side (m ()) 8Z xs;
  more_status l side 2Z 3Z 8Z m1; more_status l side 2Z 5Z 8Z m1; more_status l side 3Z 5Z 8Z m1; more_status l side 4Z 5Z 8Z m1;
  submitted_def as_ n2 n3 n4 n5; let s = submitted as_ n2 n3 n4 n5 in
  let r5 = none :: rest in let r4 = n5 :: r5 in let r3 = n4 :: r4 in let r2 = n3 :: r3 in
  one_told a o n1 (s :: r2); one_told a (o + 1Z) s r2; one_told a (o + 2Z) n3 r3; one_told a (o + 3Z) n4 r4; one_told a (o + 4Z) n5 r5; one_told a (o + 5Z) none rest
let (status_told @ total) (l : word list) (xs : {xs : line list | are_all_works l xs}) (a : t list) (o : {o : t | o = 1Z && is_tail a o (status_answer (number_at l 1Z) xs)}) : {u : unit | records_say l a} =
  let n = left_out xs in are_all_works_def l xs; status_answer_def (number_at l 1Z) xs; records_say_def l a; outs_are l 8Z xs;
  side_told l 1Z xs a 1Z (side_numbers (number_at l 1Z) 2Z xs [ n ]); side_told l 2Z xs a 7Z [ n ]; one_told a 13Z n []; is_tail_def a 14Z []
