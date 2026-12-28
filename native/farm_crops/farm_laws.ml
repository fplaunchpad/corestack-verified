(* The answers of question_spec.ml to section 3 are right by plain_answers.ml. *)
open Bigint
open Crop_spec
open First_laws
open Plain
open Plain_answers
open Read_laws

(* {1 The items of the records} *)

type place = {k : t | 1Z <= k}
let[@def transparent] records (l : t list) (k : t) : shape list = shapes_from l (5Z * k - 1Z) (number_at l 3Z - k + 1Z)
let[@def transparent] items (l : t list) : item option list = shape_items (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) (records l 1Z)
let[@def transparent] record_item (l : t list) (k : t) : item option =
  if is_left l k then Some { key = record l k 1Z; r1 = record l k 3Z; r2 = record l k 4Z; r3 = record l k 5Z; says = [] } else None
let rec (item_is @ total) (l : t list) (m : place) (k : {k : t | m <= k && k <= number_at l 3Z}) :
    {u : unit | item_at (shape_items (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) (records l m)) (k - m + 1Z) === record_item l k} =
  let cut = number_at l 1Z = 1Z in let drop = number_at l 2Z = 0Z in let p = 5Z * m - 1Z in let r = records l m in
  shapes_from_def l p (number_at l 3Z - m + 1Z); shape_items_def cut drop r; item_at_def (shape_items cut drop r) (k - m + 1Z); shape_at_def l p; shape_item_def cut drop (shape_at l p);
  is_left_def l k; is_cut_off_def l k; is_blank_def l k; record_def l k 1Z; record_def l k 2Z; record_def l k 3Z; record_def l k 4Z; record_def l k 5Z;
  if m < k then item_is l (m + 1Z) k else ()
[@@decreases k - m]
let rec (size_is @ total) (l : t list) (m : {m : place | m <= number_at l 3Z + 1Z}) : {u : unit | size (shape_items (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) (records l m)) = number_at l 3Z - m + 1Z} =
  let cut = number_at l 1Z = 1Z in let drop = number_at l 2Z = 0Z in let r = records l m in
  shapes_from_def l (5Z * m - 1Z) (number_at l 3Z - m + 1Z); shape_items_def cut drop r; size_def (shape_items cut drop r); if m <= number_at l 3Z then size_is l (m + 1Z) else ()
[@@decreases number_at l 3Z + 1Z - m]
let rec (all_are_fair @ total) (cut : bool) (drop : bool) (r : {r : shape list | Question_spec.values_right r}) : {u : unit | all_fair (shape_items cut drop r)} =
  Question_spec.values_right_def r; shape_items_def cut drop r; all_fair_def (shape_items cut drop r);
  match r with [] -> () | s :: rest ->
    shape_item_def cut drop s; Question_spec.value_right_def s; missing_def ();
    Question_spec.right_or_missing_def (-1_000_000_000_000Z) s.seen 1_000_000_000_000Z; Question_spec.right_or_missing_def 0Z s.sure 1_000_000_000_000_000_000Z; Question_spec.right_or_missing_def 0Z s.area 1_000_000_000_000_000_000Z;
    (match shape_item cut drop s with None -> () | Some a -> fair_def a); all_are_fair cut drop rest

(* {1 Which record is kept} *)

let rec (kept_is @ total) (l : t list) (k : {k : place | k <= number_at l 3Z && is_left l k}) (b : {b : item | record_item l k === Some b}) (j : place) :
    {u : unit | none_before (items l) b.key b k j === no_newer l k j} =
  let n = number_at l 3Z in none_before_def (items l) b.key b k j; no_newer_def l k j; size_is l 1Z;
  if j <= n then begin
    item_is l 1Z j; newer_def l j k; (match record_item l j with None -> () | Some a -> beats_def a j b k); kept_is l k b (j + 1Z) end else ()
[@@decreases let n = number_at l 3Z in if j <= n then n + 1Z - j else 0Z]
let rec (marks_right @ total) (l : {l : t list | all_fair (items l)}) (a : t list)
    (k : {k : place | k <= number_at l 3Z + 1Z}) (left : {r : item option list | r === from_place (items l) k}) (later : {r : t list | rest_at a k === before (marks (items l) left k) r}) :
    {u : unit | marks_are l a k && rest_at a (number_at l 3Z + 1Z) === later} =
  let i = items l in let n = number_at l 3Z in
  from_step i k; size_is l 1Z; marks_def i left k; before_def (marks i left k) later; marks_are_def l a k; step a k;
  if k <= n then begin
    item_is l 1Z k;
    (match record_item l k with None -> () | Some b -> taken_is i k b; kept_is l k b 1Z; ());
    marks_right l a (k + 1Z) (from_place i (k + 1Z)) later end else ()
[@@decreases number_at l 3Z + 1Z - k]

(* {1 The two numbers behind them} *)

let rec (earlier_is @ total) (l : t list) (k : t) (key : {v : t | v = record l k 1Z}) (j : {j : place | j <= number_at l 3Z + 1Z}) : {u : unit | so_far (items l) key 1Z j = earlier l k j} =
  so_far_def (items l) key 1Z j; earlier_def l k j; if 1Z < j then begin item_is l 1Z (j - 1Z); earlier_is l k key (j - 1Z) end else ()
[@@decreases j]
let rec (seconds_are @ total) (l : {l : t list | 0Z <= number_at l 3Z}) (k : place) : {u : unit | seconds (items l) 1Z k = second_records l k} =
  let n = number_at l 3Z in seconds_def (items l) 1Z k; second_records_def l k; size_is l 1Z;
  if k <= n then begin item_is l 1Z k; earlier_is l k (record l k 1Z) k; seconds_are l (k + 1Z) end else ()
[@@decreases let n = number_at l 3Z in if k <= n then n + 1Z - k else 0Z]
let rec (blanks_are @ total) (l : t list) (k : place) : {u : unit | without_number (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) (records l k) = blanks l k} =
  let n = number_at l 3Z in let r = records l k in without_number_def (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) r; blanks_def l k; shapes_from_def l (5Z * k - 1Z) (n - k + 1Z);
  if k <= n then begin shape_at_def l (5Z * k - 1Z); is_blank_def l k; is_cut_off_def l k; record_def l k 1Z; record_def l k 2Z; blanks_are l (k + 1Z) end else ()
[@@decreases let n = number_at l 3Z in if k <= n then n + 1Z - k else 0Z]

(* The answer from its number 1 on. *)
let (farms_right @ total) (l : {l : t list | 0Z <= number_at l 3Z && Question_spec.values_right (records l 1Z)}) (a : {a : t list | let i = items l in
      rest_at a 1Z === before (marks i i 1Z) [ with_more i; without_number (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) (records l 1Z) ]}) :
    {u : unit | let n = number_at l 3Z in amount a = n + 3Z && marks_are l a 1Z && number_at a (n + 1Z) = second_records l 1Z && number_at a (n + 2Z) = blanks l 1Z} =
  let i = items l in let n = number_at l 3Z in let more = with_more i in let blank = without_number (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) (records l 1Z) in
  all_are_fair (number_at l 1Z = 1Z) (number_at l 2Z = 0Z) (records l 1Z); from_place_def i 1Z; marks_right l a 1Z i [ more; blank ];
  with_more_is i 1Z; seconds_are l 1Z; blanks_are l 1Z; step a (n + 1Z); step a (n + 2Z); step a (n + 3Z)
