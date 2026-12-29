(* Section 17, entry 300: the answer of advice_spec.ml is right by advice_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Advice_spec
open Plain
open Grid_plain
open Marked_plain
open Advice_plain
open Place_laws
open Rows_laws
open Grid_laws
open Marked_laws

let (five_of @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) :
    {u : unit | match c with
      | a :: b :: k :: r :: z :: rest -> is_at l p a && is_at l (p + 2Z) b && is_at l (p + 4Z) k && is_at l (p + 6Z) r && is_at l (p + 8Z) z && stand l (p + 10Z) rest && count c = 5Z + count rest && 0Z <= count rest
      | _ -> 0Z <= count c && count c < 5Z} =
  stand_def l p c; count_def c;
  match c with [] -> () | _ :: c -> stand_def l (p + 2Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 4Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 6Z) c; count_def c;
    (match c with [] -> () | _ :: c -> stand_def l (p + 8Z) c; count_def c; (match c with [] -> () | _ :: c -> count_up c))))
(* Three known cells add up, and the first missing one decides otherwise. *)
let (three_add @ total) (l : word list) (p : t) (k : {k : cell | is_at l p k}) (r : {r : cell | is_at l (p + 2Z) r}) (z : {z : cell | is_at l (p + 4Z) z}) :
    {u : unit | let t_ = total_of 0Z (single [ k; r; z ]) in t_.lack = or_else (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z))) && t_.under = 1Z && (t_.lack <> 0Z || t_.top = number_at l p + number_at l (p + 2Z) + number_at l (p + 4Z))} =
  num_is l p k; num_is l (p + 2Z) r; num_is l (p + 4Z) z; let one = known 1Z in known_def 1Z; num_def one;
  let e0 = { x = k; y = one } in let e1 = { x = r; y = one } in let e2 = { x = z; y = one } in single_def [ k; r; z ]; single_def [ r; z ]; single_def [ z ]; single_def []; let l2 = [ e2 ] in let l1 = e1 :: l2 in let l0 = e0 :: l1 in
  gap_of_def e0; gap_of_def e1; gap_of_def e2; total_of_def 0Z l0; why_pairs_def 0Z l0; first_gap_of_def l0; first_gap_of_def l1; first_gap_of_def l2; first_gap_of_def []; product_sum_def l0; product_sum_def l1; product_sum_def l2; product_sum_def [];
  answered_def (why_pairs 0Z l0) true (product_sum l0) 1Z; or_else_def (why l (p + 2Z)) (why l (p + 4Z)); or_else_def (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z)))
let (above_put @ total) (limit : t) (e : exact) (reason : t) (v : {v : t | e.lack = reason && (reason <> 0Z || (e.under = 1Z && e.top = v))}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (is_above limit e) r) (Figure (reason, flag (limit < v), 1Z) :: items)} =
  is_above_def limit e; let c = { open_ = reason; met = limit < v } in satisfies_def 3Z (e.top * 1Z) (limit * e.under); judged_is 0Z 3Z limit 1Z e c; is_state_of_def 0Z c (judged 0Z 3Z limit 1Z e); is_true_def c;
  over_def reason (flag (is_true c)); over_def reason (flag (limit < v)); whole_put reason (flag (limit < v)) (is_above limit e) r items

let rec (sums_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 5Z * n}) : {u : unit | is_written (put_crop_sums c) (crop_sum_items l p n)} =
  five_of l p c; put_crop_sums_def c; crop_sum_items_def l p n; is_written_def [] [];
  match c with
  | _ :: _ :: one :: two :: three :: rest ->
    sums_put l (p + 10Z) (n - 1Z) rest; crop_sum_def one two three; three_add l (p + 4Z) one two three; crops_reason_def l p; crops_share_def l p; rounded_put 1Z (crop_sum one two three) (crops_reason l p) (crops_share l p) 1Z (put_crop_sums rest) (crop_sum_items l (p + 10Z) (n - 1Z))
  | _ -> ()
[@@decreases n]
let rec (advice_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 5Z * n}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_advice (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) c r) (advice_items l p n items)} =
  let trees = number_at l 4Z in let shrubs = number_at l 5Z in let farms = number_at l 6Z in five_of l p c; put_advice_def trees shrubs farms c r; advice_items_def l p n items;
  match c with
  | a :: b :: one :: two :: three :: rest ->
    advice_put l (p + 10Z) (n - 1Z) rest r items; crop_sum_def one two three; three_add l (p + 4Z) one two three; crops_reason_def l p; crops_share_def l p; num_is l p a; num_is l (p + 2Z) b; exactly_def a; exactly_def b;
    let e = crop_sum one two three in let r3 = put_advice trees shrubs farms rest r in let i3 = advice_items l (p + 10Z) (n - 1Z) items in above_put farms e (crops_reason l p) (crops_share l p) r3 i3; let r2 = put (is_above farms e) r3 in
    let i2 = Figure (crops_reason l p, flag (farms < crops_share l p), 1Z) :: i3 in above_put shrubs (exactly b) (why l (p + 2Z)) (number_at l (p + 2Z)) r2 i2; let r1 = put (is_above shrubs (exactly b)) r2 in
    above_put trees (exactly a) (why l p) (number_at l p) r1 (Figure (why l (p + 2Z), flag (shrubs < number_at l (p + 2Z)), 1Z) :: i2)
  | _ -> ()
[@@decreases n]

let (advice_told @ total) (l : word list) : {u : unit | let a = advice_reply l in settled (grid_question l 7Z 5Z 0Z) (advice_argument l) (once_size l) (advice_range l) (advice_says l a) a} =
  let a = advice_reply l in settled_def (grid_question l 7Z 5Z 0Z) (advice_argument l) (once_size l) (advice_range l) (advice_says l a) a;
  advice_reply_def l; grid_question_def l 7Z 5Z 0Z; advice_argument_def l; once_size_def l; advice_range_def l; advice_says_def l a; answer_is a; watershed_size_def l 5Z 0Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 7Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 5Z 0Z w y rest; has_no_years_def w y; outside_def 1Z w 100_000Z;
    argument_is l 4Z 0Z 1_000_000Z; argument_is l 5Z 0Z 1_000_000Z; argument_is l 6Z 0Z 1_000_000Z;
    if grid_question l 7Z 5Z 0Z && not (advice_argument l) && not (once_size l) then begin
      let cells = cells_of rest in cells_are l 7Z (5Z * w) 0Z 1_000_000Z;
      if advice_range l then () else begin
        sums_put l 7Z w cells; let r = put_crop_sums cells in let items = crop_sum_items l 7Z w in advice_put l 7Z w cells r items; size_def a; size_up (tail a 1Z); written_shows a 1Z (advice_items l 7Z w items) end end
    else ()
  | _ -> ()
let (advice_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && advice_says l a}) (b : {b : t option list | gives b 0Z 0Z && advice_says l b}) : {u : unit | a === b} =
  advice_says_def l a; advice_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (advice_items l 7Z (number_at l 2Z) (crop_sum_items l 7Z (number_at l 2Z)))
