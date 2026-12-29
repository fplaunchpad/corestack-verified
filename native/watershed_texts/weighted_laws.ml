(* Section 17, entry 312: the answer of weighted_spec.ml is right by weighted_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Weighted_spec
open Plain
open Grid_plain
open Weighted_plain
open Place_laws
open Rows_laws
open Grid_laws

let (weighted_is @ total) (l : word list) (p : t) (k : {k : cell | is_at l p k}) (r : {r : cell | is_at l (p + 2Z) r}) (z : {z : cell | is_at l (p + 4Z) z}) :
    {u : unit | let t_ = weighted k r z in t_.lack = or_else (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z))) && (t_.lack <> 0Z || (t_.under = 6Z && t_.top = number_at l p + 2Z * number_at l (p + 2Z) + 3Z * number_at l (p + 4Z)))} =
  num_is l p k; num_is l (p + 2Z) r; num_is l (p + 4Z) z; let y0 = known 1Z in let y1 = known 2Z in let y2 = known 3Z in known_def 1Z; known_def 2Z; known_def 3Z; num_def y0; num_def y1; num_def y2; weighted_def k r z;
  let e0 = { x = k; y = y0 } in let e1 = { x = r; y = y1 } in let e2 = { x = z; y = y2 } in let l2 = [ e2 ] in let l1 = e1 :: l2 in let l0 = e0 :: l1 in
  gap_of_def e0; gap_of_def e1; gap_of_def e2; mean_of_def 0Z l0; why_pairs_def 0Z l0; first_gap_of_def l0; first_gap_of_def l1; first_gap_of_def l2; first_gap_of_def []; product_sum_def l0; product_sum_def l1; product_sum_def l2; product_sum_def [];
  y_sum_def l0; y_sum_def l1; y_sum_def l2; y_sum_def []; answered_def (why_pairs 0Z l0) (0Z < y_sum l0) (product_sum l0) (y_sum l0); or_else_def (why l (p + 2Z)) (why l (p + 4Z)); or_else_def (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z)))
let (drought_is @ total) (l : word list) (p : t) (r : {r : cell | is_at l (p + 2Z) r}) (z : {z : cell | is_at l (p + 4Z) z}) (b : t option list) (items : {i : item list | is_written b i}) :
    {u : unit | is_written (put (in_drought (number_at l 4Z) (number_at l 5Z) r z) b) (drought_item l p :: items)} =
  let weeks = number_at l 4Z in let edge = number_at l 5Z in num_is l (p + 2Z) r; num_is l (p + 4Z) z; in_drought_def weeks edge r z; drought_item_def l p; Drought_spec.group_of_def weeks edge r z; let g = Drought_spec.group_of weeks edge r z in
  let bad = number_at l (p + 2Z) + number_at l (p + 4Z) in let v = flag (weeks < bad || (weeks = bad && edge = 0Z)) in flag_def (weeks < bad || (weeks = bad && edge = 0Z)); one_if_def (g = 0Z); figure_is [ r; z ] true (one_if (g = 0Z)); no_answer_if_def (not true);
  first_missing_def [ r; z ]; first_missing_def [ z ]; first_missing_def []; let why_ = or_else (why l (p + 2Z)) (why l (p + 4Z)) in or_else_def (why l (p + 2Z)) (why l (p + 4Z)); or_else_def (first_missing [ r; z ]) 0Z;
  over_def why_ v; over_def why_ (one_if (g = 0Z)); whole_put why_ v (in_drought weeks edge r z) b items
let rec (weighted_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 3Z * n}) : {u : unit | is_written (put_weighted (number_at l 4Z) (number_at l 5Z) c) (weighted_items l p n)} =
  let weeks = number_at l 4Z in let edge = number_at l 5Z in put_weighted_def weeks edge c; weighted_items_def l p n; is_written_def [] []; stand_def l p c; count_def c;
  match c with
  | [] -> ()
  | k :: c1 -> stand_def l (p + 2Z) c1; count_def c1; (match c1 with [] -> () | r :: c2 -> stand_def l (p + 4Z) c2; count_def c2; (match c2 with [] -> () | z :: rest ->
    count_up rest; weighted_put l (p + 6Z) (n - 1Z) rest; let b = put_weighted weeks edge rest in let items = weighted_items l (p + 6Z) (n - 1Z) in drought_is l p r z b items; weighted_is l p k r z; weighted_item_def l p;
    rounded_put 10_000Z (weighted k r z) (or_else (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z)))) (number_at l p + 2Z * number_at l (p + 2Z) + 3Z * number_at l (p + 4Z)) 6Z (put (in_drought weeks edge r z) b) (drought_item l p :: items)))
[@@decreases n]

let (weighted_told @ total) (l : word list) : {u : unit | let a = weighted_reply l in settled (grid_question l 6Z 0Z 3Z) (weighted_argument l) (yearly_size l) (weighted_range l) (weighted_says l a) a} =
  let a = weighted_reply l in settled_def (grid_question l 6Z 0Z 3Z) (weighted_argument l) (yearly_size l) (weighted_range l) (weighted_says l a) a;
  weighted_reply_def l; grid_question_def l 6Z 0Z 3Z; weighted_argument_def l; yearly_size_def l; weighted_range_def l; weighted_says_def l a; answer_is a; watershed_size_def l 0Z 3Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 6Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 0Z 3Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 100Z; argument_is l 5Z 0Z 1Z;
    if grid_question l 6Z 0Z 3Z && not (weighted_argument l) && not (yearly_size l) then begin
      not_less w y; let _ : {u : unit | w * (0Z + y * 3Z) = 3Z * (w * y)} = () in let cells = cells_of rest in cells_are l 6Z (3Z * (w * y)) 0Z 100Z;
      if weighted_range l then () else begin weighted_put l 6Z (w * y) cells; size_def a; size_up (tail a 1Z); written_shows a 1Z (weighted_items l 6Z (w * y)) end end
    else ()
  | _ -> ()
let (weighted_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && weighted_says l a}) (b : {b : t option list | gives b 0Z 0Z && weighted_says l b}) : {u : unit | a === b} =
  weighted_says_def l a; weighted_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (weighted_items l 6Z (number_at l 2Z * number_at l 3Z))
