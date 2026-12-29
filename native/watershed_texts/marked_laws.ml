(* Section 17, what 311 and 316 share: marked_spec.ml works out what marked_plain.ml says. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Plain
open Grid_plain
open Marked_plain
open Place_laws
open Rows_laws
open Grid_laws

(* A condition is [c] or, when a missing one fails, false. *)
let[@def] is_state_of (unknown : t) (c : condition) (s : cell) : bool @ ghost = ghost_ (s === over (if unknown = 1Z then 0Z else c.open_) (flag (is_true c)))
let (judged_is @ total) (unknown : t) (op : {op : t | 1Z <= op && op <= 6Z}) (up : t) (down : t) (e : exact) (c : {c : condition | c.open_ = e.lack && (c.open_ <> 0Z || c.met === satisfies op (e.top * down) (up * e.under))}) :
    {u : unit | is_state_of unknown c (judged unknown op up down e)} =
  as_value_def e; judged_def unknown op up down e; Pattern_spec.of_one_def op { Pattern_spec.up; down } (as_value e); Pattern_spec.compares_def op { Pattern_spec.up = e.top; down = e.under } { Pattern_spec.up; down }; holds_is op (e.top * down) (up * e.under);
  is_state_of_def unknown c (judged unknown op up down e); is_true_def c; flag_def (is_true c); let b = holds op (e.top * down) (up * e.under) in one_if_def b; known_def (one_if b); known_def 0Z; missing_def e.lack;
  let r = if unknown = 1Z then 0Z else c.open_ in over_def r (flag (is_true c)); missing_def r; known_def (flag (is_true c))
let (both_is @ total) (unknown : t) (c : condition) (d : condition) (s : {s : cell | is_state_of unknown c s}) (s' : {s : cell | is_state_of unknown d s}) : {u : unit | both s s' === over (both_reason unknown c d) (flag (both_hold c d))} =
  is_state_of_def unknown c s; is_state_of_def unknown d s'; both_def s s'; both_reason_def unknown c d; both_hold_def c d; is_true_def c; is_true_def d; is_false_def c; is_false_def d; let l = [ s; s' ] in Pattern_spec.pattern_state_def l;
  Pattern_spec.some_fails_def l; Pattern_spec.some_fails_def [ s' ]; Pattern_spec.some_fails_def []; first_missing_def l; first_missing_def [ s' ]; first_missing_def []; num_def s; num_def s'; or_else_def c.open_ d.open_;
  let rc = if unknown = 1Z then 0Z else c.open_ in let rd = if unknown = 1Z then 0Z else d.open_ in over_def rc (flag (is_true c)); over_def rd (flag (is_true d)); missing_def rc; missing_def rd; known_def (flag (is_true c)); known_def (flag (is_true d));
  flag_def true; flag_def false; let r = both_reason unknown c d in over_def r (flag (both_hold c d)); missing_def r; known_def 0Z; known_def 1Z; let f = first_missing l in over_def f 1Z; missing_def f

(* The pairs of states and areas are the parts. *)
let[@def] is_part (e : pair) (x : part) : bool @ ghost = ghost_ (gap_of e = x.lack_ && (x.lack_ <> 0Z || (num e.x = flag x.marked && num e.y = x.area && 0Z <= x.area)))
let[@def] rec are_parts (l : pair list) (m : part list) : bool @ ghost = ghost_ (match l, m with [], [] -> true | e :: l, x :: m -> is_part e x && are_parts l m | _ -> false)
let rec (parts_sum @ total) (l : pair list) (m : {m : part list | are_parts l m}) :
    {u : unit | used_pairs l = used_parts m && 0Z <= used_parts m && first_gap_of l = first_unused m && product_sum l = marked_area m && y_sum l = used_area m} =
  are_parts_def l m; used_pairs_def l; used_parts_def m; first_gap_of_def l; first_unused_def m; product_sum_def l; marked_area_def m; y_sum_def l; used_area_def m; one_if_def true; one_if_def false; flag_def true; flag_def false;
  match l, m with e :: l, x :: m -> is_part_def e x; or_else_def x.lack_ (first_unused m); parts_sum l m | _ -> ()
let (marked_put @ total) (gaps : t) (states : cell list) (areas : cell list) (m : {m : part list | are_parts (beside states areas) m}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_marked gaps states areas r) (marked_items gaps m items)} =
  let l = beside states areas in put_marked_def gaps states areas r; marked_items_def gaps m items; parts_sum l m; are_parts_def l m; total_of_def gaps l; mean_of_def gaps l; let why = why_pairs gaps l in why_pairs_def gaps l; parts_reason_def gaps m;
  answered_is why true (product_sum l) 1Z; answered_is why (0Z < y_sum l) (product_sum l) (y_sum l); no_answer_if_def (not true); no_answer_if_def (used_area m <= 0Z); let s = or_else why (no_answer_if (used_area m <= 0Z)) in or_else_def why 0Z; or_else_def why (no_answer_if (used_area m <= 0Z));
  let mean = mean_of gaps l in let total = total_of gaps l in rounded_put 1_000_000Z mean s (marked_area m) (used_area m) r items; rounded_put 1Z total why (marked_area m) 1Z (put (rounded 1_000_000Z mean) r) (Figure (s, 1_000_000Z * marked_area m, used_area m) :: items)
