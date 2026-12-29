(* Sections 3 and 7: the second statement says what the definition says. *)
open Bigint
open Basic_spec
open Land_spec
open Plain
open Plain_land
open Plain_laws

(* {1 Section 3} *)

(* A pixel with a class is seen in one of the classes up to [k], when its class is one of them. *)
let rec (seen_more @ total) (k : {k : t | 0Z <= k}) (v : t option) (l : t option list) :
    {u : unit | seen_up_to k (v :: l) = seen_up_to k l + (match v with None -> 0Z | Some c -> yes (1Z <= c && c <= k))} =
  seen_up_to_def k (v :: l); seen_up_to_def k l; times_seen_def k (v :: l); yes_def true; yes_def false; if k <= 0Z then () else seen_more (k - 1Z) v l
[@@decreases k]
let rec (crops_more @ total) (k : {k : t | 0Z <= k}) (crops : t list) (v : t option) (l : t option list) :
    {u : unit | crops_up_to k crops (v :: l) = crops_up_to k crops l + (match v with None -> 0Z | Some c -> yes (1Z <= c && c <= k && one_of c crops))} =
  crops_up_to_def k crops (v :: l); crops_up_to_def k crops l; times_seen_def k (v :: l); yes_def true; yes_def false; if k <= 0Z then () else crops_more (k - 1Z) crops v l
[@@decreases k]
let rec (none_seen @ total) (k : t) (crops : t list) : {u : unit | seen_up_to k [] = 0Z && crops_up_to k crops [] = 0Z} =
  seen_up_to_def k []; crops_up_to_def k crops []; times_seen_def k []; if k <= 0Z then () else none_seen (k - 1Z) crops
[@@decreases if k <= 0Z then 0Z else k]
let rec (counts_are @ total) (crops : t list) (l : {l : t option list | known_from_to 1Z 13Z l}) : {u : unit | seen_up_to 13Z l = known_count l && crops_up_to 13Z crops l = count_in crops l && 0Z <= known_count l} =
  known_from_to_def 1Z 13Z l; known_count_def l; count_in_def crops l; none_seen 13Z crops; yes_def true; yes_def false; one_if_def true; one_if_def false;
  match l with [] -> () | v :: rest -> maybe_from_to_def 1Z v 13Z; counts_are crops rest; seen_more 13Z v rest; crops_more 13Z crops v rest; (match v with None -> () | Some c -> from_to_def 1Z c 13Z; one_of_is c crops)
let (cell_told @ total) (over : t) (crops : t list) (l : {l : t option list | known_from_to 1Z 13Z l}) (more : t list) :
    {u : unit | let a = count_in crops l in let b = known_count l in follow (cell_said over crops l) more === long_ l :: b :: maybe_written (share_of a b) (one_if (is_kept over a b) :: more)} =
  let a = count_in crops l in let b = known_count l in counts_are crops l; cell_said_def over crops l; share_of_def a b; is_kept_def over a b; amount_is l; yes_is (is_kept over a b);
  (if b = 0Z then () else rounded_is (1_000_000Z * a) b); let last = [ one_if (is_kept over a b) ] in let m = maybe_said (share_of a b) in
  follow_def (cell_said over crops l) more; follow_def (b :: follow m last) more; follow_join m last more; follow_def last more; follow_def [] more; maybe_is (share_of a b) (follow last more)
let rec (crops_told @ total) (over : t) (crops : t list) (cells : {l : t option list list | rows_from_to 1Z 13Z l}) : {u : unit | crops_said over crops cells === crops_answer over crops cells} =
  crops_said_def over crops cells; crops_answer_def over crops cells; rows_from_to_def 1Z 13Z cells;
  match cells with [] -> () | l :: rest -> crops_told over crops rest; cell_told over crops l (crops_answer over crops rest)
let (crops_refused @ total) (over : t) (crops : t list) (cells : t option list list) : {u : unit | first_reason (crops_reasons over crops cells) === Question_spec.crops_refusal over crops cells} =
  crops_reasons_def over crops cells; Question_spec.crops_refusal_def over crops cells; reasons_end ();
  let r4 = { given_out = [ 33Z ]; holds_ = one_row_out 1Z 13Z cells } in let r3 = { given_out = [ 32Z ]; holds_ = some_out 1Z 13Z crops } in let r2 = { given_out = [ 31Z ]; holds_ = out 0Z over 1_000Z } in
  first_reason_def [ r4 ]; first_reason_def [ r3; r4 ]; first_reason_def [ r2; r3; r4 ]; first_reason_def (crops_reasons over crops cells);
  amount_is cells; amount_all_is cells; out_is 0Z over 1_000Z; some_out_is 1Z 13Z crops; one_row_out_is 1Z 13Z cells

(* {1 Section 7} *)

let rec (soil_kept @ total) (wanted : t list) (l : t option list) (m : t option list) (more : t list) : {u : unit | maybes_written (soil_said_values wanted l m) more === soil_values wanted l m more} =
  soil_said_values_def wanted l m; soil_values_def wanted l m more; maybes_written_def (soil_said_values wanted l m) more;
  match l, m with v :: k, c :: n -> soil_kept wanted k n more; value_said_def wanted v c; is_wanted_land_def wanted c; soil_case_def wanted v c; (match c with None -> () | Some c -> one_of_is c wanted) | _ -> ()
let rec (soil_counts @ total) (wanted : t list) (l : t option list) (m : {m : t option list | long_ l = long_ m}) :
    {u : unit | let a = soil_count wanted 1Z l m in let b = soil_count wanted 2Z l m in let c = soil_count wanted 3Z l m in let d = soil_count wanted 4Z l m in let e = soil_count wanted 5Z l m in
      known_ones (soil_said_values wanted l m) = a && wanted_pixels wanted m = a + b && known_ones l = a + c + d && values_without_class l m = d && amount l = a + b + c + d + e} =
  soil_count_def wanted 1Z l m; soil_count_def wanted 2Z l m; soil_count_def wanted 3Z l m; soil_count_def wanted 4Z l m; soil_count_def wanted 5Z l m;
  let k = soil_said_values wanted l m in soil_said_values_def wanted l m; known_ones_def k; known_ones_def l; wanted_pixels_def wanted m; values_without_class_def l m; amount_def l; long__def l; long__def m; amount_is l; amount_is m;
  yes_def true; yes_def false; one_if_def true; one_if_def false;
  match l, m with
  | v :: j, c :: n -> soil_counts wanted j n; value_said_def wanted v c; is_wanted_land_def wanted c; soil_case_def wanted v c; (match c with None -> () | Some c -> one_of_is c wanted)
  | [], [] -> ()
  | _ :: j, [] -> amount_is j
  | [], _ :: n -> amount_is n
let (soil_told @ total) (wanted : t list) (l : t option list) (m : {m : t option list | long_ l = long_ m}) : {u : unit | soil_said wanted l m === soil_answer wanted l m} =
  soil_said_def wanted l m; soil_answer_def wanted l m; soil_counts wanted l m;
  let more = [ soil_count wanted 1Z l m; soil_count wanted 2Z l m; soil_count wanted 3Z l m; soil_count wanted 4Z l m; soil_count wanted 5Z l m ] in maybes_is (soil_said_values wanted l m) more; soil_kept wanted l m more
let (soil_refused @ total) (wanted : t list) (l : t option list) (m : t option list) : {u : unit | first_reason (soil_reasons wanted l m) === Question_spec.soil_refusal wanted l m} =
  soil_reasons_def wanted l m; Question_spec.soil_refusal_def wanted l m; reasons_end ();
  let r5 = { given_out = [ 74Z ]; holds_ = one_out (-1_000_000_000_000Z) 1_000_000_000_000Z l } in let r4 = { given_out = [ 73Z ]; holds_ = one_out 1Z 13Z m } in let r3 = { given_out = [ 72Z ]; holds_ = some_out 1Z 13Z wanted } in
  let r2 = { given_out = [ 71Z ]; holds_ = amount l <> amount m } in
  first_reason_def [ r5 ]; first_reason_def [ r4; r5 ]; first_reason_def [ r3; r4; r5 ]; first_reason_def [ r2; r3; r4; r5 ]; first_reason_def (soil_reasons wanted l m);
  amount_is l; amount_is m; some_out_is 1Z 13Z wanted; one_out_is 1Z 13Z m; one_out_is (-1_000_000_000_000Z) 1_000_000_000_000Z l
