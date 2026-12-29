(* A question is refused by the definition exactly when the second statement refuses it, with the same number. *)
open Bigint
open Asked_spec
open Range_spec
open Common_plain
open Plain_range
open Pair_laws
open Index_laws

let (is_there @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (off low v high)} = in__def low v high; off_def low v high
let rec (values_are @ total) (l : t option list) : {u : unit | values_in l === not (bad_balance l)} =
  values_in_def l; bad_balance_def l; match l with [] -> () | v :: r -> (match v with Some v -> is_there (-1_000_000_000Z) v 1_000_000_000Z | None -> ()); values_are r
let (length_is @ total) (q : question) : {u : unit | is_length (many q.balance) === not (off 1Z (years q) 200Z || amount_of q.balance <> 12Z * years q + 6Z)} =
  let n = amount_of q.balance in many_is q.balance; is_length_def n; years_def q; is_there 1Z (years q) 200Z; off_def 1Z (years q) 200Z; in__def 18Z n 2_406Z;
  let _ : {u : unit | n - 6Z = 12Z * ((n - 6Z) / 12Z) + (n - 6Z) mod 12Z && 0Z <= (n - 6Z) mod 12Z && (n - 6Z) mod 12Z < 12Z && n = 12Z * (n / 12Z) + n mod 12Z && 0Z <= n mod 12Z && n mod 12Z < 12Z} = () in ()
let (refused_is @ total) (q : question) : {u : unit | refusal_of q = first_reason (checks_of q) && (refusal_of q <> 0Z || is_sound q)} =
  refusal_of_def q; checks_of_def q; is_sound_def q; length_is q; values_are q.balance; is_there 1Z q.first 9_000Z; is_there 1Z q.since 9_999Z; is_there 1Z q.until 9_999Z; is_there 4Z q.least 200Z; is_there 1Z q.scale.a 1_000Z; is_there 1Z q.scale.b 1_000Z;
  off_def 1Z (years q) 200Z; off_def 4Z q.least 200Z; off_def 1Z q.scale.a 1_000Z; off_def 1Z q.scale.b 1_000Z;
  match checks_of q with
  | [ a; b; c; d; e; f ] -> first_reason_def [ a; b; c; d; e; f ]; first_reason_def [ b; c; d; e; f ]; first_reason_def [ c; d; e; f ]; first_reason_def [ d; e; f ]; first_reason_def [ e; f ]; first_reason_def [ f ]; first_reason_def []
  | _ -> ()
