(* A question is refused by the definition exactly when the second statement refuses it, with the same name. *)
open Bigint
open Common_plain
open Asked_spec
open Asking_spec
open Limits_spec
open Plain_limits
open Plain_range
open Range_laws

(* What the proofs need of a question that is not refused. *)
let[@def] is_measured (r : rain_asked) : bool =
  is_sound_rain r && amount_of r.cells <= 1_000Z && amount_of r.past <= 200Z && not (bad_rain r.days) && not (bad_weight r.cells) && not (bad_scale r.rain_scale) && r.rain_scale.a <= 1_000Z * r.rain_scale.b
let[@def] is_accepted (n : ask) : bool = match n with Score r -> is_measured r | Area q -> is_measured q.each && 1Z <= q.fine && q.fine <= 1_000Z
let (rain_measured @ total) (r : rain_asked) : {u : unit | Range_spec.rain_refusal r <> 0Z || is_measured r} =
  rain_refused r; rain_checks_def r; is_measured_def r; off_def 1Z (amount_of r.cells) 1_000Z; off_def 1Z (amount_of r.past) 200Z;
  match rain_checks r with
  | [ a; b; c; d; e; f; g ] ->
    first_reason_def [ a; b; c; d; e; f; g ]; first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
  | _ -> ()
let (limits_are @ total) (n : ask) : {u : unit | refusal_of n = first_reason (checks_for n) && (refusal_of n <> 0Z || is_accepted n)} =
  refusal_of_def n; checks_for_def n; is_accepted_def n;
  match n with
  | Score r -> rain_refused r; rain_measured r
  | Area q -> let c = { code = 19Z; holds_ = off 1Z q.fine 1_000Z } in rain_refused q.each; rain_measured q.each; rain_named q.each; reason_behind (rain_checks q.each) [ c ]; first_reason_def [ c ]; first_reason_def []; off_def 1Z q.fine 1_000Z
