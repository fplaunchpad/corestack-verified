(* The refusals a second time: what is wrong with a question, in the order in which it is said. Nothing of range_spec.ml is used. *)
open Bigint
open Asked_spec
open Common_plain

let[@def] off (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def] rec amount_of (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: r -> amount_of r + 1Z
(* The whole years, which the last six months follow. *)
let[@def] years (q : question) : t = (amount_of q.balance - 6Z) / 12Z
let[@def] rec bad_balance (l : t option list) : bool = match l with [] -> false | v :: r -> (match v with Some v -> off (-1_000_000_000Z) v 1_000_000_000Z | None -> false) || bad_balance r
let[@def] checks_of (q : question) : check list =
  [ { code = 11Z; holds_ = off 1Z (years q) 200Z || amount_of q.balance <> 12Z * years q + 6Z };
    { code = 12Z; holds_ = off 1Z q.first 9_000Z || off 1Z q.since 9_999Z || off 1Z q.until 9_999Z || q.until < q.since };
    { code = 13Z; holds_ = bad_balance q.balance };
    { code = 14Z; holds_ = off 4Z q.least 200Z };
    { code = 15Z; holds_ = off 1Z q.scale.a 1_000Z || off 1Z q.scale.b 1_000Z };
    { code = 16Z; holds_ = q.far <= 0Z || 8Z * q.scale.a < q.far * q.scale.b } ]
