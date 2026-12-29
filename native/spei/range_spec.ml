(* The refusals of section 5 of rule_8.md: whether each part is in its range. Definition, and also the code.
   The names are 11 Size, 12 Year, 13 Balance, 14 Least, 15 Scale and 16 Far. *)
open Bigint
open Asked_spec

let[@def] in_ (low : t) (v : t) (high : t) : bool = low <= v && v <= high
(* 12 Y + 6 months, with Y from 1 to 200. *)
let[@def] is_length (n : t) : bool = in_ 18Z n 2_406Z && n mod 12Z = 6Z
let[@def] rec values_in (l : t option list) : bool =
  match l with [] -> true | v :: r -> (match v with None -> true | Some v -> in_ (-1_000_000_000Z) v 1_000_000_000Z) && values_in r
let[@def] refusal_of (q : question) : t =
  if not (is_length (many q.balance)) then 11Z
  else if not (in_ 1Z q.first 9_000Z && in_ 1Z q.since 9_999Z && in_ 1Z q.until 9_999Z && q.since <= q.until) then 12Z
  else if not (values_in q.balance) then 13Z else if not (in_ 4Z q.least 200Z) then 14Z
  else if not (in_ 1Z q.scale.a 1_000Z && in_ 1Z q.scale.b 1_000Z) then 15Z else if not (1Z <= q.far && q.far * q.scale.b <= 8Z * q.scale.a) then 16Z else 0Z
