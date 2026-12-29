(* Section 10 of the rule: the state of the groundwater, and how much is extracted. Definition.

   A question is [10 zero flat] and the cells of the balance, the trend, the aquifer and the stage. *)
open Bigint
open Word_spec
open Cell_spec

(* [zero] is 0 for plus and 1 for own, [flat] is 0 for falling and 1 for own. The states are 1 to 9, row by row. *)
let[@def] state (zero : t) (flat : t) (balance : t) (trend : t) : t =
  let row = if 0Z < balance || (balance = 0Z && zero = 0Z) then 0Z else if balance = 0Z then 1Z else 2Z in
  let column = if trend = 1Z then 1Z else if trend = 0Z && flat = 1Z then 2Z else 3Z in 3Z * row + column
(* [aquifer] is 0 for hard rock and 1 for alluvium, and [stage] is one of the numbers 0 to 4. *)
let[@def] extraction (aquifer : cell) (stage : cell) : cell =
  if aquifer.why <> 0Z then missing aquifer.why else if num aquifer = 0Z then known 0Z else figure [ stage ] (num stage <> 4Z) (num stage + 1Z)

let[@def] water_reply (l : word list) : t option list =
  match l with
  | [ _; zero; flat; b; b'; t; t'; a; a'; s; s' ] ->
    let balance = cell_of b b' in let trend = cell_of t t' in let aquifer = cell_of a a' in let stage = cell_of s s' in
    if not (is_from_to 0Z zero 1Z && is_from_to 0Z flat 1Z) then refuse 11Z
    else if not (is_cell (-100_000_000_000_000Z) 100_000_000_000_000Z balance && is_cell (-1Z) 1Z trend && is_cell 0Z 1Z aquifer && is_cell 0Z 4Z stage) then refuse 13Z
    else Some 0Z :: put (figure [ balance; trend ] true (state (number zero) (number flat) (num balance) (num trend))) (put (extraction aquifer stage) [])
  | _ -> refuse 2Z
