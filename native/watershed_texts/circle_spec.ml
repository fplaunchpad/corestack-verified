(* Section 4 of the rule: the compactness. Definition.

   A question is [4] and the cells of the perimeter and the area. *)
open Bigint
open Word_spec
open Cell_spec
open Numbers_spec

(* (2 k - 1)^2 pi A <= 100 P^2, with the larger of the two. circle_laws.ml proves that the smaller one always gives the same. *)
let[@def] fits (p : t) (a : t) (k : t) : bool = (2Z * k - 1Z) * (2Z * k - 1Z) * a * pi_high () <= 100Z * p * p * pi_unit ()
(* The largest number that fits, from [k] on, by steps that are halved [n] times. *)
let[@def] rec climb (p : t) (a : t) (k : t) (step : t) : t =
  if step <= 0Z then k else climb p a (if fits p a (k + step) then k + step else k) (step / 2Z)
[@@decreases if step <= 0Z then 0Z else step]
(* No answer is above 2 * 2^34. *)
let[@def] compactness (p : t) (a : t) : t = climb p a 0Z 17_179_869_184Z

let[@def] circle_reply (l : word list) : t option list =
  match l with
  | [ _; p; p'; a; a' ] ->
    let p = cell_of p p' in let a = cell_of a a' in
    if not (is_cell 0Z 10_000_000_000Z p && is_cell 0Z 100_000_000_000_000Z a) then refuse 13Z
    else Some 0Z :: put (figure [ p; a ] (num a <> 0Z) (if num a = 0Z then 0Z else compactness (num p) (num a))) []
  | _ -> refuse 2Z
