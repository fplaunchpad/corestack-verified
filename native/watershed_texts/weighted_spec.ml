(* Section 17, entry 312: the weighted weeks of drought of each watershed and year. Definition.

   A question is [17 312 W Y weeks edge] and for each watershed and year the weeks of mild, moderate and severe drought. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

let[@def] weighted (mild : cell) (moderate : cell) (severe : cell) : exact = mean_of 0Z [ { x = mild; y = known 1Z }; { x = moderate; y = known 2Z }; { x = severe; y = known 3Z } ]
let[@def] in_drought (weeks : t) (edge : t) (moderate : cell) (severe : cell) : cell = figure [ moderate; severe ] true (one_if (Drought_spec.group_of weeks edge moderate severe = 0Z))
let[@def] rec put_weighted (weeks : t) (edge : t) (l : cell list) : t option list =
  match l with mild :: moderate :: severe :: rest -> put (rounded 10_000Z (weighted mild moderate severe)) (put (in_drought weeks edge moderate severe) (put_weighted weeks edge rest)) | _ -> []

let[@def] weighted_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: weeks :: edge :: rest ->
    if not (is_grid 0Z 3Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z weeks 100Z && is_from_to 0Z edge 1Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else let cells = cells_of rest in if not (are_cells 0Z 100Z cells) then refuse 13Z else Some 0Z :: put_weighted (number weeks) (number edge) cells
  | _ -> refuse 2Z
