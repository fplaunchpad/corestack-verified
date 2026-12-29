(* Section 17, entry 300: what the use of the land speaks for. Definition.

   A question is [17 300 W 0 trees shrubs farms] and for each watershed five shares: trees and shrubs on the slopes, and one, two and three crops on the plains. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec

let[@def] is_above (limit : t) (e : exact) : cell = judged 0Z 3Z limit 1Z e
let[@def] crop_sum (one : cell) (two : cell) (three : cell) : exact = total_of 0Z (single [ one; two; three ])
let[@def] rec put_advice (trees : t) (shrubs : t) (farms : t) (l : cell list) (rest : t option list) : t option list =
  match l with
  | a :: b :: one :: two :: three :: more ->
    put (is_above trees (exactly a)) (put (is_above shrubs (exactly b)) (put (is_above farms (crop_sum one two three)) (put_advice trees shrubs farms more rest)))
  | _ -> rest
let[@def] rec put_crop_sums (l : cell list) : t option list = match l with _ :: _ :: one :: two :: three :: more -> put (rounded 1Z (crop_sum one two three)) (put_crop_sums more) | _ -> []

let[@def] advice_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: trees :: shrubs :: farms :: rest ->
    if not (is_grid 5Z 0Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z trees 1_000_000Z && is_from_to 0Z shrubs 1_000_000Z && is_from_to 0Z farms 1_000_000Z) then refuse 11Z
    else if not (has_no_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (are_cells 0Z 1_000_000Z cells) then refuse 13Z else Some 0Z :: put_advice (number trees) (number shrubs) (number farms) cells (put_crop_sums cells)
  | _ -> refuse 2Z
