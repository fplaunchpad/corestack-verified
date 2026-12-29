(* Section 17, entry 300: what the use of the land speaks for. Definition.

   A question is [17 300 W 0 trees shrubs farms single] and for each watershed seven cells: the shares of trees and shrubs on the slopes, of one crop in kharif, one
   crop outside kharif, two and three crops on the plains, and the code of the landform. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec

(* The arguments. [one] is 0 for one crop in kharif alone and 1 for both kinds. *)
type limits = { trees : t; shrubs : t; farms : t; one : t }
type land_ = { wood : cell; bush : cell; kharif : cell; other : cell; two : cell; three : cell; form : cell }
let[@def] rec lands (l : cell list) : land_ list =
  match l with wood :: bush :: kharif :: other :: two :: three :: form :: rest -> { wood; bush; kharif; other; two; three; form } :: lands rest | _ -> []

let[@def] is_above (limit : t) (e : exact) : cell = judged 0Z 3Z limit 1Z e
let[@def] is_not (code : t) (c : cell) : cell = judged 0Z 2Z code 1Z (exactly c)
let[@def] farmland (one : t) (x : land_) : exact = total_of 0Z (single (if one = 1Z then [ x.kharif; x.other; x.two; x.three ] else [ x.kharif; x.two; x.three ]))
(* The pattern with three conditions: neither code 0 nor code 2, and enough farmland. *)
let[@def] advice (k : limits) (x : land_) : cell = Pattern_spec.pattern_state [ is_not 0Z x.form; is_not 2Z x.form; is_above k.farms (farmland k.one x) ]
let[@def] rec put_advice (k : limits) (l : land_ list) (rest : t option list) : t option list =
  match l with [] -> rest | x :: more -> put (is_above k.trees (exactly x.wood)) (put (is_above k.shrubs (exactly x.bush)) (put (advice k x) (put_advice k more rest)))
let[@def] rec put_farmland (k : limits) (l : land_ list) : t option list =
  match l with [] -> [] | x :: more -> let e = farmland k.one x in put (rounded 1Z e) (put (is_above k.farms e) (put_farmland k more))

let[@def] is_limit (w : word) : bool = is_from_to 0Z w 1_000_000Z
let[@def] advice_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: trees :: shrubs :: farms :: one :: rest ->
    if not (is_grid 7Z 0Z w y rest) then refuse 2Z
    else if not (is_limit trees && is_limit shrubs && is_limit farms && is_from_to 0Z one 1Z) then refuse 11Z
    else if not (has_no_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (are_cells 0Z 1_000_000Z cells && column_fits 0Z 3Z 6Z 1Z 1Z 7Z w cells) then refuse 13Z
      else let k = { trees = number trees; shrubs = number shrubs; farms = number farms; one = number one } in let all = lands cells in Some 0Z :: put_advice k all (put_farmland k all)
  | _ -> refuse 2Z
