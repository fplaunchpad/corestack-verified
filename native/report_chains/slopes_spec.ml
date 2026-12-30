(* Section 2 of the rule, entry 299: the use of the land on the slopes and the plains of a tehsil. Definition.

   A question is [2 299 W 0 gaps absent single over] and for each watershed 17 cells: its area, its share of plains and that of slopes, which are parts of the whole
   watershed, and seven shares on the slopes and seven on the plains, which are parts of its plains and slopes together: shrubs, barren land, trees, one crop in
   kharif, one crop outside kharif, two crops and three. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Steps_spec

(* {1 Farmland}  The four crops of a watershed stand from cell [first] on. With [single] = 1 the crop outside kharif is left out. *)

let[@def] crops_of (single : t) (l : cell list) : cell list = match l with kharif :: _ :: rest when single = 1Z -> kharif :: rest | _ -> l
let[@def] farm (absent : t) (single : t) (first : t) (l : cell list) : cell = whole_of (crops_of single (all_read absent (pick first 1Z 4Z l)))
let[@def] rec farmland (absent : t) (single : t) (first : t) (n : t) (l : cell list) : cell list =
  if n <= 0Z then [] else farm absent single first l :: farmland absent single first (n - 1Z) (cells_behind 17Z l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] share_of (absent : t) (at : t) (n : t) (l : cell list) : cell list = all_read absent (pick at 17Z n l)

(* {1 Weights}  With [parts], which is 0, a watershed weighs what its plains and slopes are: the area times the sum of their shares. That is a whole number, in
   millionths of the unit of the area, and is handed on as it is. With [whole], which is 1, it is the area, and the two shares have no effect. *)

let[@def] weight_of (whole : t) (l : cell list) : cell =
  match l with area :: plains :: slopes :: _ -> if whole = 1Z then area else over (first_missing [ area; plains; slopes ]) (num area * (num plains + num slopes)) | _ -> missing 5Z
let[@def] rec weights_of (whole : t) (n : t) (l : cell list) : cell list = if n <= 0Z then [] else weight_of whole l :: weights_of whole (n - 1Z) (cells_behind 17Z l)
[@@decreases if n <= 0Z then 0Z else n]

(* {1 Means over the watersheds}  Of each list of shares, with the weights. *)

let[@def] rec put_means (gaps : t) (weights : cell list) (l : cell list list) (rest : t option list) : t option list =
  match l with [] -> rest | shares :: more -> put (rounded 1Z (mean_of gaps (beside shares weights))) (put_means gaps weights more rest)
let[@def] rec put_used (weights : cell list) (l : cell list list) (rest : t option list) : t option list =
  match l with [] -> rest | shares :: more -> Some (used_pairs (beside shares weights)) :: put_used weights more rest
let[@def] rec put_farms (slopes : cell list) (plains : cell list) : t option list = match slopes, plains with a :: slopes, b :: plains -> put a (put b (put_farms slopes plains)) | _ -> []
let[@def] put_slopes (gaps : t) (absent : t) (single : t) (whole : t) (n : t) (l : cell list) : t option list =
  let weights = weights_of whole n l in let slopes = farmland absent 0Z 6Z n l in let plains = farmland absent single 13Z n l in
  let shares = [ share_of absent 3Z n l; share_of absent 4Z n l; share_of absent 5Z n l; slopes; share_of absent 10Z n l; share_of absent 11Z n l; share_of absent 12Z n l; plains ] in
  put_means gaps weights shares (put_used weights shares (put_farms slopes plains))

let[@def] slopes_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: absent :: single :: whole :: rest ->
    if not (is_grid 17Z 0Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z absent 1Z && is_from_to 0Z single 1Z && is_from_to 0Z whole 1Z) then refuse 11Z
    else if not (has_no_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (is_area 0Z 1Z 1Z 17Z w cells && column_fits 0Z 1_000_000Z 1Z 1Z 16Z 17Z w cells) then refuse 13Z else Some 0Z :: put_slopes (number gaps) (number absent) (number single) (number whole) w cells
  | _ -> refuse 2Z
