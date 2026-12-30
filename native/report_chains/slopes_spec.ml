(* Section 2 of the rule, entry 299: the use of the land on the slopes and the plains of a tehsil. Definition.

   A question is [2 299 W 0 gaps absent single] and for each watershed 15 cells: its area, and seven shares on the slopes and seven on the plains, which are shrubs,
   barren land, trees, one crop in kharif, one crop outside kharif, two crops and three. *)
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
  if n <= 0Z then [] else farm absent single first l :: farmland absent single first (n - 1Z) (cells_behind 15Z l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] share_of (absent : t) (at : t) (n : t) (l : cell list) : cell list = all_read absent (pick at 15Z n l)

(* {1 Means over the watersheds}  Of each list of shares, weighed with the areas. *)

let[@def] rec put_means (gaps : t) (areas : cell list) (l : cell list list) (rest : t option list) : t option list =
  match l with [] -> rest | shares :: more -> put (rounded 1Z (mean_of gaps (beside shares areas))) (put_means gaps areas more rest)
let[@def] rec put_used (areas : cell list) (l : cell list list) (rest : t option list) : t option list =
  match l with [] -> rest | shares :: more -> Some (used_pairs (beside shares areas)) :: put_used areas more rest
let[@def] rec put_farms (slopes : cell list) (plains : cell list) : t option list = match slopes, plains with a :: slopes, b :: plains -> put a (put b (put_farms slopes plains)) | _ -> []
let[@def] put_slopes (gaps : t) (absent : t) (single : t) (n : t) (l : cell list) : t option list =
  let areas = pick 0Z 15Z n l in let slopes = farmland absent 0Z 4Z n l in let plains = farmland absent single 11Z n l in
  let shares = [ share_of absent 1Z n l; share_of absent 2Z n l; share_of absent 3Z n l; slopes; share_of absent 8Z n l; share_of absent 9Z n l; share_of absent 10Z n l; plains ] in
  put_means gaps areas shares (put_used areas shares (put_farms slopes plains))

let[@def] slopes_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: absent :: single :: rest ->
    if not (is_grid 15Z 0Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z absent 1Z && is_from_to 0Z single 1Z) then refuse 11Z
    else if not (has_no_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (is_area 0Z 1Z 1Z 15Z w cells && column_fits 0Z 1_000_000Z 1Z 1Z 14Z 15Z w cells) then refuse 13Z else Some 0Z :: put_slopes (number gaps) (number absent) (number single) w cells
  | _ -> refuse 2Z
