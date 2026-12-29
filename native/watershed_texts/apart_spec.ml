(* Section 17, entry 298: whether the landform of a watershed differs from that of all. Definition.

   A question is [17 298 W 0 w on limit gaps] and for each watershed its area and its shares of plains, ridges, slopes, valleys and hill slopes. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* The means of the shares by area, rounded: the cells that section 7 takes for the whole tehsil. *)
let[@def] tehsil_share (gaps : t) (w : t) (at : t) (l : cell list) : cell = rounded 1Z (mean_of gaps (beside (pick at 6Z w l) (pick 0Z 6Z w l)))
let[@def] tehsil_shares (gaps : t) (w : t) (l : cell list) : cell list = [ tehsil_share gaps w 1Z l; tehsil_share gaps w 2Z l; tehsil_share gaps w 3Z l; tehsil_share gaps w 4Z l; tehsil_share gaps w 5Z l ]
let[@def] rec put_all (l : cell list) : t option list = match l with [] -> [] | c :: rest -> put c (put_all rest)
let[@def] put_apart (own : t) (on : t) (limit : t) (gaps : t) (w : t) (l : cell list) : t option list =
  let a = first_cells 5Z (cells_behind (6Z * own - 5Z) l) in let b = tehsil_shares gaps w l in
  put (Mix_spec.differ (Mix_spec.level on limit) a b) (Mix_spec.two_largest a (Mix_spec.two_largest b (put_all b)))

let[@def] is_form (at : t) (n : t) (l : cell list) : bool = column_fits 0Z 1_000_000Z at 1Z 1Z 6Z n l
let[@def] apart_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: own :: on :: limit :: gaps :: rest ->
    if not (is_grid 6Z 0Z w y rest) then refuse 2Z
    else if not (is_from_to 1Z own w && is_from_to 0Z on 1Z && is_from_to 0Z limit 1_000Z && is_from_to 0Z gaps 1Z) then refuse 11Z
    else if not (has_no_years w y) then refuse 12Z
    else
      let c = cells_of rest in
      if not (is_area 0Z 1Z 1Z 6Z w c && is_form 1Z w c && is_form 2Z w c && is_form 3Z w c && is_form 4Z w c && is_form 5Z w c) then refuse 13Z
      else Some 0Z :: put_apart (number own) (number on) (number limit) (number gaps) w c
  | _ -> refuse 2Z
