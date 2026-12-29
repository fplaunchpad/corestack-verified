(* Section 17, entry 313: the landform of a group. Definition.

   A question is [17 313 W 0 gaps weigh] and for each watershed the code of its landform, its area, and its shares of plains, ridges, slopes, valleys and hill slopes. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* A share of the group from the shares [l]. [weigh] is 1 when they count by area. *)
let[@def] mean_share (gaps : t) (weigh : t) (l : cell list) (areas : cell list) : exact = mean_of gaps (if weigh = 1Z then beside l areas else single l)
let[@def] is_share (at : t) (size : t) (n : t) (l : cell list) : bool = column_fits 0Z 1_000_000Z at 1Z 1Z size n l
let[@def] put_landform (gaps : t) (weigh : t) (w : t) (l : cell list) : t option list =
  let codes = single (pick 0Z 7Z w l) in let areas = pick 1Z 7Z w l in let code = frequent_of gaps codes in let share (at : t) = rounded 1Z (mean_share gaps weigh (pick at 7Z w l) areas) in
  put (rounded 1Z code) (put (share 2Z) (put (share 3Z) (put (share 4Z) (put (share 5Z) (put (share 6Z)
    [ Some (if code.lack <> 0Z then 0Z else same_as code.top (values codes)); Some (used_pairs codes) ])))))

let[@def] landform_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: weigh :: rest ->
    if not (is_grid 7Z 0Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z weigh 1Z) then refuse 11Z
    else if not (has_no_years w y) then refuse 12Z
    else
      let c = cells_of rest in
      if not (column_fits 0Z 100Z 0Z 1Z 1Z 7Z w c && is_area 1Z 1Z 1Z 7Z w c && is_share 2Z 7Z w c && is_share 3Z 7Z w c && is_share 4Z 7Z w c && is_share 5Z 7Z w c && is_share 6Z 7Z w c) then refuse 13Z
      else Some 0Z :: put_landform (number gaps) (number weigh) w c
  | _ -> refuse 2Z
