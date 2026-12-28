(* Part A of the rule: one class from partial maps, for one pixel and one year. Definition only. -1 is no data. *)
open Values

type maps = { built : int; water : int; bare : int; plant : int; usual : int }

let[@def] maps_good (m : maps) =
  (m.built = -1 || m.built = 0 || m.built = 1)
  && (m.water = -1 || m.water = 0 || (2 <= m.water && m.water <= 4))
  && (m.bare = -1 || m.bare = 0 || m.bare = 7)
  && (m.plant = -1 || m.plant = 0 || m.plant = 5 || m.plant = 6)
  && -1 <= m.usual && m.usual <= 8

let[@def] crop_good (crop : int) = crop = -1 || (8 <= crop && crop <= 11)

(* Point 2: the first of the four maps that is above 0. *)
let[@def] first_above (m : maps) =
  if 0 < m.built then m.built else if 0 < m.water then m.water else if 0 < m.bare then m.bare else if 0 < m.plant then m.plant else 0

let[@def] merged (m : maps) (crop : int) =
  if m.built = -1 then 0
  else
    let c : int = first_above m in
    let c : int = if c = 5 && crop <> -1 then crop else c in
    let c : int = if c = 8 && m.usual = 5 then 12 else c in
    if c = 5 then 0 else c

let[@def] merge (m : maps) (crop : int) = if maps_good m && crop_good crop then Some (merged m crop) else None

(* Years before 2017: the maps are those of 2017, and the crop class is the one of the year itself. The other
   set of maps is no input, so nothing in it refuses anything. *)
let[@def] extended (year : int) (of_2017 : maps) (own : maps) (crop : int) = if year < 2017 then merge of_2017 crop else merge own crop

(* The old variant. [last] are the corrected classes of 2017, 2018 and 2019. Of equally frequent classes
   the smallest wins, as it comes first in the list. 0 counts like any other class. A 5 without a crop
   class is 0. *)
let ascending : int iarray = [: 0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12 :]

(* Another file cannot look into the list, so its places are stated here. *)
let (place_of @ total) (k : {k : int | 0 <= k && k <= 12}) : {u : unit | item ascending k = k && Iarray.length ascending = 13} = item_def ascending k

let[@def] three_good (last : int iarray) =
  Iarray.length last = 3 && 0 <= item last 0 && item last 0 <= 12 && 0 <= item last 1 && item last 1 <= 12 && 0 <= item last 2 && item last 2 <= 12

let[@def] old_variant (last : int iarray) (crop : int) =
  if three_good last && crop_good crop then begin
    let c : int = Mode.mode last ascending 0 in
    Some (if c <> 5 then c else if crop = -1 then 0 else crop)
  end else None
