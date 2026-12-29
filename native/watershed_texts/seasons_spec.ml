(* Section 17, entry 308: the drought years of each watershed beside its other years. Definition.

   A question is [17 308 W Y weeks edge gaps ratio] and for each watershed and year seven cells: the weeks of moderate and of severe drought, the rain, the runoff, and the
   change of the groundwater in kharif, in rabi and in zaid. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* The years as section 9 takes them: with rain and runoff, and with the change of the whole year twice. *)
let[@def] change_of (kharif : cell) (rabi : cell) (zaid : cell) : cell = as_cell (total_of 0Z (single [ kharif; rabi; zaid ]))
let[@def] rec rain_years (l : cell list) : cell list =
  match l with moderate :: severe :: rain :: runoff :: _ :: _ :: _ :: rest -> moderate :: severe :: rain :: runoff :: rain_years rest | _ -> []
let[@def] rec change_years (l : cell list) : cell list =
  match l with
  | moderate :: severe :: _ :: _ :: kharif :: rabi :: zaid :: rest -> let c = change_of kharif rabi zaid in moderate :: severe :: c :: c :: change_years rest
  | _ -> []

let[@def] put_season (weeks : t) (edge : t) (gaps : t) (ratio : t) (g : t) (l : cell list) (rest : t option list) : t option list =
  let water = rain_years l in let level = change_years l in let first = Drought_spec.missing_weeks water in
  let a = Drought_spec.group weeks edge g water in let b = Drought_spec.group weeks edge g level in
  let f = Drought_spec.figures_of gaps first ratio a in let h = Drought_spec.figures_of gaps first ratio b in
  Some (Drought_spec.years a) :: Drought_spec.put_with f.Drought_spec.mean_a (Drought_spec.used 1Z a) (Drought_spec.put_with h.Drought_spec.mean_a (Drought_spec.used 1Z b)
    (Drought_spec.put_with h.Drought_spec.sign_a (Drought_spec.used 1Z b) (Drought_spec.put_with f.Drought_spec.part (Drought_spec.used 3Z a) rest)))
let[@def] rec put_seasons (weeks : t) (edge : t) (gaps : t) (ratio : t) (size : t) (n : t) (l : cell list) (rest : t option list) : t option list =
  if n <= 0Z then rest
  else let own = first_cells size l in put_season weeks edge gaps ratio 0Z own (put_season weeks edge gaps ratio 1Z own (put_seasons weeks edge gaps ratio size (n - 1Z) (cells_behind size l) rest))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec put_ungrouped (weeks : t) (edge : t) (size : t) (n : t) (l : cell list) : t option list =
  if n <= 0Z then [] else Some (Drought_spec.years (Drought_spec.group weeks edge 2Z (rain_years (first_cells size l)))) :: put_ungrouped weeks edge size (n - 1Z) (cells_behind size l)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] rec are_seasons (l : cell list) : bool =
  match l with
  | moderate :: severe :: rain :: runoff :: kharif :: rabi :: zaid :: rest ->
    are_cells 0Z 100Z [ moderate; severe ] && are_cells (-100_000_000_000_000Z) 100_000_000_000_000Z [ rain; runoff; kharif; rabi; zaid ] && are_seasons rest
  | _ -> true
let[@def] seasons_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: weeks :: edge :: gaps :: ratio :: rest ->
    if not (is_grid 0Z 7Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z weeks 100Z && is_from_to 0Z edge 1Z && is_from_to 0Z gaps 1Z && is_from_to 0Z ratio 1Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in let size = 7Z * y in
      if not (are_seasons cells) then refuse 13Z
      else Some 0Z :: put_seasons (number weeks) (number edge) (number gaps) (number ratio) size w cells (put_ungrouped (number weeks) (number edge) size w cells)
  | _ -> refuse 2Z
