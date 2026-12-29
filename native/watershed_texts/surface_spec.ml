(* Section 17, entry 306: the water surface of a watershed in the latest year, the shares of the seasons, and the fall from kharif to rabi. Definition.

   A question is [17 306 W Y w filled gaps weeks edge on crit] and for each watershed its area and then for each year six cells: the surface in kharif, in rabi, in zaid
   and in the whole year, and the weeks of moderate and of severe drought. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* The cells of all watersheds in year [y]: [season] is 1 kharif, 2 rabi, 3 zaid and 4 the whole. A watershed has [size] cells. *)
let[@def] in_year (size : t) (w : t) (season : t) (y : t) (l : cell list) : cell list = pick (6Z * (y - 1Z) + season) size w l
(* What section 11 keeps of each year of the whole, from year [y] on. *)
let[@def] rec whole_tables (own : t) (filled : t) (size : t) (w : t) (years : t) (y : t) (l : cell list) : Latest_spec.table list =
  if years < y then []
  else let c = in_year size w 4Z y l in
    { Latest_spec.full = Latest_spec.some_filled filled c; own = Latest_spec.cell_in c own; absent = Latest_spec.no_layer c } :: whole_tables own filled size w years (y + 1Z) l
[@@decreases if years < y then 0Z else years - y + 1Z]

let[@def] share_of (gaps : t) (l : pair list) : cell = rounded 1_000_000Z (ratio_of gaps l)
let[@def] rec put_years (gaps : t) (size : t) (w : t) (years : t) (y : t) (l : cell list) : t option list =
  if years < y then []
  else let whole = in_year size w 4Z y l in let part (season : t) = share_of gaps (beside (in_year size w season y l) whole) in put (part 1Z) (put (part 2Z) (put (part 3Z) (put_years gaps size w years (y + 1Z) l)))
[@@decreases if years < y then 0Z else years - y + 1Z]

(* {1 The fall from kharif to rabi}  In the drought years and in the others, by section 9 with kharif as a and rabi as b. *)

type choice = { weeks : t; edge : t; on : t; crit : t }
(* The years of one watershed as section 9 takes them. *)
let[@def] rec as_years (l : cell list) : cell list = match l with kharif :: rabi :: _ :: _ :: moderate :: severe :: rest -> moderate :: severe :: kharif :: rabi :: as_years rest | _ -> []
let[@def] lost (l : Drought_spec.year list) : t = Drought_spec.sum_a 3Z l - Drought_spec.sum_b 3Z l
let[@def] put_fall (l : Drought_spec.year list) (f : Drought_spec.figures) (rest : t option list) : t option list =
  let n = Drought_spec.used 3Z l in put f.Drought_spec.drop (Some n :: put (over f.Drought_spec.pairs (nearest (lost l) n)) rest)
(* Whether the drought years, [d], lose more than the others, [o]: as a part of kharif, or as an area for each year. *)
let[@def] by_share (d : Drought_spec.year list) (o : Drought_spec.year list) (f : Drought_spec.figures) (g : Drought_spec.figures) : cell =
  over (Drought_spec.first_of f.Drought_spec.drop.why g.Drought_spec.drop.why) (Drought_spec.order (lost d * Drought_spec.sum_a 3Z o) (lost o * Drought_spec.sum_a 3Z d))
let[@def] by_area (d : Drought_spec.year list) (o : Drought_spec.year list) (f : Drought_spec.figures) (g : Drought_spec.figures) : cell =
  over (Drought_spec.first_of f.Drought_spec.pairs g.Drought_spec.pairs) (Drought_spec.order (lost d * Drought_spec.used 3Z o) (lost o * Drought_spec.used 3Z d))
(* [on] is 0 for the shares, 1 for the areas, and 2 for the areas when the trend is upwards and the shares otherwise. *)
let[@def] harder (on : t) (trend : exact) (d : Drought_spec.year list) (o : Drought_spec.year list) (f : Drought_spec.figures) (g : Drought_spec.figures) : cell =
  if on = 0Z then by_share d o f g else if on = 1Z then by_area d o f g else if trend.lack <> 0Z then missing trend.lack else if trend.top = 1Z then by_area d o f g else by_share d o f g
let[@def] put_falls (k : choice) (gaps : t) (trend : exact) (l : cell list) (rest : t option list) : t option list =
  let years = as_years l in let first = Drought_spec.missing_weeks years in let group (g : t) = Drought_spec.group k.weeks k.edge g years in let d = group 0Z in let o = group 1Z in
  let f = Drought_spec.figures_of gaps first 0Z d in let g = Drought_spec.figures_of gaps first 0Z o in
  put_fall d f (put_fall o g (put (harder k.on trend d o f g) (put (rounded 1Z trend) (Some (Drought_spec.years d) :: Some (Drought_spec.years o) :: Some (Drought_spec.years (group 2Z)) :: rest))))

(* [mine] are the cells from those of the watershed [own] on. *)
let[@def] put_surface (own : t) (filled : t) (gaps : t) (k : choice) (size : t) (w : t) (years : t) (l : cell list) : t option list =
  let tables = whole_tables own filled size w years 1Z l in let year = Latest_spec.own_year tables years 1Z years in let surface = Latest_spec.column_figure tables years 1Z year in
  let mine = cells_behind (size * (own - 1Z)) l in let area = Latest_spec.cell_in mine 1Z in let mean (season : t) = share_of gaps (all_with (pick season 6Z years mine) area) in
  Some year :: put surface (put (share_of gaps [ { x = surface; y = area } ]) (put (mean 2Z) (put (mean 3Z)
    (put_falls k gaps (trend_of 1Z gaps k.crit (single (pick 1Z 6Z years mine))) (first_cells (6Z * years) (cells_behind 1Z mine)) (put_years gaps size w years 1Z l)))))

let[@def] surface_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: own :: filled :: gaps :: weeks :: edge :: on :: crit :: rest ->
    if not (is_grid 1Z 6Z w y rest) then refuse 2Z
    else if not (is_from_to 1Z own w && is_from_to 0Z filled 1Z && is_from_to 0Z gaps 1Z && is_from_to 0Z weeks 100Z && is_from_to 0Z edge 1Z && is_from_to 0Z on 2Z && is_from_to 0Z crit 1_000_000_000Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in let size = 1Z + 6Z * y in
      if not (are_cells 0Z 100_000_000_000_000Z cells && column_fits 0Z 100Z 5Z 6Z y size w cells && column_fits 0Z 100Z 6Z 6Z y size w cells) then refuse 13Z
      else Some 0Z :: put_surface (number own) (number filled) (number gaps) { weeks = number weeks; edge = number edge; on = number on; crit = number crit } size w y cells
  | _ -> refuse 2Z
