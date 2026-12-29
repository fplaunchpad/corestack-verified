(* Section 17, entry 306: the water surface of a watershed in the latest year, and the shares of the seasons. Definition.

   A question is [17 306 W Y w filled gaps] and for each watershed its area and then for each year the surface in kharif, in rabi, in zaid and in the whole year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* The cells of all watersheds in year [y]: [season] is 1 kharif, 2 rabi, 3 zaid and 4 the whole. A watershed has [size] cells. *)
let[@def] in_year (size : t) (w : t) (season : t) (y : t) (l : cell list) : cell list = pick (4Z * (y - 1Z) + season) size w l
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
(* [mine] are the cells from those of the watershed [own] on. *)
let[@def] put_surface (own : t) (filled : t) (gaps : t) (size : t) (w : t) (years : t) (l : cell list) : t option list =
  let tables = whole_tables own filled size w years 1Z l in let year = Latest_spec.own_year tables years 1Z years in let surface = Latest_spec.column_figure tables years 1Z year in
  let mine = cells_behind (size * (own - 1Z)) l in let area = Latest_spec.cell_in mine 1Z in let mean (season : t) = share_of gaps (all_with (pick season 4Z years mine) area) in
  Some year :: put surface (put (share_of gaps [ { x = surface; y = area } ]) (put (mean 2Z) (put (mean 3Z) (put_years gaps size w years 1Z l))))

let[@def] surface_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: own :: filled :: gaps :: rest ->
    if not (is_grid 1Z 4Z w y rest) then refuse 2Z
    else if not (is_from_to 1Z own w && is_from_to 0Z filled 1Z && is_from_to 0Z gaps 1Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else let cells = cells_of rest in if not (are_cells 0Z 100_000_000_000_000Z cells) then refuse 13Z else Some 0Z :: put_surface (number own) (number filled) (number gaps) (1Z + 4Z * y) w y cells
  | _ -> refuse 2Z
