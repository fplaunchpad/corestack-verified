(* Section 17, entry 305: how many water bodies are large, and how many shrink. Definition.

   A question is [17 305 W Y least gaps crit] and for each of the W water bodies its area and then that of each year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* The trend of the yearly areas of each body. *)
let[@def] rec body_trends (gaps : t) (crit : t) (years : t) (n : t) (l : cell list) : cell list =
  if n <= 0Z then [] else as_cell (trend_of 1Z gaps crit (single (pick 1Z 1Z years l))) :: body_trends gaps crit years (n - 1Z) (cells_behind (1Z + years) l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec put_cells (l : cell list) : t option list = match l with [] -> [] | c :: rest -> put c (put_cells rest)
let[@def] body_figures (least : t) (gaps : t) (areas : cell list) (trends : cell list) : t option list =
  let falling = Group_spec.hits 1Z (-1Z) trends in let k = knowns trends in
  Some (Group_spec.hits 3Z least areas) :: put (over (gap_reason gaps trends) (nearest (1_000_000Z * falling) k)) (Some (knowns areas) :: Some falling :: Some k :: put_cells trends)

let[@def] bodies_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: least :: gaps :: crit :: rest ->
    if not (is_grid 1Z 1Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z least 100_000_000_000_000Z && is_from_to 0Z gaps 1Z && is_from_to 0Z crit 1_000_000_000Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (is_area 0Z 1Z 1Z (1Z + y) w cells && is_area 1Z 1Z y (1Z + y) w cells) then refuse 13Z
      else Some 0Z :: body_figures (number least) (number gaps) (pick 0Z (1Z + y) w cells) (body_trends (number gaps) (number crit) y w cells)
  | _ -> refuse 2Z
