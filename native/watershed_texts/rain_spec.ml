(* Section 17, entry 297: the grade of the rain of each watershed, from its years. Definition.

   A question is [17 297 W Y gaps first second third fourth] and for each watershed the rain of each year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

type limits = { first : t; second : t; third : t; fourth : t }
(* How many of the limits are at most the exact mean. *)
let[@def] is_reached (limit : t) (mean : exact) : t = one_if (limit * mean.under <= mean.top)
let[@def] rain_class (limits : limits) (mean : exact) : cell = over mean.lack (is_reached limits.first mean + is_reached limits.second mean + is_reached limits.third mean + is_reached limits.fourth mean)
let[@def] rain_of (years : t) (l : cell list) : pair list = single (pick 0Z 1Z years l)
let[@def] rec put_classes (gaps : t) (limits : limits) (years : t) (n : t) (l : cell list) (rest : t option list) : t option list =
  if n <= 0Z then rest else put (rain_class limits (mean_of gaps (rain_of years l))) (put_classes gaps limits years (n - 1Z) (cells_behind years l) rest)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec put_means (gaps : t) (years : t) (n : t) (l : cell list) : t option list =
  if n <= 0Z then [] else let rain = rain_of years l in put (rounded 1Z (mean_of gaps rain)) (Some (used_pairs rain) :: put_means gaps years (n - 1Z) (cells_behind years l))
[@@decreases if n <= 0Z then 0Z else n]

let[@def] is_limit (w : word) : bool = is_from_to 0Z w 100_000_000_000_000Z
let[@def] rain_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: first :: second :: third :: fourth :: rest ->
    if not (is_grid 0Z 1Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_limit first && is_limit second && is_limit third && is_limit fourth) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (is_amount 0Z 1Z y y w cells) then refuse 13Z
      else Some 0Z :: put_classes (number gaps) { first = number first; second = number second; third = number third; fourth = number fourth } y w cells (put_means (number gaps) y w cells)
  | _ -> refuse 2Z
