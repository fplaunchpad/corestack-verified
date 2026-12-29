(* Section 17, entry 308, a second time: drought years and other years. Places: 4 weeks, 5 edge, 6 gaps, 7 ratio, and from 8 on for each watershed and year seven
   cells, 14 places. *)
open Bigint
open Word_spec
open Plain
open Grid_plain

(* {1 A year}  Its group is 0 for drought, 1 for the other years and 2 for none. For the rain, for the runoff and for the change of the three seasons it has why
   that is missing, 0 when it is there, and the value. *)

type season = { group : t; no_weeks : t; no_rain : t; rain : t; no_runoff : t; runoff : t; no_change : t; change : t }
let[@def] is_dry (l : word list) (p : t) : bool = satisfies (if number_at l 5Z = 0Z then 5Z else 3Z) (number_at l p + number_at l (p + 2Z)) (number_at l 4Z)
let[@def] season_at (l : word list) (p : t) : season =
  let no_weeks = or_else (why l p) (why l (p + 2Z)) in
  { group = (if no_weeks <> 0Z then 2Z else if is_dry l p then 0Z else 1Z); no_weeks; no_rain = why l (p + 4Z); rain = number_at l (p + 4Z); no_runoff = why l (p + 6Z); runoff = number_at l (p + 6Z);
    no_change = or_else (why l (p + 8Z)) (or_else (why l (p + 10Z)) (why l (p + 12Z))); change = number_at l (p + 8Z) + number_at l (p + 10Z) + number_at l (p + 12Z) }
let[@def] rec seasons_from (l : word list) (p : t) (n : t) : season list = if n <= 0Z then [] else season_at l p :: seasons_from l (p + 14Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

(* {1 The figures of a group}  [what] is 1 for the rain, 2 for the change, and 3 for the rain together with the runoff. *)

let[@def] lacking (what : t) (y : season) : t = if what = 1Z then y.no_rain else if what = 2Z then y.no_change else or_else y.no_rain y.no_runoff
let[@def] counts_for (what : t) (g : t) (y : season) : bool = y.group = g && lacking what y = 0Z
let[@def] rec in_group (g : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> in_group g rest + flag (y.group = g)
let[@def] rec counting (what : t) (g : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> counting what g rest + flag (counts_for what g y)
let[@def] rec first_lacking (what : t) (g : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> or_else (if y.group = g then lacking what y else 0Z) (first_lacking what g rest)
let[@def] rec first_no_weeks (l : season list) : t = match l with [] -> 0Z | y :: rest -> or_else y.no_weeks (first_no_weeks rest)
let[@def] rec rain_total (what : t) (g : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> rain_total what g rest + (if counts_for what g y then y.rain else 0Z)
let[@def] rec runoff_total (g : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> runoff_total g rest + (if counts_for 3Z g y then y.runoff else 0Z)
let[@def] rec change_total (g : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> change_total g rest + (if counts_for 2Z g y then y.change else 0Z)
let[@def] reason_for (gaps : t) (what : t) (g : t) (l : season list) : t =
  if gaps = 0Z && first_no_weeks l <> 0Z then first_no_weeks l else if in_group g l = 0Z then 5Z else if gaps = 1Z && 1Z <= counting what g l then 0Z else first_lacking what g l

(* The years with both and rain. All their amounts of rain multiplied are a divisor that they share, and runoff / rain is runoff (shared / rain) over it. *)
let[@def] is_wet (g : t) (y : season) : bool = counts_for 3Z g y && 1Z <= y.rain
let[@def] rec wet_years (g : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> wet_years g rest + flag (is_wet g y)
let[@def] rec all_rain (g : t) (l : season list) : t = match l with [] -> 1Z | y :: rest -> (if is_wet g y then y.rain else 1Z) * all_rain g rest
let[@def] rec runoff_parts (g : t) (all : t) (l : season list) : t = match l with [] -> 0Z | y :: rest -> runoff_parts g all rest + (if is_wet g y then y.runoff * (all / y.rain) else 0Z)

let[@def] direction (v : t) : t = if v = 0Z then 0Z else if v < 0Z then -1Z else 1Z
let[@def] runoff_item (gaps : t) (ratio : t) (g : t) (l : season list) : item =
  let r = reason_for gaps 3Z g l in
  if ratio = 0Z then Figure (or_else r (no_answer_if (rain_total 3Z g l <= 0Z)), 1_000_000Z * runoff_total g l, rain_total 3Z g l)
  else Figure (or_else r (no_answer_if (wet_years g l = 0Z)), 1_000_000Z * runoff_parts g (all_rain g l) l, wet_years g l * all_rain g l)
let[@def] season_items (l : word list) (g : t) (years : season list) (rest : item list) : item list =
  let gaps = number_at l 6Z in let changes = counting 2Z g years in
  Number (in_group g years) :: Figure (reason_for gaps 1Z g years, rain_total 1Z g years, counting 1Z g years) :: Number (counting 1Z g years) :: Figure (reason_for gaps 2Z g years, change_total g years, changes) :: Number changes
  :: Figure (reason_for gaps 2Z g years, direction (change_total g years), 1Z) :: Number changes :: runoff_item gaps (number_at l 7Z) g years :: Number (counting 3Z g years) :: rest

(* {1 The answer}  For the [n] watersheds from place [p] on. *)

let[@def] own_seasons (l : word list) (p : t) : season list = seasons_from l p (number_at l 3Z)
let[@def] rec all_seasons (l : word list) (p : t) (n : t) (rest : item list) : item list =
  if n <= 0Z then rest else season_items l 0Z (own_seasons l p) (season_items l 1Z (own_seasons l p) (all_seasons l (p + watershed_size l 0Z 7Z) (n - 1Z) rest))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec ungrouped (l : word list) (p : t) (n : t) : item list = if n <= 0Z then [] else Number (in_group 2Z (own_seasons l p)) :: ungrouped l (p + watershed_size l 0Z 7Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] seasons_argument (l : word list) : bool = bad_argument l 4Z 0Z 100Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1Z || bad_argument l 7Z 0Z 1Z
let[@def] bad_season (l : word list) (p : t) : bool = some_bad l p (p + 4Z) 0Z 100Z || some_bad l (p + 4Z) (p + 14Z) (-100_000_000_000_000Z) 100_000_000_000_000Z
let[@def] rec seasons_range (l : word list) (p : t) (stop : t) : bool = p < stop && (bad_season l p || seasons_range l (p + 14Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] seasons_says (l : word list) (a : t option list) : bool = shows a 1Z (all_seasons l 8Z (number_at l 2Z) (ungrouped l 8Z (number_at l 2Z)))
