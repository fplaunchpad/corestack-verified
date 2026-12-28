(* The crop year of a period without looking at all years: from the year of its first second on to the year of its last. For a long
   list the beginnings of the years are worked out once. *)
open Bigint
open Crop_spec

(* {1 Day numbers in one step} *)

(* Every fourth year has a day more, but for three of four full centuries. *)
let[@def] leaps_before (y : t) : t = (y - 1Z) / 4Z - (y - 1Z) / 100Z + (y - 1Z) / 400Z
let[@def] days_before (y : t) : t = 365Z * (y - 1970Z) + leaps_before y - 477Z
let (one_more @ total) (y : t) : {o : unit | days_before (y + 1Z) = days_before y + days_in y} =
  days_before_def y; days_before_def (y + 1Z); leaps_before_def y; leaps_before_def (y + 1Z); days_in_def y; is_leap_def y;
  let by (n : {n : t | n = 4Z || n = 100Z || n = 400Z}) : {o : unit | y / n - (y - 1Z) / n = (if y mod n = 0Z then 1Z else 0Z)} = () in by 4Z; by 100Z; by 400Z
let rec (first_is @ total) (y : t) : {o : unit | first_day y = days_before y} =
  first_day_def y; days_before_def 1970Z; leaps_before_def 1970Z;
  if y = 1970Z then () else if 1970Z < y then begin first_is (y - 1Z); one_more (y - 1Z) end else begin first_is (y + 1Z); one_more y end
[@@decreases if 1970Z < y then y - 1970Z else 1970Z - y]

let (quick_begins @ total) (shift : t) (y : t) : {r : t | r = begins shift y} =
  ghost_ (begins_def shift y; first_of_july_def y; first_is y; days_before_def y; leaps_before_def y);
  (365Z * (y - 1970Z) + (y - 1Z) / 4Z - (y - 1Z) / 100Z + (y - 1Z) / 400Z - 477Z + (if is_leap y then 182Z else 181Z)) * 86_400Z - shift
let (later_begins @ total) (shift : t) (y : t) : {o : unit | begins shift y + 31_449_600Z <= begins shift (y + 1Z)} =
  begins_def shift y; begins_def shift (y + 1Z); first_of_july_def y; first_of_july_def (y + 1Z); first_is y; first_is (y + 1Z); one_more y; days_in_def y; is_leap_def y; is_leap_def (y + 1Z)

let rec (up_to @ total) (shift : t) (y : t) (z : {z : t | y <= z}) : {o : unit | begins shift y <= begins shift z} = if y < z then begin later_begins shift y; up_to shift (y + 1Z) z end else ()
[@@decreases z - y]

(* {1 The years that a period has to do with} *)

type inner = {y : t | 1899Z <= y && y <= 2099Z}
let[@def transparent] span (shift : t) (start : t) (stop : t) : bool = start < stop && begins shift 1899Z <= start && stop <= begins shift 2100Z
(* No crop year that begins at the end of the period or later has more than nothing of it, *)
let rec (after @ total) (shift : t) (start : t) (stop : t) (y : {y : inner | stop <= begins shift y}) : {o : unit | (season_from shift start stop y 2099Z).part <= 0Z} =
  season_from_def shift start stop y 2099Z; overlap_def shift start stop y; later_begins shift y; if y < 2099Z then after shift start stop (y + 1Z) else ()
[@@decreases 2099Z - y]
(* and none that ends at its start or before. *)
let rec (before_it @ total) (shift : t) (start : t) (stop : {s : t | start < s}) (y : inner) (first : {f : inner | y <= f && begins shift f <= start && start < begins shift (f + 1Z)}) :
    {o : unit | season_from shift start stop y 2099Z === season_from shift start stop first 2099Z && 0Z < (season_from shift start stop y 2099Z).part} =
  season_from_def shift start stop y 2099Z; overlap_def shift start stop y; later_begins shift y;
  if y < first then begin before_it shift start stop (y + 1Z) first; up_to shift (y + 1Z) first end else ()
[@@decreases 2099Z - y]

(* A time is in one crop year only. *)
let (same_year @ total) (shift : t) (y : t) (z : t) (time : {s : t | begins shift y <= s && s < begins shift (y + 1Z) && begins shift z <= s && s < begins shift (z + 1Z)}) : {o : unit | y = z} =
  if y < z then up_to shift (y + 1Z) z else if z < y then up_to shift (z + 1Z) y else ()

(* {1 The beginnings of all years}  Worked out once for a long list, or only where they are asked for. *)

type year = { is : t; opens : t; ends : t }
(* Times before the first number of a branch are on its first side. [Ahead] has years, from and to, that are not worked out. *)
type years = One of year | Two of t * years * years | Ahead of t * t [@@inductive]
let[@def transparent] is_year (shift : t) (r : year) : bool = 1899Z <= r.is && r.is <= 2099Z && r.opens = begins shift r.is && r.ends = begins shift (r.is + 1Z)
let[@def] rec all_years (shift : t) (low : t) (high : t) (k : years) : bool =
  match k with Ahead (a, b) -> a = low && b = high && 1899Z <= low && low <= high && high <= 2099Z | One r -> r.is = low && low = high && is_year shift r | Two (m, a, b) -> (let y = (low + high) / 2Z in low <= y && y < high && m = begins shift (y + 1Z) && all_years shift low y a && all_years shift (y + 1Z) high b)
let rec (grown @ total) (shift : t) (low : inner) (high : {h : inner | low <= h}) : {k : years | all_years shift low high k} =
  if low = high then begin let k = One { is = low; opens = quick_begins shift low; ends = quick_begins shift (low + 1Z) } in ghost_ (all_years_def shift low high k); k end
  else begin let y = (low + high) / 2Z in let a = grown shift low y in let b = grown shift (y + 1Z) high in let k = Two (quick_begins shift (y + 1Z), a, b) in ghost_ (all_years_def shift low high k); k end
[@@decreases high - low]
(* The table for a long list. *)
let (years_for @ total) (shift : t) (long : bool) : {k : years | all_years shift 1899Z 2099Z k} =
  if long then grown shift 1899Z 2099Z else begin let k = Ahead (1899Z, 2099Z) in ghost_ (all_years_def shift 1899Z 2099Z k); k end
let rec (year_among @ total) (shift : t) (low : inner) (high : {h : inner | low <= h}) (time : {s : t | begins shift low <= s && s < begins shift (high + 1Z)}) : {r : year | is_year shift r && r.opens <= time && time < r.ends} =
  if low = high then { is = low; opens = quick_begins shift low; ends = quick_begins shift (low + 1Z) }
  else begin let y = (low + high) / 2Z in if time < quick_begins shift (y + 1Z) then year_among shift low y time else year_among shift (y + 1Z) high time end
[@@decreases high - low]
let rec (year_at @ total) (shift : t) (low : t @ ghost) (high : t @ ghost) (k : {k : years | all_years shift low high k}) (time : {s : t | begins shift low <= s && s < begins shift (high + 1Z)}) :
    {r : year | is_year shift r && r.opens <= time && time < r.ends} =
  ghost_ (all_years_def shift low high k);
  match k with One r -> r | Ahead (low, high) -> year_among shift low high time | Two (m, a, b) -> let y = ghost_ ((low + high) / 2Z) in let z = ghost_ (y + 1Z) in if time < m then year_at shift low y a time else year_at shift z high b time

let rec (onward @ total) (shift : t) (start : t) (stop : {s : t | start < s && s <= begins shift 2100Z}) (k : {k : years | all_years shift 1899Z 2099Z k}) (r : {r : year | is_year shift r && start < r.ends && r.opens < stop}) :
    {o : season | o === season_from shift start stop r.is 2099Z} =
  let y = r.is in
  let here = { year = y; part = (if stop < r.ends then stop else r.ends) - (if r.opens < start then start else r.opens) } in
  ghost_ (season_from_def shift start stop y 2099Z; overlap_def shift start stop y; later_begins shift (y + 1Z));
  if stop <= r.ends then begin ghost_ (if y < 2099Z then after shift start stop (y + 1Z) else ()); here end
  else begin
    ghost_ (up_to shift 1899Z (y + 1Z));
    let next = year_at shift (ghost_ 1899Z) (ghost_ 2099Z) k r.ends in ghost_ (same_year shift (y + 1Z) next.is r.ends);
    let later = onward shift start stop k next in if later.part <= here.part then here else later
  end
[@@decreases 2099Z - r.is]
let (quick_season @ total) (shift : t) (k : {k : years | all_years shift 1899Z 2099Z k}) (start : t) (stop : {s : t | span shift start s}) : {r : season | r === season_of shift start stop} =
  let r = year_at shift (ghost_ 1899Z) (ghost_ 2099Z) k start in ghost_ (season_of_def shift start stop; before_it shift start stop 1899Z r.is); onward shift start stop k r

(* Every period that is not refused is within these years. *)
let (in_span @ total) (shift : {s : t | -50_400Z <= s && s <= 50_400Z}) (start : {s : t | -2_208_988_800Z <= s}) (stop : {s : t | start < s && s <= 4_102_444_799Z}) : {o : unit | span shift start stop} =
  begins_def shift 1899Z; begins_def shift 2100Z; first_of_july_def 1899Z; first_of_july_def 2100Z; first_is 1899Z; first_is 2100Z; days_before_def 1899Z; days_before_def 2100Z; leaps_before_def 1899Z; leaps_before_def 2100Z;
  is_leap_def 1899Z; is_leap_def 2100Z
