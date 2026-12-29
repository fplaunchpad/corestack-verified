(* Section 1 of rule_7.md and the refusals of sections 2, 2b and 3: whether each part is in its range. Definition, and also the code.
   The names are 11 Size, 12 Window, 13 Day, 14 Rain, 15 Band, 16 Quality, 17 Weight, 18 Least and 19 Scale. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] in_ (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] in_or_missing (low : t) (v : t option) (high : t) : bool = match v with None -> true | Some v -> in_ low v high

let[@def] window_in (w : window) : bool = in_ 0Z w.from 84_005Z && in_ 0Z w.behind 84_005Z && in_ 1Z (w.behind - w.from) 366Z
let[@def] rec windows_in (l : window list) : bool = match l with [] -> true | w :: r -> window_in w && windows_in r
(* Each day is in its range and later than the one before it, which is [last]. *)
let[@def] rec days_rise (last : t) (l : day_rain list) : bool = match l with [] -> true | d :: r -> last < d.day && d.day <= 84_004Z && days_rise d.day r
let[@def] rec starts_rise (last : t) (l : t list) : bool = match l with [] -> true | f :: r -> last < f && f <= 84_004Z && starts_rise f r
let[@def] rec values_in (low : t) (high : t) (l : t option list) : bool = match l with [] -> true | v :: r -> in_or_missing low v high && values_in low high r
let[@def] rec rains_in (l : day_rain list) : bool = match l with [] -> true | d :: r -> values_in 0Z 10_000_000Z d.rain && rains_in r
let[@def] rec weights_in (l : t list) : bool = match l with [] -> true | w :: r -> in_ 1Z w 1_000_000_000Z && weights_in r
let[@def] scale_in (s : scale) : bool = in_ 1Z s.a 1_000_000_000Z && in_ 1Z s.b 1_000_000_000Z

let[@def] band_in (v : t option) : bool = in_or_missing (-32_768Z) v 32_767Z
let[@def] rec bands_in (l : shot list) : bool = match l with [] -> true | s :: r -> band_in s.red && band_in s.near && band_in s.third && bands_in r
let[@def] rec qualities_in (l : shot list) : bool = match l with [] -> true | s :: r -> in_or_missing 0Z s.quality 65_535Z && qualities_in r
let[@def] rec all_bands_in (l : pixel list) : bool = match l with [] -> true | p :: r -> bands_in p.shots && all_bands_in r
let[@def] rec all_qualities_in (l : pixel list) : bool = match l with [] -> true | p :: r -> qualities_in p.shots && all_qualities_in r
let[@def] rec pixels_weigh (l : pixel list) : bool = match l with [] -> true | p :: r -> in_ 0Z p.weight 1_000_000_000Z && pixels_weigh r
let[@def] inside_in (i : inside) : bool = match i with Start -> true | Days n -> in_ 1Z n 8Z

let[@def] rain_refusal (r : rain_asked) : t =
  if not (in_ 1Z (many r.cells) 1_000Z && many r.days <= 84_005Z && in_ 1Z (many r.past) 200Z) then 11Z
  else if not (window_in r.season && windows_in r.past) then 12Z else if not (days_rise (-1Z) r.days) then 13Z else if not (rains_in r.days) then 14Z else if not (weights_in r.cells) then 17Z
  else if not (in_ 2Z r.least_years 200Z) then 18Z else if not (scale_in r.rain_scale && r.rain_scale.a <= 1_000Z * r.rain_scale.b) then 19Z else 0Z
let[@def] green_refusal (g : green_asked) : t =
  if not (many g.starts <= 5_000Z && in_ 1Z (many g.pixels) 1_000Z && in_ 1Z (many g.windows) 200Z && many g.pixels * many g.starts <= 1_000_000Z) then 11Z
  else if not (windows_in g.windows && inside_in g.inside) then 12Z else if not (starts_rise (-1Z) g.starts) then 13Z
  else if not (all_bands_in g.pixels && in_ (-32_768Z) g.lo 32_767Z && in_ (-32_768Z) g.hi 32_767Z && g.lo <= g.hi) then 15Z
  else if not (all_qualities_in g.pixels) then 16Z else if not (pixels_weigh g.pixels) then 17Z else if not (in_ 1Z g.least_values 200Z) then 18Z else if not (scale_in g.green_scale) then 19Z else 0Z
let[@def] cells_refusal (q : cells_asked) : t = let why = rain_refusal q.each in if why <> 0Z then why else if not (in_ 1Z q.fine 1_000_000_000_000Z) then 19Z else 0Z
let[@def] refusal_of (n : question) : t = match n with Rain r -> rain_refusal r | Green g -> green_refusal g | Cells q -> cells_refusal q
