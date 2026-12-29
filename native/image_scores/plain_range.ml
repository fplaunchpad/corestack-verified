(* Section 1 of rule_7.md and the refusals a second time: what is outside its range. Of the definition only the types of asked_spec.ml are used, that is the
   question itself. *)
open Bigint
open Word_spec
open Common_plain
open Asked_spec

let[@def] off (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def] off_known (low : t) (v : t option) (high : t) : bool = match v with Some v -> off low v high | None -> false
let[@def] rec amount_of (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: r -> amount_of r + 1Z

let[@def] bad_window (w : window) : bool = w.behind <= w.from || w.from + 366Z < w.behind || w.from < 0Z || 84_005Z < w.behind
let[@def] rec some_bad_window (l : window list) : bool = match l with [] -> false | w :: r -> some_bad_window r || bad_window w
(* A day that is outside its range, or that is not before the one behind it. *)
let[@def] rec bad_day (l : t list) : bool = match l with [] -> false | f :: r -> bad_day r || off 0Z f 84_004Z || (match r with [] -> false | n :: _ -> n <= f)
let[@def] rec days_in (l : day_rain list) : t list = match l with [] -> [] | d :: r -> d.day :: days_in r
let[@def] rec bad_value (l : t option list) (low : t) (high : t) : bool = match l with [] -> false | v :: r -> bad_value r low high || off_known low v high
let[@def] rec bad_rain (l : day_rain list) : bool = match l with [] -> false | d :: r -> bad_rain r || bad_value d.rain 0Z 10_000_000Z
let[@def] rec bad_weight (l : t list) : bool = match l with [] -> false | w :: r -> bad_weight r || off 1Z w 1_000_000_000Z
let[@def] bad_scale (s : scale) : bool = off 1Z s.a 1_000_000_000Z || off 1Z s.b 1_000_000_000Z

let[@def] rec bad_band (l : shot list) : bool = match l with [] -> false | s :: r -> bad_band r || off_known (-32_768Z) s.red 32_767Z || off_known (-32_768Z) s.near 32_767Z || off_known (-32_768Z) s.third 32_767Z
let[@def] rec bad_quality (l : shot list) : bool = match l with [] -> false | s :: r -> bad_quality r || off_known 0Z s.quality 65_535Z
let[@def] rec some_bad_band (l : pixel list) : bool = match l with [] -> false | p :: r -> some_bad_band r || bad_band p.shots
let[@def] rec some_bad_quality (l : pixel list) : bool = match l with [] -> false | p :: r -> some_bad_quality r || bad_quality p.shots
let[@def] rec bad_cropland (l : pixel list) : bool = match l with [] -> false | p :: r -> bad_cropland r || off 0Z p.weight 1_000_000_000Z
let[@def] bad_inside (i : inside) : bool = match i with Start -> false | Days n -> off 1Z n 8Z

(* The refusals in the order of the rule: 11 Size, 12 Window, 13 Day, 14 Rain, 15 Band, 16 Quality, 17 Weight, 18 Least and 19 Scale. *)
let[@def] rain_checks (r : rain_asked) : check list =
  [ { code = 11Z; holds_ = off 1Z (amount_of r.cells) 1_000Z || 84_006Z <= amount_of r.days || off 1Z (amount_of r.past) 200Z }; { code = 12Z; holds_ = bad_window r.season || some_bad_window r.past };
    { code = 13Z; holds_ = bad_day (days_in r.days) }; { code = 14Z; holds_ = bad_rain r.days }; { code = 17Z; holds_ = bad_weight r.cells }; { code = 18Z; holds_ = off 2Z r.least_years 200Z };
    { code = 19Z; holds_ = bad_scale r.rain_scale || 1_000Z * r.rain_scale.b < r.rain_scale.a } ]
let[@def] green_checks (g : green_asked) : check list =
  [ { code = 11Z; holds_ = 5_001Z <= amount_of g.starts || off 1Z (amount_of g.pixels) 1_000Z || off 1Z (amount_of g.windows) 200Z || 1_000_000Z < amount_of g.starts * amount_of g.pixels };
    { code = 12Z; holds_ = some_bad_window g.windows || bad_inside g.inside }; { code = 13Z; holds_ = bad_day g.starts };
    { code = 15Z; holds_ = some_bad_band g.pixels || off (-32_768Z) g.lo 32_767Z || off (-32_768Z) g.hi 32_767Z || g.hi < g.lo }; { code = 16Z; holds_ = some_bad_quality g.pixels };
    { code = 17Z; holds_ = bad_cropland g.pixels }; { code = 18Z; holds_ = off 1Z g.least_values 200Z }; { code = 19Z; holds_ = bad_scale g.green_scale } ]
(* The checks of [l], and behind them those of [m]. *)
let[@def] rec and_then (l : check list) (m : check list) : check list = match l with [] -> m | c :: r -> c :: and_then r m
let[@def] cells_checks (q : cells_asked) : check list = and_then (rain_checks q.each) [ { code = 19Z; holds_ = off 1Z q.fine 1_000_000_000_000Z } ]
let[@def] checks_of (n : question) : check list = match n with Rain r -> rain_checks r | Green g -> green_checks g | Cells q -> cells_checks q
