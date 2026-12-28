(* The whole report, said twice: an input is refused exactly when [plain_report.ml] does not accept it, and
   otherwise every figure is the one that [plain_report.ml] says. *)
open Values
open Plain_report
open Plain_input
open Report_spec

type line_places = { u : Tools.quotient; v : Tools.quotient }

let (slope_places @ total) (top : Slope.top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : Plain_trend.size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) (q : {q : int | Tools.is_slope r a n q}) :
    {w : line_places | Plain.is_slope a n w.u w.v q} =
  let w = Plain_slope.slope_plain top r a n (fun y -> each y) q in { u = w.Plain_slope.x; v = w.Plain_slope.y }

(* A report that is right says the same as [plain_report.ml]. *)
let (same_report @ total) (i : {i : input | valid i}) (r : {r : report | right i r}) : {w : places | says i r w} =
  let _ = gone in
  ghost_ (valid_def i; good_lists_def i; good_arguments_def i; between_def 1 100 i.n; between_def 0 260 i.k; between_def 1 100 i.least; between_def 0 99 i.drop; between_def 0 1 i.level; between_def 0 1 i.by;
    present_def area i.farmland; right_def i r; right_means_def i r; right_trends_def i r; right_ndvi_def i r; right_shares_def i r; right_season_def i r);
  let n = i.n in let t = i.crit in
  let (intensity @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known crops i.intensity y = (item i.intensity y <> -1_000_000_000_000)} = Bounds.present_or_missing crops i.intensity n y in
  let (ndvi @ total) (y : {y : int | 0 <= y && y < i.k}) : {u : unit | known green i.ndvi y = (item i.ndvi y <> -1_000_000_000_000)} = Bounds.present_or_missing green i.ndvi i.k y in
  let (running @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known totals r.running y = (item r.running y <> -1_000_000_000_000)} =
    Fill.every_at (is_total i.storage) r.running y 0 n; item_def r.running y; known_def totals r.running y; Bounds.total_or_missing i.storage y (item r.running y) in
  let (yearly @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known green r.yearly y = (item r.yearly y <> -1_000_000_000_000)} =
    Fill.every_at (is_year_mean i) r.yearly y 0 n; item_def r.yearly y; known_def green r.yearly y; Bounds.year_mean_or_missing i y (item r.yearly y) in
  let one = if i.n <= i.drop then { u = { Tools.rise = 0; steps = 1 }; v = { Tools.rise = 0; steps = 1 } }
    else slope_places 30_000 crops i.intensity (n - i.drop) (fun y -> intensity y) r.intensity_slope in
  let two = if i.by = 0 then slope_places 1_000_000 green i.ndvi i.k (fun y -> ndvi y) r.ndvi_slope else slope_places 1_000_000 green r.yearly n (fun y -> yearly y) r.ndvi_slope in
  let dry = Plain_season.weeks_plain i in
  let longest = Plain_season.spell_max_plain i in
  let onset = Plain_season.onset_plain i in
  let w = { ix = one.u; iy = one.v; nx = two.u; ny = two.v; moderate = dry.Plain_season.m; severe = dry.Plain_season.s; longest; first = onset.Plain_season.first; last = onset.Plain_season.last } in
  ghost_ (
    says_def i r w; says_means_def i r; says_trends_def i r w; says_season_def i r w;
    Plain_figures.mean_plain water i.rain n i.least r.rain_mean; Plain_figures.mean_plain water i.runoff n i.least r.runoff_mean; Plain_figures.mean_plain change i.storage n i.least r.storage_mean;
    Plain_figures.mean_plain crops i.intensity n i.least r.intensity_mean; Plain_figures.mean_plain green i.ndvi i.k 1 r.ndvi_mean; Plain_figures.spell_plain i.spell n i.least r.spell_mean;
    Plain_figures.kharif_plain i r.kharif_share; Plain_figures.land_plain i.one n i.farmland i.least r.one_share; Plain_figures.land_plain i.two n i.farmland i.least r.two_share;
    Plain_figures.land_plain i.three n i.farmland i.least r.three_share;
    Plain_trend.trend_plain water i.rain n t (fun y -> Bounds.present_or_missing water i.rain n y); Plain_trend.trend_plain change i.storage n t (fun y -> Bounds.present_or_missing change i.storage n y);
    Plain_trend.trend_plain totals r.running n t (fun y -> running y); Plain_trend.trend_plain green r.yearly n t (fun y -> yearly y); Plain_trend.trend_plain green i.ndvi i.k t (fun y -> ndvi y);
    (if i.n <= i.drop then () else Plain_trend.trend_plain crops i.intensity (n - i.drop) t (fun y -> intensity y));
    all_pass ((adds_up i.storage) r.running) n (fun y -> Plain_season.running_plain i r.running y);
    Fill.every_from (is_yearly i) r.yearly 0 n (fun y -> Fill.every_at (is_year_mean i) r.yearly y 0 n; Vox_iarray.at_get r.yearly y; Plain_figures.yearly_plain i y (Iarray.Refined.get r.yearly y));
    Plain_season.category_plain i);
  w

(* And the other way round: [plain_report.ml] says it of no other report. *)
let (only_report @ total) (i : {i : input | valid i}) (r : report) (w : {w : places | says i r w}) : {u : unit | right i r} =
  let _ = gone in
  valid_def i; good_lists_def i; good_arguments_def i; between_def 1 100 i.n; between_def 0 260 i.k; between_def 1 100 i.least; between_def 0 99 i.drop; between_def 0 1 i.level; between_def 0 1 i.by;
  present_def area i.farmland; right_def i r; right_means_def i r; right_trends_def i r; right_ndvi_def i r; right_shares_def i r; right_season_def i r;
  says_def i r w; says_means_def i r; says_trends_def i r w; says_season_def i r w;
  let n = i.n in let t = i.crit in
  Plain_figures.mean_plain water i.rain n i.least r.rain_mean; Plain_figures.mean_plain water i.runoff n i.least r.runoff_mean; Plain_figures.mean_plain change i.storage n i.least r.storage_mean;
  Plain_figures.mean_plain crops i.intensity n i.least r.intensity_mean; Plain_figures.mean_plain green i.ndvi i.k 1 r.ndvi_mean; Plain_figures.spell_plain i.spell n i.least r.spell_mean;
  Plain_figures.kharif_plain i r.kharif_share; Plain_figures.land_plain i.one n i.farmland i.least r.one_share; Plain_figures.land_plain i.two n i.farmland i.least r.two_share;
  Plain_figures.land_plain i.three n i.farmland i.least r.three_share;
  Fill.every_from (is_total i.storage) r.running 0 n (fun y -> Plain_season.running_only i r.running y; Vox_iarray.at_get r.running y; item_def r.running y);
  Fill.every_from (is_year_mean i) r.yearly 0 n (fun y -> Fill.every_at (is_yearly i) r.yearly y 0 n; Vox_iarray.at_get r.yearly y; Plain_figures.yearly_plain i y (Iarray.Refined.get r.yearly y));
  let (intensity @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known crops i.intensity y = (item i.intensity y <> -1_000_000_000_000)} = Bounds.present_or_missing crops i.intensity n y in
  let (ndvi @ total) (y : {y : int | 0 <= y && y < i.k}) : {u : unit | known green i.ndvi y = (item i.ndvi y <> -1_000_000_000_000)} = Bounds.present_or_missing green i.ndvi i.k y in
  let (running @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known totals r.running y = (item r.running y <> -1_000_000_000_000)} =
    Fill.every_at (is_total i.storage) r.running y 0 n; item_def r.running y; known_def totals r.running y; Bounds.total_or_missing i.storage y (item r.running y) in
  let (yearly @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known green r.yearly y = (item r.yearly y <> -1_000_000_000_000)} =
    Fill.every_at (is_year_mean i) r.yearly y 0 n; item_def r.yearly y; known_def green r.yearly y; Bounds.year_mean_or_missing i y (item r.yearly y) in
  Plain_trend.trend_plain water i.rain n t (fun y -> Bounds.present_or_missing water i.rain n y); Plain_trend.trend_plain change i.storage n t (fun y -> Bounds.present_or_missing change i.storage n y);
  Plain_trend.trend_plain totals r.running n t (fun y -> running y); Plain_trend.trend_plain green r.yearly n t (fun y -> yearly y); Plain_trend.trend_plain green i.ndvi i.k t (fun y -> ndvi y);
  (if i.n <= i.drop then () else begin
    Plain_trend.trend_plain crops i.intensity (n - i.drop) t (fun y -> intensity y);
    Plain_slope.only_slope 30_000 crops i.intensity (n - i.drop) (fun y -> intensity y) w.ix w.iy r.intensity_slope end);
  (if i.by = 1 then Plain_slope.only_slope 1_000_000 green r.yearly n (fun y -> yearly y) w.nx w.ny r.ndvi_slope
   else Plain_slope.only_slope 1_000_000 green i.ndvi i.k (fun y -> ndvi y) w.nx w.ny r.ndvi_slope);
  Plain_season.category_plain i; Plain_season.weeks_only i w.moderate w.severe r.drought_weeks;
  let m = Plain_season.spell_max_plain i in let o = Plain_season.onset_plain i in
  (if enough i.spell n i.least then Plain_season.one_most i.spell n m w.longest else ());
  if enough i.onset n i.least then begin Plain_season.one_least i.onset n o.Plain_season.first w.first; Plain_season.one_most i.onset n o.Plain_season.last w.last end else ()

let nothing : places = let z = { Tools.rise = 0; steps = 1 } in { ix = z; iy = z; nx = z; ny = z; moderate = 0; severe = 0; longest = 0; first = 0; last = 0 }

(* The contract of the program in the words of [plain_report.ml] alone. *)
let (report_says @ total) (i : input) (answer : {a : report option | match a with None -> not (valid i) | Some r -> valid i && right i r}) :
    {w : places | match answer with None -> not (accepted i) | Some r -> accepted i && says i r w} =
  ghost_ (same_input i);
  match answer with None -> nothing | Some r -> same_report i r

(* {1 Some input is accepted}  One year with rain 5 and nothing else, and one date. *)

let five : int iarray = [: 5 :]
let empty : int iarray = [: -1_000_000_000_000 :]
let ones : int iarray = [: 1 :]
let week : int iarray = [: 2 :]
let labels : int iarray iarray = [: week :]
let smallest : input = {
  n = 1; k = 1; rain = five; kharif = empty; runoff = empty; storage = empty; intensity = empty; one = empty; two = empty; three = empty; farmland = 0; labels; spell = empty; onset = empty;
  ndvi = empty; season = ones; least = 1; drop = 0; crit = 0; level = 0; weeks = 1; sure = 0; peak = 0; by = 0; dates = 1 }

let (some_input @ total) () : {u : unit | valid smallest && accepted smallest} =
  let i = smallest in
  same_input i; accepted_def i; good_numbers_def i; good_lengths_def i; fits_def 0 100_000_000_000_000 0;
  all_pass (good_year i) 1 (fun y -> good_year_def i y; item_def five y; item_def empty y; Vox_iarray.at_get labels 0; item_def week 0; is_date_def (-1_000_000_000_000);
    fits_def 0 100_000_000 5; fits_def 0 100_000_000 (-1_000_000_000_000); fits_def (-100_000_000) 100_000_000 (-1_000_000_000_000); fits_def 0 30_000 (-1_000_000_000_000);
    fits_def 0 100_000_000_000_000 (-1_000_000_000_000); fits_def 0 53 (-1_000_000_000_000));
  all_pass (good_date i) 1 (fun d -> good_date_def i d; item_def empty d; item_def ones d; fits_def (-1_000_000) 1_000_000 (-1_000_000_000_000))
