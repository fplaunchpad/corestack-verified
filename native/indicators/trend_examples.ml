(* Examples of whole inputs, for the lists that have a trend and a slope, and for drought and onset. The numbers
   are those of [examples.ml] and [season_examples.ml]. Here each argument and each list has to be the right one. *)
open Values
open Tools
open Report_spec
open Examples

let gone : {m : int | m = missing && m = -1_000_000_000_000} = missing
let empty : int iarray = [: :]
let no_labels : int iarray iarray = [: :]

(* An input with nothing in it but arguments. *)
let[@def] bare (n : int) (k : int) (crit : int) (drop : int) (level : int) (by : int) (dates : int) : input = {
  n; k; rain = empty; kharif = empty; runoff = empty; storage = empty; intensity = empty; one = empty; two = empty; three = empty; farmland = missing; labels = no_labels;
  spell = empty; onset = empty; ndvi = empty; season = empty; least = 3; drop; crit; level; weeks = 5; sure = 0; peak = 0; by; dates }

(* {1 Lists with a trend} *)

let up : int iarray = [: 1; 1; 2; 3; 4 :]
let down : int iarray = [: 4; 3; 2; 1; 1 :]
let six : int iarray = [: 1; 1; 2; 3; 4; 0 :]
let steady : int iarray = [: 1; 0; 1; 1; 1 :]

let (values @ total) () : {u : unit | item up 0 = 1 && item up 1 = 1 && item up 2 = 2 && item up 3 = 3 && item up 4 = 4
    && item down 0 = 4 && item down 1 = 3 && item down 2 = 2 && item down 3 = 1 && item down 4 = 1 && Iarray.length up = 5 && Iarray.length down = 5
    && item six 0 = 1 && item six 1 = 1 && item six 2 = 2 && item six 3 = 3 && item six 4 = 4 && Iarray.length six = 6
    && item steady 0 = 1 && item steady 1 = 0 && item steady 2 = 1 && item steady 3 = 1 && item steady 4 = 1 && Iarray.length steady = 5} =
  item_def up 0; item_def up 1; item_def up 2; item_def up 3; item_def up 4; item_def down 0; item_def down 1; item_def down 2; item_def down 3; item_def down 4;
  item_def six 0; item_def six 1; item_def six 2; item_def six 3; item_def six 4; item_def steady 0; item_def steady 1; item_def steady 2; item_def steady 3; item_def steady 4

(* The changes 1, 0, 1, 1, 1 of storage add up to 1, 1, 2, 3, 4. *)
let (running @ total) (y : {y : int | 0 <= y && y < 5}) (v : {v : int | (is_total steady) y v}) : {u : unit | v = item up y} =
  values (); is_total_def steady y v; Means.total_def change steady 0 (y + 1) missing;
  let (one @ total) (j : {j : int | 0 <= j && j <= 5}) : {u : unit | j = 0 || known change steady (j - 1)} =
    known_def change steady (j - 1); present_def change (item steady (j - 1)); if j = 0 || j = 1 || j = 2 || j = 3 || j = 4 then () else () in
  one 1; one 2; one 3; one 4; one 5;
  Means.count_def change steady 0 5; Means.count_def change steady 0 4; Means.count_def change steady 0 3; Means.count_def change steady 0 2; Means.count_def change steady 0 1; Means.count_def change steady 0 0;
  Means.sum_def change steady 0 5; Means.sum_def change steady 0 4; Means.sum_def change steady 0 3; Means.sum_def change steady 0 2; Means.sum_def change steady 0 1; Means.sum_def change steady 0 0;
  if y = 0 || y = 1 || y = 2 || y = 3 then () else ()

type crit = {c : int | c = 384_145_882 || c = 408_510_638 || c = 408_510_639}

(* Rain falls and the running total rises. [crit] decides both, and [level] the list for groundwater. *)
let (water_trends @ total) (crit : crit) (level : {l : int | l = 0 || l = 1})
    (r : {r : report | right_trends { (bare 5 0 crit 0 level 0 1) with rain = up; intensity = (if level = 1 then down else up); storage = (if level = 1 then steady else down) } r}) :
    {u : unit | r.rain_trend = (if crit = 408_510_639 then 0 else 1) && r.intensity_trend = (if crit = 408_510_639 then 0 else if level = 1 then -1 else 1)
      && r.ground_trend = (if crit = 408_510_639 then 0 else if level = 1 then 1 else -1)} =
  let i = { (bare 5 0 crit 0 level 0 1) with rain = up; intensity = (if level = 1 then down else up); storage = (if level = 1 then steady else down) } in
  bare_def 5 0 crit 0 level 0 1; right_trends_def i r; values (); trends water up down; trends change up down; trends crops up down;
  if level = 1 then begin
    let t = r.running in
    let (same @ total) (y : {y : int | 0 <= y && y < 5}) : {u : unit | item t y = item up y} =
      Fill.every_at (is_total steady) t y 0 5; item_def t y; running y (item t y) in
    same 0; same 1; same 2; same 3; same 4; trends totals t down
  end else ()

(* The last of the six years is left out with [drop] = 1. *)
let (five_of_six @ total) (r : {r : report | right_trends { (bare 6 0 384_145_882 1 0 0 1) with intensity = six } r}) : {u : unit | r.intensity_trend = 1} =
  let i = { (bare 6 0 384_145_882 1 0 0 1) with intensity = six } in
  bare_def 6 0 384_145_882 1 0 0 1; right_trends_def i r; values (); trends crops six down

(* NDVI by date, with fewer years than dates, and by year. *)
let (ndvi_trends @ total) (by : {b : int | b = 0 || b = 1}) (crit : crit)
    (r : {r : report | right_ndvi { (bare (if by = 0 then 2 else 5) (if by = 0 then 5 else 0) crit 0 0 by 1) with ndvi = up } r && (by = 0 || r.yearly === down)}) :
    {u : unit | r.ndvi_trend = (if crit = 408_510_639 then 0 else if by = 0 then 1 else -1)} =
  let n = if by = 0 then 2 else 5 in let k = if by = 0 then 5 else 0 in
  let i = { (bare n k crit 0 0 by 1) with ndvi = up } in
  bare_def n k crit 0 0 by 1; right_ndvi_def i r; values (); trends green up down

(* {1 Lists with a slope}  10, a gap, 9, 12, and a year more. *)

let gaps : int iarray = [: 10; -1_000_000_000_000; 9; 12; 77 :]
let four : int iarray = [: 10; -1_000_000_000_000; 9; 12 :]
let (gap_values @ total) () : {u : unit | item four 0 = 10 && item four 1 = -1_000_000_000_000 && item four 2 = 9 && item four 3 = 12 && Iarray.length four = 4
    && item gaps 0 = 10 && item gaps 1 = -1_000_000_000_000 && item gaps 2 = 9 && item gaps 3 = 12 && Iarray.length gaps = 5} =
  item_def gaps 0; item_def gaps 1; item_def gaps 2; item_def gaps 3; item_def four 0; item_def four 1; item_def four 2; item_def four 3

let (slope_of_four @ total) (top : Slope.top) (r : {r : wide | -top <= r.low && r.high <= top}) (a : gap) (q : {q : int | is_slope r a 4 q}) : {u : unit | q = 67} =
  odd r a; Laws.slope_unique top r a 4 q 67

(* Of cropping one year is left out. With as many years left out as there are, nothing is left. *)
let (cropping_slope @ total) (drop : {d : int | d = 1 || d = 5}) (r : {r : report | right_trends { (bare 5 0 0 drop 0 0 1) with intensity = gaps } r}) :
    {u : unit | if drop = 1 then r.intensity_slope = 67 else r.intensity_slope = missing && r.intensity_trend = missing} =
  let i = { (bare 5 0 0 drop 0 0 1) with intensity = gaps } in
  bare_def 5 0 0 drop 0 0 1; right_trends_def i r; gap_values ();
  if drop = 1 then slope_of_four 30_000 crops gaps r.intensity_slope else ()

let (ndvi_slopes @ total) (by : {b : int | b = 0 || b = 1})
    (r : {r : report | right_ndvi { (bare (if by = 0 then 2 else 4) (if by = 0 then 4 else 0) 0 0 0 by 1) with ndvi = four } r && (by = 0 || r.yearly === four)}) :
    {u : unit | r.ndvi_slope = 67} =
  let n = if by = 0 then 2 else 4 in let k = if by = 0 then 4 else 0 in
  let i = { (bare n k 0 0 0 by 1) with ndvi = four } in
  bare_def n k 0 0 0 by 1; right_ndvi_def i r; gap_values (); slope_of_four 1_000_000 green four r.ndvi_slope

(* {1 The mean of a year}  The first year has the values -9 and -12 and a gap, and the second one -7. *)

let dates : int iarray = [: -9; -1_000_000_000_000; -12; -7 :]
let seasons : int iarray = [: 1; 1; 1; 2 :]

let (years @ total) (wanted : {d : int | d = 1 || d = 2}) (v : {v : int | (is_year_mean { (bare 3 4 0 0 0 1 wanted) with ndvi = dates; season = seasons }) 0 v})
    (w : {w : int | (is_year_mean { (bare 3 4 0 0 0 1 wanted) with ndvi = dates; season = seasons }) 1 w}) :
    {u : unit | v = -10 && w = (if wanted = 1 then -7 else missing)} =
  let i = { (bare 3 4 0 0 0 1 wanted) with ndvi = dates; season = seasons } in
  bare_def 3 4 0 0 0 1 wanted; is_year_mean_def i 0 v; is_year_mean_def i 1 w;
  item_def dates 0; item_def dates 1; item_def dates 2; item_def dates 3; item_def seasons 0; item_def seasons 1; item_def seasons 2; item_def seasons 3;
  let (one @ total) (j : {j : int | 0 <= j && j < 4}) : {u : unit | (ndvi_or_0 dates) j = (if j = 1 then 0 else item dates j) && (ndvi_there dates) j = (if j = 1 then 0 else 1)} =
    ndvi_or_0_def dates j; ndvi_there_def dates j; known_def green dates j; present_def green (item dates j); if j = 0 || j = 1 || j = 2 then () else () in
  one 0; one 1; one 2; one 3;
  let (year @ total) (y : {y : int | y = 1 || y = 2}) : {u : unit | year_sum i y = (if y = 1 then -21 else -7) && year_count i y = (if y = 1 then 2 else 1)} =
    let s = item seasons in let a = ndvi_or_0 dates in let b = ndvi_there dates in
    year_sum_def i y; year_count_def i y;
    By_key.sum_def s a y 4; By_key.sum_def s a y 3; By_key.sum_def s a y 2; By_key.sum_def s a y 1; By_key.sum_def s a y 0;
    By_key.sum_def s b y 4; By_key.sum_def s b y 3; By_key.sum_def s b y 2; By_key.sum_def s b y 1; By_key.sum_def s b y 0 in
  year 1; year 2;
  Rounding.rounds_def Rounding.Nearest (-21) 2 v; Rounding.Exact.nearest_def (-21) 2 v; Rounding.rounds_def Rounding.Nearest (-7) 1 w; Rounding.Exact.nearest_def (-7) 1 w

(* The list has all three years, and the last one has no date. *)
let (yearly @ total) (r : {r : report | right_ndvi { (bare 3 4 0 0 0 1 1) with ndvi = dates; season = seasons } r}) :
    {u : unit | Iarray.length r.yearly = 3 && item r.yearly 0 = -10 && item r.yearly 1 = -7 && item r.yearly 2 = missing} =
  let i = { (bare 3 4 0 0 0 1 1) with ndvi = dates; season = seasons } in
  let t = r.yearly in
  bare_def 3 4 0 0 0 1 1; right_ndvi_def i r; Fill.every_at (is_year_mean i) t 0 0 3; Fill.every_at (is_year_mean i) t 1 0 3; Fill.every_at (is_year_mean i) t 2 0 3;
  item_def t 0; item_def t 1; item_def t 2; years 1 (item t 0) (item t 1); is_year_mean_def i 2 (item t 2);
  item_def seasons 0; item_def seasons 1; item_def seasons 2; item_def seasons 3; year_count_def i 3;
  let k = item seasons in let b = ndvi_there dates in
  By_key.sum_def k b 3 4; By_key.sum_def k b 3 3; By_key.sum_def k b 3 2; By_key.sum_def k b 3 1; By_key.sum_def k b 3 0

(* After a gap there is no running total. *)
let broken : int iarray = [: 1; -1_000_000_000_000; 2 :]
let (no_total @ total) (a : {v : int | (is_total broken) 0 v}) (b : {v : int | (is_total broken) 1 v}) (c : {v : int | (is_total broken) 2 v}) : {u : unit | a = 1 && b = missing && c = missing} =
  let l = broken in
  is_total_def l 0 a; is_total_def l 1 b; is_total_def l 2 c; Means.total_def change l 0 1 missing; Means.total_def change l 0 2 missing; Means.total_def change l 0 3 missing;
  item_def l 0; item_def l 1; item_def l 2; known_def change l 0; known_def change l 1; known_def change l 2; present_def change 1; present_def change missing; present_def change 2;
  Means.count_def change l 0 3; Means.count_def change l 0 2; Means.count_def change l 0 1; Means.count_def change l 0 0; Means.sum_def change l 0 1; Means.sum_def change l 0 0

(* {1 Drought, spells and onset}  Four years as in [season_examples.ml]. *)

let longest : int iarray = [: 1; 2; -1_000_000_000_000; -1_000_000_000_000 :]

let[@def] four_years (weeks : int) (sure : int) (peak : int) (least : int) : input =
  { (bare 4 0 0 0 0 0 1) with labels = Season_examples.labels; spell = longest; least; weeks; sure; peak }

let (drought @ total) (r : {r : report | right_season (four_years 4 0 0 2) r}) (s : {s : report | right_season (four_years 4 1 1 2) s})
    (t : {t : report | right_season (four_years 5 0 1 2) t}) (u : {u : report | right_season (four_years 4 0 0 3) u}) :
    {x : unit | r.drought_category = 1 && r.drought_weeks = 5 && r.spell_max = 2 && s.drought_category = missing && s.drought_weeks = 4 && t.drought_category = 0 && t.drought_weeks = 4
      && u.drought_category = missing && u.drought_weeks = missing && u.spell_max = missing} =
  bare_def 4 0 0 0 0 0 1; four_years_def 4 0 0 2; four_years_def 4 1 1 2; four_years_def 5 0 1 2; four_years_def 4 0 0 3;
  right_season_def (four_years 4 0 0 2) r; right_season_def (four_years 4 1 1 2) s; right_season_def (four_years 5 0 1 2) t; right_season_def (four_years 4 0 0 3) u;
  Season_examples.category (); Season_examples.weeks ();
  let a = longest in
  item_def a 0; item_def a 1; item_def a 2; item_def a 3; Season_examples.best_of_four (item a) 1 2 ();
  known_def spells a 0; known_def spells a 1; known_def spells a 2; known_def spells a 3; present_def spells 1; present_def spells 2; present_def spells missing;
  Means.count_def spells a 0 4; Means.count_def spells a 0 3; Means.count_def spells a 0 2; Means.count_def spells a 0 1; Means.count_def spells a 0 0;
  spell_max_def a 4 2; spell_max_def a 4 3

let (onset @ total) (least : {l : int | l = 2 || l = 3}) (r : {r : report | right_season { (bare 3 0 0 0 0 0 1) with onset = Season_examples.onset; least } r}) :
    {u : unit | if least = 2 then r.onset_first = 531 && r.onset_last = 624 && r.onset_range = 24 else r.onset_first = missing && r.onset_last = missing && r.onset_range = missing} =
  let i = { (bare 3 0 0 0 0 0 1) with onset = Season_examples.onset; least } in
  bare_def 3 0 0 0 0 0 1; right_season_def i r; Season_examples.onsets ()
