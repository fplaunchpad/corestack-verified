(* A question is refused by the definition exactly when the second statement refuses it, with the same name. *)
open Bigint
open Word_spec
open Common_plain
open Asked_spec
open Range_spec
open Reading_laws
open Plain_range

let rec (amount_is @ total) (l : ('a : immutable_data) list) : {u : unit | many l = amount_of l && 0Z <= amount_of l} = amount_of_def l; many_none l; match l with [] -> () | v :: r -> amount_is r; many_step v r
let (is_there @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (off low v high)} = in__def low v high; off_def low v high
let (is_known_there @ total) (low : t) (v : t option) (high : t) : {u : unit | in_or_missing low v high === not (off_known low v high)} =
  in_or_missing_def low v high; off_known_def low v high; match v with Some v -> is_there low v high | None -> ()
let (window_is @ total) (w : window) : {u : unit | window_in w === not (bad_window w)} = window_in_def w; bad_window_def w; in__def 0Z w.from 84_005Z; in__def 0Z w.behind 84_005Z; in__def 1Z (w.behind - w.from) 366Z
let rec (windows_are @ total) (l : window list) : {u : unit | windows_in l === not (some_bad_window l)} = windows_in_def l; some_bad_window_def l; match l with [] -> () | w :: r -> window_is w; windows_are r
let rec (starts_are @ total) (last : {d : t | -1Z <= d}) (l : t list) : {u : unit | starts_rise last l === (not (bad_day l) && (match l with [] -> true | f :: _ -> last < f))} =
  starts_rise_def last l; bad_day_def l; match l with [] -> () | f :: r -> off_def 0Z f 84_004Z; if last < f then starts_are f r else ()
let rec (days_are @ total) (last : t) (l : day_rain list) : {u : unit | days_rise last l === starts_rise last (days_in l)} =
  days_rise_def last l; days_in_def l; starts_rise_def last (days_in l); match l with [] -> () | d :: r -> days_are d.day r
let rec (values_are @ total) (low : t) (high : t) (l : t option list) : {u : unit | values_in low high l === not (bad_value l low high)} =
  values_in_def low high l; bad_value_def l low high; match l with [] -> () | v :: r -> is_known_there low v high; values_are low high r
let rec (rains_are @ total) (l : day_rain list) : {u : unit | rains_in l === not (bad_rain l)} = rains_in_def l; bad_rain_def l; match l with [] -> () | d :: r -> values_are 0Z 10_000_000Z d.rain; rains_are r
let rec (weights_are @ total) (l : t list) : {u : unit | weights_in l === not (bad_weight l)} = weights_in_def l; bad_weight_def l; match l with [] -> () | w :: r -> is_there 1Z w 1_000_000_000Z; weights_are r
let (scale_is @ total) (s : scale) : {u : unit | scale_in s === not (bad_scale s) && (not (scale_in s) || (1Z <= s.a && 1Z <= s.b))} =
  scale_in_def s; bad_scale_def s; is_there 1Z s.a 1_000_000_000Z; is_there 1Z s.b 1_000_000_000Z; in__def 1Z s.a 1_000_000_000Z; in__def 1Z s.b 1_000_000_000Z
let rec (bands_are @ total) (l : shot list) : {u : unit | bands_in l === not (bad_band l)} =
  bands_in_def l; bad_band_def l;
  match l with [] -> () | s :: r -> band_in_def s.red; band_in_def s.near; band_in_def s.third; is_known_there (-32_768Z) s.red 32_767Z; is_known_there (-32_768Z) s.near 32_767Z; is_known_there (-32_768Z) s.third 32_767Z; bands_are r
let rec (qualities_are @ total) (l : shot list) : {u : unit | qualities_in l === not (bad_quality l)} = qualities_in_def l; bad_quality_def l; match l with [] -> () | s :: r -> is_known_there 0Z s.quality 65_535Z; qualities_are r
let rec (pixels_are @ total) (l : pixel list) : {u : unit | all_bands_in l === not (some_bad_band l) && all_qualities_in l === not (some_bad_quality l) && pixels_weigh l === not (bad_weight (weights_of l))} =
  all_bands_in_def l; some_bad_band_def l; all_qualities_in_def l; some_bad_quality_def l; pixels_weigh_def l; weights_of_def l; bad_weight_def (weights_of l);
  match l with [] -> () | p :: r -> bands_are p.shots; qualities_are p.shots; is_there 1Z p.weight 1_000_000_000Z; pixels_are r
let (inside_is @ total) (i : inside) : {u : unit | inside_in i === not (bad_inside i)} = inside_in_def i; bad_inside_def i; match i with Start -> () | Days n -> is_there 1Z n 8Z

(* What a question that is not refused has, as far as the figures need it. *)
let[@def] is_sound_rain (r : rain_asked) : bool = starts_rise (-1Z) (days_in r.days) && 1Z <= r.rain_scale.a && 1Z <= r.rain_scale.b && 2Z <= r.least_years && not (bad_window r.season) && not (some_bad_window r.past)
let[@def] is_sound_green (g : green_asked) : bool = 1Z <= g.green_scale.a && 1Z <= g.green_scale.b && 1Z <= g.least_values && pixels_weigh g.pixels && inside_in g.inside
let[@def] is_sound_cells (q : cells_asked) : bool = is_sound_rain q.each && 1Z <= q.fine && not (bad_weight q.each.cells)
let[@def] is_sound (n : question) : bool = match n with Rain r -> is_sound_rain r | Green g -> is_sound_green g | Cells q -> is_sound_cells q

let (rain_refused @ total) (r : rain_asked) : {u : unit | rain_refusal r = first_reason (rain_checks r) && (rain_refusal r <> 0Z || is_sound_rain r)} =
  rain_refusal_def r; rain_checks_def r; is_sound_rain_def r; amount_is r.cells; amount_is r.days; amount_is r.past; is_there 1Z (many r.cells) 1_000Z; is_there 1Z (many r.past) 200Z; window_is r.season; windows_are r.past;
  days_are (-1Z) r.days; starts_are (-1Z) (days_in r.days); bad_day_def (days_in r.days); rains_are r.days; weights_are r.cells; is_there 2Z r.least_years 200Z; in__def 2Z r.least_years 200Z; scale_is r.rain_scale;
  (match days_in r.days with [] -> () | f :: _ -> off_def 0Z f 84_004Z);
  match rain_checks r with
  | [ a; b; c; d; e; f; g ] ->
    first_reason_def [ a; b; c; d; e; f; g ]; first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
  | _ -> ()
let (green_refused @ total) (n : green_asked) : {u : unit | green_refusal n = first_reason (green_checks n) && (green_refusal n <> 0Z || is_sound_green n)} =
  green_refusal_def n; green_checks_def n; is_sound_green_def n; amount_is n.starts; amount_is n.pixels; amount_is n.windows; is_there 1Z (many n.pixels) 1_000Z; is_there 1Z (many n.windows) 200Z; windows_are n.windows; inside_is n.inside;
  starts_are (-1Z) n.starts; bad_day_def n.starts; (match n.starts with [] -> () | f :: _ -> off_def 0Z f 84_004Z); pixels_are n.pixels; is_there (-32_768Z) n.lo 32_767Z; is_there (-32_768Z) n.hi 32_767Z;
  is_there 1Z n.least_values 200Z; in__def 1Z n.least_values 200Z; scale_is n.green_scale;
  match green_checks n with
  | [ a; b; c; d; e; f; g; h ] ->
    first_reason_def [ a; b; c; d; e; f; g; h ]; first_reason_def [ b; c; d; e; f; g; h ]; first_reason_def [ c; d; e; f; g; h ]; first_reason_def [ d; e; f; g; h ]; first_reason_def [ e; f; g; h ]; first_reason_def [ f; g; h ]; first_reason_def [ g; h ];
    first_reason_def [ h ]; first_reason_def []
  | _ -> ()
(* No check has the number 0. *)
let[@def] rec all_named (l : check list) : bool = match l with [] -> true | c :: r -> c.code <> 0Z && all_named r
let rec (reason_behind @ total) (l : {l : check list | all_named l}) (m : check list) : {u : unit | first_reason (and_then l m) = (if first_reason l <> 0Z then first_reason l else first_reason m)} =
  and_then_def l m; first_reason_def l; first_reason_def (and_then l m); all_named_def l; match l with [] -> () | _ :: r -> reason_behind r m
let (rain_named @ total) (r : rain_asked) : {u : unit | all_named (rain_checks r)} =
  rain_checks_def r;
  match rain_checks r with
  | [ a; b; c; d; e; f; g ] -> all_named_def [ a; b; c; d; e; f; g ]; all_named_def [ b; c; d; e; f; g ]; all_named_def [ c; d; e; f; g ]; all_named_def [ d; e; f; g ]; all_named_def [ e; f; g ]; all_named_def [ f; g ]; all_named_def [ g ]; all_named_def []
  | _ -> ()
let (first_reason_of_rain @ total) (r : rain_asked) : {u : unit | first_reason (rain_checks r) <> 0Z || not (bad_weight r.cells)} =
  rain_checks_def r;
  match rain_checks r with
  | [ a; b; c; d; e; f; g ] -> first_reason_def [ a; b; c; d; e; f; g ]; first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]
  | _ -> ()
let (cells_refused @ total) (q : cells_asked) : {u : unit | cells_refusal q = first_reason (cells_checks q) && (cells_refusal q <> 0Z || is_sound_cells q)} =
  let c = { code = 19Z; holds_ = off 1Z q.fine 1_000_000_000_000Z } in
  is_sound_cells_def q; rain_checks_def q.each; first_reason_of_rain q.each; cells_refusal_def q; cells_checks_def q; rain_refused q.each; rain_named q.each; reason_behind (rain_checks q.each) [ c ]; first_reason_def [ c ]; first_reason_def []; is_there 1Z q.fine 1_000_000_000_000Z; in__def 1Z q.fine 1_000_000_000_000Z
let (refused_is @ total) (n : question) : {u : unit | refusal_of n = first_reason (checks_of n) && (refusal_of n <> 0Z || is_sound n)} =
  refusal_of_def n; checks_of_def n; is_sound_def n; match n with Rain r -> rain_refused r | Green g -> green_refused g | Cells q -> cells_refused q
