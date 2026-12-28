open Stages
open Parts
open Shared_whole
module N = Source_spec
module O = Old_spec
module P = Old_grounded
module Q = Shared_sums
let[@def] nw (s : O.o_scene) : N.scene = { grid = s.grid; region = s.region; covers = s.covers; soil = s.soil; slope = s.slope; bins = s.bins }
let rec (nothing @ total) (a : int) : {u : unit | Arith.times 0 a = 0} = Arith.times_def 0 a; if 0 < a then nothing (a - 1) else ()
[@@decreases let a : int = a in if 0 < a then a else 0]
let (code_eq @ total) (s : O.o_scene) (j : int) (r : int) (c : int) :
  {u : unit | O.o_code s j r c = N.code (nw s) j r c && O.o_land_at s j r c === N.land_at (nw s) j r c && O.o_inside s r c = N.inside (nw s) r c
   && O.o_soil_known s r c = N.soil_known (nw s) r c && O.o_slope_known s r c = N.slope_known (nw s) r c} =
  nw_def s; O.o_code_def s j r c; N.code_def (nw s) j r c; O.o_land_at_def s j r c; N.land_at_def (nw s) j r c; O.o_inside_def s r c; N.inside_def (nw s) r c;
  O.o_soil_known_def s r c; N.soil_known_def (nw s) r c; O.o_slope_known_def s r c; N.slope_known_def (nw s) r c
let rec (known_line_eq @ total) (s : O.o_scene) (r : int) (col : int) (n : int) : {u : unit | O.o_known_line s r col n = N.known_line (nw s) r col n} =
  O.o_known_line_def s r col n; N.known_line_def (nw s) r col n; code_eq s 0 r (col + (n - 1)); if n <= 0 then () else known_line_eq s r col (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (known_lines_eq @ total) (s : O.o_scene) (row : int) (n : int) (col : int) (width : int) :
  {u : unit | O.o_known_lines s row n col width = N.known_lines (nw s) row n col width} =
  O.o_known_lines_def s row n col width; N.known_lines_def (nw s) row n col width;
  if n <= 0 then () else begin known_line_eq s (row + (n - 1)) col width; known_lines_eq s row (n - 1) col width end
[@@decreases let n : int = n in if 0 < n then n else 0]
let (land_of_eq @ total) (s : O.o_scene) (p : N.spot) : {u : unit | O.o_land_of s p === N.land_of (nw s) p && O.o_inside s p.r p.c = N.inside (nw s) p.r p.c} =
  O.o_land_of_def s p; N.land_of_def (nw s) p; code_eq s p.year p.r p.c
let rec (kinds_eq @ total) (s : O.o_scene) (m : int) (l : N.spot list) : {u : unit | O.o_kinds s m l = N.kinds (nw s) m l} =
  O.o_kinds_def s m l; N.kinds_def (nw s) m l;
  match l with [] -> () | p :: rest -> land_of_eq s p; kinds_eq s m rest; (match rest with [] -> () | q :: _ -> land_of_eq s q)
let (scene_eq @ total) (i : N.input) : {u : unit | nw (O.o_scene_of i) === N.scene_of i && (O.o_scene_of i).ground === i.ground} =
  nw_def (O.o_scene_of i); O.o_scene_of_def i; N.scene_of_def i

let rec (line_eq @ total) (m : Land_spec.measure) (s : O.o_scene) (j : int) (r : int) (col : int) (n : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in let at = N.share m t j in P.o_line m s j r col n = Q.along N.times at x r col n} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in let at = N.share m t j in let c = col + (n - 1) in
  P.o_line_def m s j r col n; Q.along_def N.times at x r col n; let p : Q.place = { r; c } in Q.value_def N.times at x p; N.share_def m t j p;
  N.times_def (at p) (x r); nothing (x r); code_eq s j r c; P.o_pixel_def m s j r c; Earth.area_def (s.ground : N.ground).frame r;
  if n <= 0 then () else line_eq m s j r col (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (lines_eq @ total) (m : Land_spec.measure) (s : O.o_scene) (j : int) (row : int) (n : int) (col : int) (width : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in let at = N.share m t j in P.o_lines m s j row n col width = Q.over N.times at x row n col width} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in let at = N.share m t j in
  P.o_lines_def m s j row n col width; Q.over_def N.times at x row n col width;
  if n <= 0 then () else begin lines_eq m s j row (n - 1) col width; line_eq m s j (row + (n - 1)) col width end
[@@decreases let n : int = n in if 0 < n then n else 0]
let (total_eq @ total) (m : Land_spec.measure) (s : O.o_scene) (j : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_total m s j = N.total m t x j} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in let at = N.share m t j in
  P.o_total_def m s j; N.total_def m t x j; Q.everywhere_def N.times at x; lines_eq m s j (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000
let (class_eq @ total) (s : O.o_scene) (j : int) (g : int) : {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_class_ s j g = N.class_ t x j g} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_class__def s j g; N.class__def t x j g; total_eq (Land_spec.Class g) s j
let rec (years_eq @ total) (s : O.o_scene) (ys : Crops_spec.good list) (j : int) (m : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_are_years ys s j m = N.are_years ys t x j m} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_are_years_def ys s j m; N.are_years_def ys t x j m;
  match ys with [] -> () | y :: rest ->
    P.o_is_year_def y s j; N.is_year_def y t x j; total_eq Land_spec.Land s j;
    class_eq s j 8; class_eq s j 9; class_eq s j 10; class_eq s j 11; class_eq s j 0; years_eq s rest (j + 1) m
let (kharif_eq @ total) (s : O.o_scene) (j : int) : {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_kharif s j = N.kharif t x j} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_kharif_def s j; N.kharif_def t x j; total_eq Land_spec.Land s j; class_eq s j 8; class_eq s j 10; class_eq s j 11; class_eq s j 0
let rec (kharif_sum_eq @ total) (s : O.o_scene) (n : int) : {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_kharif_sum s n = N.kharif_sum t x n} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_kharif_sum_def s n; N.kharif_sum_def t x n; if n <= 0 then () else begin kharif_sum_eq s (n - 1); kharif_eq s (n - 1) end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (droughts_eq @ total) (s : O.o_scene) (ds : Season_join.drought list) (w : Season_spec.weather) (j : int) (m : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_are_droughts ds w s j m = N.are_droughts ds w t x j m} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_are_droughts_def ds w s j m; N.are_droughts_def ds w t x j m;
  match ds with [] -> () | d :: rest ->
    P.o_is_drought_def d w s j; N.is_drought_def d w t x j; P.o_is_season_def d.season w s j; N.is_season_def d.season w t x j;
    kharif_eq s j; kharif_sum_eq s 8; droughts_eq s rest w (j + 1) m
let (day_eq @ total) (s : O.o_scene) (wet : bool) (rain : int iarray) (d : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_day s wet rain d = N.day t x wet rain d} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in let j = Join_spec.year_of d 0 in let q = Join_spec.season_of d j in
  P.o_day_def s wet rain d; N.day_def t x wet rain d; P.o_day_in_def s wet rain j q d; N.day_in_def t x wet rain j q d; total_eq Land_spec.Land s j;
  total_eq (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) s j
let rec (days_eq @ total) (s : O.o_scene) (q : int iarray) (wet : bool) (rain : int iarray) (a : int) (m : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_holds_days q s wet rain a m = N.holds_days q t x wet rain a m} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_holds_days_def q s wet rain a m; N.holds_days_def q t x wet rain a m;
  if 0 <= a && a < m then begin day_eq s wet rain (a + 5); days_eq s q wet rain (a + 1) m end else ()
[@@decreases let k : int = a in let m : int = m in if 0 <= k && k < m then m - k else 0]
let rec (gaps_eq @ total) (s : O.o_scene) (l : int list) (j : int) (m : int) :
  {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_are_gaps l s j m = N.are_gaps l t x j m} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_are_gaps_def l s j m; N.are_gaps_def l t x j m;
  match l with [] -> () | _ :: rest -> class_eq s j 0; gaps_eq s rest (j + 1) m
let rec (fits_eq @ total) (s : O.o_scene) (m : int) : {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_land_fits s m = N.land_fits t x m} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_land_fits_def s m; N.land_fits_def t x m; if m <= 0 then () else begin total_eq Land_spec.Land s (m - 1); fits_eq s (m - 1) end
[@@decreases let m : int = m in if 0 < m then m else 0]
let (zone_eq @ total) (s : O.o_scene) (j : int) : {u : unit | let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_zone_of s j = N.zone_of t x j} =
  let x = (let g : N.ground = s.ground in Earth.area g.frame) in let t = nw s in P.o_zone_of_def s j; N.zone_of_def t x j; total_eq Land_spec.Land s j; class_eq s j 0

module G = Grounded_spec
(* The whole contract of native/source/grounded. *)
let (right_eq @ total) (i : G.input) (a : G.answer) : {u : unit | P.o_right i a = G.right i a} =
  let b = G.bare i in let s = P.o_scene_of i in let g = G.frame_of i.covers in let x = Earth.area g in let m = N.years_of i.covers in
  let e : N.ground = { frame = g; first = 0; cm2 = G.no_area } in
  P.o_scene_of_def i; G.scene_def i; G.bare_def i; G.with_ground_def i e; scene_eq b; nw_def s; P.o_right_def i a; G.right_def i a;
  match a with
  | Refused f -> ()
  | Figures f -> N.figures_right_def b x f; O.o_extent_right_def b f.extent; N.extent_right_def b f.extent;
    (match f.dry with None -> () | Some d -> P.o_dry_right_def i d; N.dry_right_def b x d; years_eq s d.years 0 m; droughts_eq s d.drought i.climate.weather 0 m);
    (match f.no_dry with None -> () | Some l -> P.o_lacks_dry_def i l; O.o_lacks_dry_def b l; N.lacks_dry_def b x l; (match l with Weather -> () | Zone j -> zone_eq s j));
    let water (w : N.water) (wet : bool) : {u : unit | P.o_water_right i wet w = N.water_right b x wet w} =
      P.o_water_right_def i wet w; N.water_right_def b x wet w; days_eq s w.runoff wet i.climate.rain 0 (14 * Iarray.length i.climate.et); gaps_eq s w.no_data 0 m in
    P.o_water_input_def i f.extent; N.water_input_def b x f.extent; known_lines_eq s f.extent.row f.extent.height f.extent.col f.extent.width; fits_eq s m;
    (match f.on with None -> () | Some w -> water w true); (match f.off with None -> () | Some w -> water w false);
    match f.no_water with None -> () | Some l -> P.o_lacks_water_def i l; O.o_lacks_water_def b l; N.lacks_water_def b x l;
      (match l with No_soil (r, c) | No_slope (r, c) -> code_eq s 0 r c | Land j -> total_eq Land_spec.Land s j | Kinds l -> kinds_eq s m l | _ -> ())
