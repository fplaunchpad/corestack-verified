(* Section 17, entry 306: the answer of surface_spec.ml is right by surface_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Surface_spec
open Plain
open Rows_plain
open Grid_plain
open Surface_plain
open Place_laws
open Rows_laws
open Grid_laws

(* {1 The latest year} *)

let rec (filled_is @ total) (l : word list) (p : t) (n : t) (c : {c : cell list | in_column l p (surface_size l) n c}) : {u : unit | Latest_spec.some_filled (number_at l 5Z) c === some_filled_at l p n && Latest_spec.no_layer c === no_layer_at l p n} =
  in_column_def l p (surface_size l) n c; Latest_spec.some_filled_def (number_at l 5Z) c; some_filled_at_def l p n; Latest_spec.no_layer_def c; no_layer_at_def l p n; has_surface_def l p;
  match c with [] -> () | x :: more -> num_is l p x; filled_is l (p + surface_size l) (n - 1Z) more
type surface_line = { l : word list; c : cell list; w : t; y : t; size : t }
let[@def] is_surface (q : surface_line) : bool @ ghost = ghost_ (
  let l = q.l in stand l 11Z q.c && q.w = number_at l 2Z && q.y = number_at l 3Z && 1Z <= q.y && q.size = 1Z + 6Z * q.y && count q.c = q.size * q.w && 1Z <= number_at l 4Z && number_at l 4Z <= q.w && 0Z <= number_at l 6Z && number_at l 6Z <= 1Z)
let (sizes @ total) (q : {q : surface_line | is_surface q}) : {u : unit | surface_size q.l = 2Z * q.size && q.size <= count q.c && count q.c = q.size + q.size * (q.w - 1Z)} =
  is_surface_def q; surface_size_def q.l; watershed_size_def q.l 1Z 6Z; one_less q.size q.w; not_less q.size (q.w - 1Z)
let (year_column @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y}) (s : {s : t | 1Z <= s && s <= 4Z}) : {u : unit | in_column q.l (surface_at y s) (surface_size q.l) q.w (in_year q.size q.w s y q.c)} =
  is_surface_def q; sizes q; surface_at_def y s; in_year_def q.size q.w s y q.c; pick_stands q.l 11Z (6Z * (y - 1Z) + s) q.size q.w q.c

let[@def transparent] tables_of (q : surface_line) (y : t) : Latest_spec.table list = whole_tables (number_at q.l 4Z) (number_at q.l 5Z) q.size q.w q.y y q.c
let rec (table_is @ total) (q : {q : surface_line | is_surface q}) (j : {j : t | 1Z <= j}) (i : {i : t | 1Z <= i && j + i - 1Z <= q.y}) :
    {u : unit | let x = Latest_spec.table_in (tables_of q j) i in let y = j + i - 1Z in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === no_layer_at q.l (surface_at y 4Z) q.w && is_at q.l (own_surface q.l y) x.Latest_spec.own} =
  is_surface_def q; let l = q.l in whole_tables_def (number_at l 4Z) (number_at l 5Z) q.size q.w q.y j q.c; Latest_spec.table_in_def (tables_of q j) i;
  if i = 1Z then begin let c = in_year q.size q.w 4Z j q.c in year_column q j 4Z; filled_is l (surface_at j 4Z) q.w c; own_surface_def l j; cell_in_column l (surface_at j 4Z) (surface_size l) q.w c (number_at l 4Z) end
  else table_is q (j + 1Z) (i - 1Z)
[@@decreases i]
let (at_year_is @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y}) :
    {u : unit | let x = Latest_spec.at_year (tables_of q 1Z) q.y 1Z y in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === no_layer_at q.l (surface_at y 4Z) q.w && is_at q.l (own_surface q.l y) x.Latest_spec.own} =
  Latest_spec.at_year_def (tables_of q 1Z) q.y 1Z y; table_is q 1Z y
(* The last year is the one found from [y] on, or else the one found in front of [y]. *)
let rec (latest_is @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y + 1Z}) :
    {u : unit | let t_ = tables_of q 1Z in let later = latest_from q.l y in Latest_spec.own_year t_ q.y 1Z q.y = (if later <> 0Z then later else Latest_spec.own_year t_ q.y 1Z (y - 1Z)) && 0Z <= later && later <= q.y} =
  is_surface_def q; let t_ = tables_of q 1Z in latest_from_def q.l y; if q.y < y then () else begin latest_is q (y + 1Z); Latest_spec.own_year_def t_ q.y 1Z y; at_year_is q y end
[@@decreases q.y - y + 1Z]
let rec (never_is @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y + 1Z}) :
    {u : unit | let t_ = tables_of q 1Z in Latest_spec.never_there t_ q.y 1Z q.y === (never_a_layer q.l y && Latest_spec.never_there t_ q.y 1Z (y - 1Z))} =
  is_surface_def q; let t_ = tables_of q 1Z in never_a_layer_def q.l y; if q.y < y then () else begin never_is q (y + 1Z); Latest_spec.never_there_def t_ q.y 1Z y; at_year_is q y end
[@@decreases q.y - y + 1Z]

(* {1 Shares} *)

let (share_put @ total) (l : word list) (r : row) (e : {e : pair list | stands l r 1Z e}) (b : t option list) (items : {i : item list | is_written b i}) : {u : unit | is_written (put (share_of (number_at l 6Z) e) b) (share_item l r :: items)} =
  let gaps = number_at l 6Z in share_of_def gaps e; share_item_def l r; ratio_is l r gaps e; rounded_put 1_000_000Z (ratio_of gaps e) (or_else (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z))) (worths l r 1Z) (weights l r 1Z) b items
let rec (years_put @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y}) : {u : unit | is_written (put_years (number_at q.l 6Z) q.size q.w q.y y q.c) (year_items q.l y)} =
  is_surface_def q; let l = q.l in let gaps = number_at l 6Z in put_years_def gaps q.size q.w q.y y q.c; year_items_def l y; is_written_def [] [];
  if q.y < y then () else begin
    years_put q (y + 1Z); let whole = in_year q.size q.w 4Z y q.c in year_column q y 4Z;
    let part (s : {s : t | 1Z <= s && s <= 3Z}) : {u : unit | stands l (all_in_year l y s) 1Z (beside (in_year q.size q.w s y q.c) whole)} =
      let r = all_in_year l y s in all_in_year_def l y s; surface_at_def y 4Z; x_at_def r 1Z; y_at_def r 1Z; year_column q y s; beside_is l r 1Z (in_year q.size q.w s y q.c) whole in
    let e1 = beside (in_year q.size q.w 1Z y q.c) whole in let e2 = beside (in_year q.size q.w 2Z y q.c) whole in let e3 = beside (in_year q.size q.w 3Z y q.c) whole in part 1Z; part 2Z; part 3Z;
    let b3 = put_years gaps q.size q.w q.y (y + 1Z) q.c in let i3 = year_items l (y + 1Z) in share_put l (all_in_year l y 3Z) e3 b3 i3; let b2 = put (share_of gaps e3) b3 in let i2 = share_item l (all_in_year l y 3Z) :: i3 in
    share_put l (all_in_year l y 2Z) e2 b2 i2; share_put l (all_in_year l y 1Z) e1 (put (share_of gaps e2) b2) (share_item l (all_in_year l y 2Z) :: i2) end
[@@decreases if q.y < y then 0Z else q.y - y + 1Z]

(* {1 The fall from kharif to rabi} *)

let (six @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) :
    {u : unit | match c with
      | a :: b :: _ :: _ :: m :: s :: rest -> is_at l p a && is_at l (p + 2Z) b && is_at l (p + 8Z) m && is_at l (p + 10Z) s && stand l (p + 12Z) rest && count c = 6Z + count rest && 0Z <= count rest
      | _ -> 0Z <= count c && count c < 6Z} =
  stand_def l p c; count_def c;
  match c with [] -> () | _ :: c -> stand_def l (p + 2Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 4Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 6Z) c; count_def c;
    (match c with [] -> () | _ :: c -> stand_def l (p + 8Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 10Z) c; count_def c; (match c with [] -> () | _ :: c -> count_up c)))))
let[@def transparent] of_years (l : word list) (g : t) (c : cell list) : Drought_spec.year list = Drought_spec.group (number_at l 7Z) (number_at l 8Z) g (as_years c)
let (group_is @ total) (l : word list) (p : t) (m : {m : cell | is_at l (p + 8Z) m}) (s : {s : cell | is_at l (p + 10Z) s}) : {u : unit | Drought_spec.group_of (number_at l 7Z) (number_at l 8Z) m s = (water_year l p).Seasons_plain.group} =
  let both = number_at l (p + 8Z) + number_at l (p + 10Z) in num_is l (p + 8Z) m; num_is l (p + 10Z) s; Drought_spec.group_of_def (number_at l 7Z) (number_at l 8Z) m s; water_year_def l p; is_drought_year_def l p; or_else_def (why l (p + 8Z)) (why l (p + 10Z));
  satisfies_def 5Z both (number_at l 7Z); satisfies_def 3Z both (number_at l 7Z)
let rec (falls_of_group @ total) (l : word list) (g : t) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 6Z * n}) :
    {u : unit | let q = of_years l g c in let y = water_years l p n in let k = Seasons_plain.in_group g y in let used = Seasons_plain.counting 3Z g y in
      Drought_spec.years q = k && 0Z <= k && (k = 0Z) === (q === []) && Drought_spec.missing_weeks (as_years c) = Seasons_plain.first_no_weeks y && Drought_spec.used 3Z q = used && 0Z <= used
      && Drought_spec.first_gap 3Z q = Seasons_plain.first_lacking 3Z g y && Drought_spec.sum_a 3Z q = Seasons_plain.rain_total 3Z g y && Drought_spec.sum_b 3Z q = Seasons_plain.runoff_total g y
      && (Seasons_plain.first_lacking 3Z g y <> 0Z || used = k)} =
  six l p c; let weeks = number_at l 7Z in let edge = number_at l 8Z in let a = as_years c in as_years_def c; Drought_spec.group_def weeks edge g a; Drought_spec.missing_weeks_def a; let q = of_years l g c in let y = water_years l p n in water_years_def l p n;
  Seasons_plain.in_group_def g y; Seasons_plain.first_no_weeks_def y; Seasons_plain.counting_def 3Z g y; Seasons_plain.first_lacking_def 3Z g y; Seasons_plain.rain_total_def 3Z g y; Seasons_plain.runoff_total_def g y; flag_def true; flag_def false; one_if_def true; one_if_def false;
  Drought_spec.years_def q; Drought_spec.used_def 3Z q; Drought_spec.first_gap_def 3Z q; Drought_spec.sum_a_def 3Z q; Drought_spec.sum_b_def 3Z q;
  match c with
  | a :: b :: _ :: _ :: m :: s :: rest ->
    let h = water_year l p in let more = water_years l (p + 12Z) (n - 1Z) in group_is l p m s; num_is l p a; num_is l (p + 2Z) b; num_is l (p + 8Z) m; num_is l (p + 10Z) s; water_year_def l p; let u = { Drought_spec.a = a; b } in Drought_spec.gap_in_def 3Z u;
    Seasons_plain.lacking_def 3Z h; Seasons_plain.counts_for_def 3Z g h; or_else_def h.Seasons_plain.no_rain h.Seasons_plain.no_runoff; or_else_def (why l (p + 8Z)) (why l (p + 10Z)); or_else_def h.Seasons_plain.no_weeks (Seasons_plain.first_no_weeks more);
    or_else_def (if h.Seasons_plain.group = g then Seasons_plain.lacking 3Z h else 0Z) (Seasons_plain.first_lacking 3Z g more); falls_of_group l g (p + 12Z) (n - 1Z) rest
  | _ -> ()
[@@decreases n]

(* A group of years, [q], and what the second statement says of it, [x]. *)
let[@def] is_loss (q : Drought_spec.year list) (f : Drought_spec.figures) (x : loss) : bool @ ghost = ghost_ (
  lost q = x.gone && Drought_spec.sum_a 3Z q = x.before && Drought_spec.used 3Z q = x.years && f.Drought_spec.pairs = x.reason && (x.reason <> 0Z || 1Z <= x.years) && f.Drought_spec.drop.why = share_reason x
  && f.Drought_spec.drop === over (share_reason x) (nearest (1_000_000Z * x.gone) x.before))
let (loss_is @ total) (l : word list) (g : t) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 6Z * n}) (gaps : {g : t | 0Z <= g && g <= 1Z}) :
    {u : unit | let q = of_years l g c in is_loss q (Drought_spec.figures_of gaps (Drought_spec.missing_weeks (as_years c)) 0Z q) (loss_of gaps g (water_years l p n))} =
  falls_of_group l g p n c; let q = of_years l g c in let y = water_years l p n in let first = Seasons_plain.first_no_weeks y in Seasons_laws.reason_is gaps 3Z g 3Z y q; Seasons_plain.reason_for_def gaps 3Z g y; let f = Drought_spec.figures_of gaps first 0Z q in
  Drought_spec.figures_of_def gaps first 0Z q; let x = loss_of gaps g y in loss_of_def gaps g y; lost_def q; is_loss_def q f x; share_reason_def x; no_answer_if_def (x.before <= 0Z); or_else_def x.reason (no_answer_if (x.before <= 0Z));
  let v = nearest (1_000_000Z * x.gone) x.before in Drought_spec.with_answer_def x.reason (0Z < x.before) v; over_def (share_reason x) v; missing_def (share_reason x); known_def v
let (loss_put @ total) (q : Drought_spec.year list) (f : Drought_spec.figures) (x : {x : loss | is_loss q f x}) (r : t option list) (items : {i : item list | is_written r i}) : {u : unit | is_written (put_fall q f r) (loss_items x items)} =
  is_loss_def q f x; put_fall_def q f r; loss_items_def x items; share_reason_def x; no_answer_if_def (x.before <= 0Z); or_else_def x.reason (no_answer_if (x.before <= 0Z)); let e = over x.reason (nearest x.gone x.years) in
  cell_put x.reason x.gone x.years e r items; let r1 = put e r in let i1 = Figure (x.reason, x.gone, x.years) :: items in number_put x.years r1 i1; cell_put (share_reason x) (1_000_000Z * x.gone) x.before f.Drought_spec.drop (Some x.years :: r1) (Number x.years :: i1)
let (order_is @ total) (r : t) (s : t) (u : t) (v : t) : {w : unit | over (Drought_spec.first_of r s) (Drought_spec.order u v) === over (or_else r s) (Seasons_plain.direction (u - v))} =
  Drought_spec.first_of_def r s; or_else_def r s; Drought_spec.order_def u v; Seasons_plain.direction_def (u - v)
let (harder_put @ total) (l : {l : word list | 0Z <= number_at l 9Z && number_at l 9Z <= 2Z}) (trend : {e : exact | e.lack = kharif_reason l && (e.lack <> 0Z || e.top = kharif_trend l)})
    (d : Drought_spec.year list) (o : Drought_spec.year list) (f : Drought_spec.figures) (g : Drought_spec.figures) (x : {x : loss | is_loss d f x}) (y : {y : loss | is_loss o g y}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (harder (number_at l 9Z) trend d o f g) r) (harder_item l x y :: items)} =
  let on = number_at l 9Z in is_loss_def d f x; is_loss_def o g y; harder_def on trend d o f g; harder_item_def l x y; is_by_area_def l; by_share_def d o f g; by_area_def d o f g; let sx = share_reason x in let sy = share_reason y in
  order_is sx sy (x.gone * y.before) (y.gone * x.before); order_is x.reason y.reason (x.gone * y.years) (y.gone * x.years); let k = if on = 2Z then kharif_reason l else 0Z in
  let area = is_by_area l in let s = if area then or_else x.reason y.reason else or_else sx sy in let v = Seasons_plain.direction (if area then x.gone * y.years - y.gone * x.years else x.gone * y.before - y.gone * x.before) in
  or_else_def k s; over_def (or_else k s) v; over_def s v; missing_def k; let h = harder on trend d o f g in whole_put (or_else k s) v h r items

let (falls_put @ total) (q : {q : surface_line | is_surface q && 0Z <= number_at q.l 9Z && number_at q.l 9Z <= 2Z}) (mine : {c : cell list | stand q.l (own_area q.l) c && q.size <= count c}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | let l = q.l in let gaps = number_at l 6Z in let k = { weeks = number_at l 7Z; edge = number_at l 8Z; on = number_at l 9Z; crit = number_at l 10Z } in
      is_written (put_falls k gaps (trend_of 1Z gaps k.crit (single (pick 1Z 6Z q.y mine))) (first_cells (6Z * q.y) (cells_behind 1Z mine)) r) (fall_items l items)} =
  is_surface_def q; let l = q.l in let gaps = number_at l 6Z in let crit = number_at l 10Z in let k = { weeks = number_at l 7Z; edge = number_at l 8Z; on = number_at l 9Z; crit } in let a = own_area l in
  let row = kharif_row l in kharif_row_def l; x_at_def row 1Z; let column = pick 1Z 6Z q.y mine in pick_stands l a 1Z 6Z q.y mine; single_is l row 1Z column; let e = single column in turns_is l row 1Z gaps crit e; kharif_trend_def l; kharif_reason_def l;
  let trend = trend_of 1Z gaps crit e in parted l a mine 1Z; let later = cells_behind 1Z mine in let n = 6Z * q.y in parted l (a + 2Z) later n; let c = first_cells n later in put_falls_def k gaps trend c r; fall_items_def l items; own_years_def l;
  let p = a + 2Z in let y = own_years l in let first = Drought_spec.missing_weeks (as_years c) in let d = of_years l 0Z c in let o = of_years l 1Z c in let none = of_years l 2Z c in
  falls_of_group l 0Z p q.y c; falls_of_group l 1Z p q.y c; falls_of_group l 2Z p q.y c; loss_is l 0Z p q.y c gaps; loss_is l 1Z p q.y c gaps; let f = Drought_spec.figures_of gaps first 0Z d in let g = Drought_spec.figures_of gaps first 0Z o in
  let r3 = Some (Drought_spec.years none) :: r in let i3 = Number (Seasons_plain.in_group 2Z y) :: items in number_put (Drought_spec.years none) r items; let r2 = Some (Drought_spec.years o) :: r3 in let i2 = Number (Seasons_plain.in_group 1Z y) :: i3 in number_put (Drought_spec.years o) r3 i3;
  let r1 = Some (Drought_spec.years d) :: r2 in let i1 = Number (Seasons_plain.in_group 0Z y) :: i2 in number_put (Drought_spec.years d) r2 i2; let r0 = put (rounded 1Z trend) r1 in let i0 = Figure (kharif_reason l, kharif_trend l, 1Z) :: i1 in
  rounded_put 1Z trend (kharif_reason l) (kharif_trend l) 1Z r1 i1; let x = loss_of gaps 0Z y in let z = loss_of gaps 1Z y in let h = harder k.on trend d o f g in harder_put l trend d o f g x z r0 i0; let rh = put h r0 in let ih = harder_item l x z :: i0 in
  loss_put o g z rh ih; loss_put d f x (put_fall o g rh) (loss_items z ih)

let (surface_put @ total) (q : {q : surface_line | is_surface q && 0Z <= number_at q.l 9Z && number_at q.l 9Z <= 2Z}) :
    {u : unit | let k = { weeks = number_at q.l 7Z; edge = number_at q.l 8Z; on = number_at q.l 9Z; crit = number_at q.l 10Z } in is_written (put_surface (number_at q.l 4Z) (number_at q.l 5Z) (number_at q.l 6Z) k q.size q.w q.y q.c) (surface_items q.l)} =
  is_surface_def q; sizes q; let l = q.l in let own = number_at l 4Z in let filled = number_at l 5Z in let gaps = number_at l 6Z in let k = { weeks = number_at l 7Z; edge = number_at l 8Z; on = number_at l 9Z; crit = number_at l 10Z } in put_surface_def own filled gaps k q.size q.w q.y q.c; surface_items_def l;
  let t_ = tables_of q 1Z in latest_is q 1Z; never_is q 1Z; Latest_spec.own_year_def t_ q.y 1Z 0Z; Latest_spec.never_there_def t_ q.y 1Z 0Z; let year = latest_from l 1Z in let surface = Latest_spec.column_figure t_ q.y 1Z year in
  Latest_spec.column_figure_def t_ q.y 1Z year; surface_reason_def l year; surface_value_def l year; missing_def 1Z; missing_def 5Z; let r = surface_reason l year in let v = surface_value l year in
  (if year = 0Z then () else begin at_year_is q year; is_at_def l (own_surface l year) surface end);
  over_def r v; missing_def r; known_def v; num_def surface;
  let before = q.size * (own - 1Z) in not_less q.size (own - 1Z); let _ : {u : unit | q.size * (q.w - 1Z) = before + q.size * (q.w - own) && 0Z <= q.size * (q.w - own)} = () in
  parted l 11Z q.c before; let mine = cells_behind before q.c in let a = own_area l in own_area_def l; let area = Latest_spec.cell_in mine 1Z in Latest_spec.cell_in_def mine 1Z; stand_def l a mine; count_def mine; num_is l a area; num_def area; is_at_def l a area;
  let mean (s : {s : t | 1Z <= s && s <= 3Z}) : {u : unit | stands l (own_season l s) 1Z (all_with (pick s 6Z q.y mine) area)} =
    let r = own_season l s in own_season_def l s; x_at_def r 1Z; pick_stands l a s 6Z q.y mine; all_with_is l r 1Z (pick s 6Z q.y mine) area in mean 2Z; mean 3Z;
  years_put q 1Z; let b5 = put_years gaps q.size q.w q.y 1Z q.c in let i5 = year_items l 1Z in falls_put q mine b5 i5;
  let b4 = put_falls k gaps (trend_of 1Z gaps k.crit (single (pick 1Z 6Z q.y mine))) (first_cells (6Z * q.y) (cells_behind 1Z mine)) b5 in let i4 = fall_items l i5 in let zaid = all_with (pick 3Z 6Z q.y mine) area in share_put l (own_season l 3Z) zaid b4 i4;
  let b3 = put (share_of gaps zaid) b4 in let i3 = share_item l (own_season l 3Z) :: i4 in let rabi = all_with (pick 2Z 6Z q.y mine) area in share_put l (own_season l 2Z) rabi b3 i3;
  let b2 = put (share_of gaps rabi) b3 in let i2 = share_item l (own_season l 2Z) :: i3 in
  let e = { x = surface; y = area } in let one = [ e ] in share_of_def gaps one; ratio_of_def gaps one; why_pairs_def gaps one; first_gap_of_def one; first_gap_of_def []; used_pairs_def one; used_pairs_def []; gap_of_def e; x_sum_def one; x_sum_def []; y_sum_def one; y_sum_def [];
  one_if_def true; one_if_def false; let why_ = or_else r (why l a) in or_else_def r (why l a); let d = number_at l a in answered_is (why_pairs gaps one) (0Z < y_sum one) (x_sum one) (y_sum one); let s = or_else why_ (no_answer_if (d <= 0Z)) in no_answer_if_def (d <= 0Z); or_else_def why_ (no_answer_if (d <= 0Z));
  or_else_def (why_pairs gaps one) (no_answer_if (not (0Z < y_sum one))); no_answer_if_def (not (0Z < y_sum one));
  rounded_put 1_000_000Z (ratio_of gaps one) s v d b2 i2; let b1 = put (share_of gaps one) b2 in let i1 = Figure (s, 1_000_000Z * v, d) :: i2 in whole_put r v surface b1 i1; number_put year (put surface b1) (Figure (r, v, 1Z) :: i1)

let (surface_told @ total) (l : word list) : {u : unit | let a = surface_reply l in settled (grid_question l 11Z 1Z 6Z) (surface_argument l) (yearly_size l) (surface_range l) (surface_says l a) a} =
  let a = surface_reply l in settled_def (grid_question l 11Z 1Z 6Z) (surface_argument l) (yearly_size l) (surface_range l) (surface_says l a) a;
  surface_reply_def l; grid_question_def l 11Z 1Z 6Z; surface_argument_def l; yearly_size_def l; surface_range_def l; surface_says_def l a; answer_is a; watershed_size_def l 1Z 6Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z; step l 9Z; step l 10Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 11Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 1Z 6Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 1Z w; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1Z; argument_is l 7Z 0Z 100Z; argument_is l 8Z 0Z 1Z; argument_is l 9Z 0Z 2Z; argument_is l 10Z 0Z 1_000_000_000Z;
    if grid_question l 11Z 1Z 6Z && not (surface_argument l) && not (yearly_size l) then begin
      let size = 1Z + 6Z * y in not_less size w; let cells = cells_of rest in cells_are l 11Z (size * w) 0Z 100_000_000_000_000Z; reads_all l 11Z (size * w); surface_size_def l;
      column_is l 11Z 5Z 6Z y size w cells 0Z 100Z; column_is l 11Z 6Z 6Z y size w cells 0Z 100Z;
      if surface_range l then () else begin
        let q = { l; c = cells; w; y; size } in is_surface_def q; surface_put q; size_def a; size_up (tail a 1Z); written_shows a 1Z (surface_items l) end end
    else ()
  | _ -> ()
let (surface_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && surface_says l a}) (b : {b : t option list | gives b 0Z 0Z && surface_says l b}) : {u : unit | a === b} =
  surface_says_def l a; surface_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (surface_items l)
