(* The mean on a grid (section 11) and the intensity (12), said on the values as one row after the other. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order
open Weigh

(* {1 The value of a pixel} *)

let[@def] rec row_then (row : t list) (rest : t list) : t list = match row with [] -> rest | v :: later -> v :: row_then later rest
let[@def] rec flat (rows : t list list) : t list = match rows with [] -> [] | r :: later -> row_then r (flat later)
let[@def] rec at (i : t) (l : t list) : t = match l with [] -> -1Z | v :: later -> if i = 0Z then v else at (i - 1Z) later
(* The value at place r * columns + c of all values. *)
let[@def] value_of (m : raster) (p : pixel) : t = at (p.row * m.of_grid.columns + p.column) (flat m.values)

let rec (at_row @ total) (columns : t) (row : {r : t list | width_is columns r}) (rest : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | 0Z <= columns && at i (row_then row rest) = (if i < columns then item_at i row else at (i - columns) rest)} =
  width_is_def columns row; row_then_def row rest; at_def i (row_then row rest); item_at_def i row;
  match row with [] -> () | _ :: later -> if i = 0Z then at_row (columns - 1Z) later rest 0Z else at_row (columns - 1Z) later rest (i - 1Z)

let rec (at_rows @ total) (rows : t) (columns : t) (l : {l : t list list | size_is rows columns l}) (r : {r : t | 0Z <= r && r < rows}) (c : {c : t | 0Z <= c && c < columns}) :
    {u : unit | at (r * columns + c) (flat l) = item_at c (row_at r l)} =
  size_is_def rows columns l; flat_def l; row_at_def r l; sign r columns;
  match l with
  | [] -> ()
  | row :: later ->
    at_row columns row (flat later) (r * columns + c);
    if r = 0Z then () else begin
      sign (r - 1Z) columns; let _ : {u : unit | r * columns + c - columns = (r - 1Z) * columns + c} = () in at_rows (rows - 1Z) columns later (r - 1Z) c
    end

let[@def] rec on_grid (g : grid) (l : pixel list) : bool =
  match l with [] -> true | p :: later -> 0Z <= p.row && p.row < g.rows && 0Z <= p.column && p.column < g.columns && on_grid g later

let (value_right @ total) (m : {m : raster | has_pixels m}) (p : {p : pixel | 0Z <= p.row && p.row < m.of_grid.rows && 0Z <= p.column && p.column < m.of_grid.columns}) :
    {u : unit | value_at m p = value_of m p} =
  has_pixels_def m; value_at_def m p; value_of_def m p; at_rows m.of_grid.rows m.of_grid.columns m.values p.row p.column

(* {1 Mean} *)

let[@def] rec with_value (m : raster) (l : pixel list) : fraction =
  match l with [] -> { n = 0Z; d = 1Z } | p :: later -> if value_of m p < 0Z then with_value m later else plus p.inside_it (with_value m later)
let[@def] rec value_sum (m : raster) (l : pixel list) : fraction =
  match l with
  | [] -> { n = 0Z; d = 1Z }
  | p :: later -> if value_of m p < 0Z then value_sum m later else plus (times_of (value_of m p) p.inside_it) (value_sum m later)

(* The least and the greatest value that is not missing; without any, [none] and 0. *)
let[@def] rec least_value (none : t) (l : t list) : t = match l with [] -> none | v :: later -> let r = least_value none later in if 0Z <= v && v < r then v else r
let[@def] rec most_value (l : t list) : t = match l with [] -> 0Z | v :: later -> let r = most_value later in if r < v then v else r

let rec (at_between @ total) (none : t) (l : t list) (i : {i : t | 0Z <= at i l}) : {u : unit | least_value none l <= at i l && at i l <= most_value l} =
  at_def i l; least_value_def none l; most_value_def l; match l with [] -> () | _ :: later -> if i = 0Z then () else at_between none later (i - 1Z)
let rec (values_sign @ total) (none : {n : t | 0Z <= n}) (l : t list) : {u : unit | 0Z <= least_value none l && 0Z <= most_value l} =
  least_value_def none l; most_value_def l; match l with [] -> () | _ :: later -> values_sign none later

let (nothing @ total) (v : t) : {u : unit | let z = { n = 0Z; d = 1Z } in below (times_of v z) z && below z (times_of v z)} =
  let z = { n = 0Z; d = 1Z } in times_of_def v z; below_def (times_of v z) z; below_def z (times_of v z)

let rec (mean_sums @ total) (m : {m : raster | has_pixels m}) (none : {n : t | 0Z <= n}) (l : {l : pixel list | on_grid m.of_grid l && each_pixel l}) :
    {u : unit | let k = with_value m l in let s = value_sum m l in let a = counted m l in let b = summed m l in
      a.n = k.n && a.d = k.d && b.n = s.n && b.d = s.d && 0Z <= k.n && 0Z < k.d && 0Z <= s.n && 0Z < s.d
      && below (times_of (least_value none (flat m.values)) k) s && below s (times_of (most_value (flat m.values)) k)
      && 0Z <= (total_pixels l).n && 0Z < (total_pixels l).d && below k (total_pixels l)} =
  on_grid_def m.of_grid l; each_pixel_def l; with_value_def m l; value_sum_def m l; counted_def m l; summed_def m l; total_pixels_def l; zero_def ();
  let low = least_value none (flat m.values) in let high = most_value (flat m.values) in
  match l with
  | [] -> nothing low; nothing high; let z = zero () in below_def z z
  | p :: later ->
    mean_sums m none later; value_right m p; values_sign none (flat m.values);
    let k = with_value m later in let s = value_sum m later in let t = total_pixels later in let v = value_of m p in
    plus_area p.inside_it t;
    if v < 0Z then skip_below p.inside_it k t
    else begin
      times_of_def v p.inside_it; times_area v p.inside_it; plus_area p.inside_it k; plus_area (times_of v p.inside_it) s;
      plus_def p.inside_it k; plus_def p.inside_it (counted m later); plus_def (times_of v p.inside_it) s; plus_def (times_of v p.inside_it) (summed m later);
      below_def p.inside_it p.inside_it; add_below p.inside_it p.inside_it k t;
      value_of_def m p; at_between none (flat m.values) (p.row * m.of_grid.columns + p.column);
      times_between low v high p.inside_it s k
    end

(* [q] ten-thousandths is [sum] / [per] over [of_area]. *)
let[@def] mean_says (enough : fraction) (m : raster) (whole : fraction) (l : pixel list) (f : figures) : bool =
  match f with
  | Mean_is r ->
    let known = with_value m l in
    is_share r.known_part known whole && 0Z <= r.known_part && r.known_part <= 1_000_000Z
    && (match r.mean with
        | None -> known.n = 0Z || not (at_least enough known whole)
        | Some q ->
          0Z < known.n && at_least enough known whole && is_mean q 10_000Z (value_sum m l) { n = known.n * m.per; d = known.d }
          && 0Z <= q && 20_000Z * least_value (most_value (flat m.values)) (flat m.values) <= (2Z * q + 1Z) * m.per && (2Z * q - 1Z) * m.per <= 20_000Z * most_value (flat m.values))
  | _ -> false

(* A number that is rounded lies within a half of what it is made of. *)
let (near_ends @ total) (q : t) (per : {p : t | 0Z < p}) (s : area) (k : {k : whole | is_mean q 10_000Z s { n = k.n * per; d = k.d }}) (low : t) (high : {h : t | below (times_of low k) s && below s (times_of h k)}) :
    {u : unit | 20_000Z * low <= (2Z * q + 1Z) * per && (2Z * q - 1Z) * per <= 20_000Z * high} =
  let a = 10_000Z * (s.n * k.d) in let b = s.d * (k.n * per) in
  is_mean_def q 10_000Z s { n = k.n * per; d = k.d }; rounds_to_def q a b; times_of_def low k; times_of_def high k; below_def (times_of low k) s; below_def s (times_of high k);
  above_0 s.d k.n;
  let _ : {u : unit | b = per * (s.d * k.n)} = () in
  let _ : {u : unit | 20_000Z * low * (s.d * k.n) <= (2Z * q + 1Z) * per * (s.d * k.n)} = () in
  let _ : {u : unit | (2Z * q - 1Z) * per * (s.d * k.n) <= 20_000Z * high * (s.d * k.n)} = () in
  cut (20_000Z * low) ((2Z * q + 1Z) * per) (s.d * k.n); cut ((2Z * q - 1Z) * per) (20_000Z * high) (s.d * k.n)

let (not_negative @ total) (q : t) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z < b && rounds_to q a b}) : {u : unit | 0Z <= q} =
  rounds_to_def q a b; if q < 0Z then grow (2Z * q + 1Z) (-1Z) b else ()

let (sound_below @ total) (whole : fraction) (l : {l : pixel list | sound_pixels whole l}) : {u : unit | 0Z <= whole.n && 0Z < whole.d && each_pixel l && below (total_pixels l) whole} =
  sound_pixels_def whole l; fine_def whole; at_most_def (total_pixels l) whole; below_def (total_pixels l) whole

let (mean_right @ total) (enough : fraction) (m : {m : raster | has_pixels m}) (whole : whole) (l : {l : pixel list | on_grid m.of_grid l && sound_pixels whole l}) :
    {u : unit | mean_says enough m whole l (mean_of enough m whole l)} =
  sound_below whole l; values_sign 0Z (flat m.values); mean_sums m (most_value (flat m.values)) l; has_pixels_def m; let k = with_value m l in let s = value_sum m l in let a = counted m l in let b = summed m l in
  below_through k (total_pixels l) whole; below_def k whole;
  mean_of_def enough m whole l; mean_says_def enough m whole l (mean_of enough m whole l);
  share_says a whole; is_share_def (share a whole) a whole; is_share_def (share a whole) k whole; share_range (share a whole) k whole;
  reach_is enough a whole; at_least_def enough a whole; at_least_def enough k whole;
  if 0Z < a.n && reaches enough a whole then begin
    above_0 a.n m.per; let over = { n = a.n * m.per; d = a.d } in let q = nearest (ratio 10_000Z b over) in
    Weigh.mean_says 10_000Z b over; mean_same q 10_000Z b s over;
    near_ends q m.per s k (least_value (most_value (flat m.values)) (flat m.values)) (most_value (flat m.values));
    is_mean_def q 10_000Z s over; above_0 s.d over.n; sign s.n over.d; not_negative q (10_000Z * (s.n * over.d)) (s.d * over.n)
  end else ()
