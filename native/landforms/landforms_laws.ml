(* What follows from the definition, and what an answer says at every place. *)
open Landforms_spec
open Ring
open Measure
open Landforms

(* {1 The classes} *)

let[@def] rank (p : place) = match p with Low -> 0 | Middle -> 1 | High -> 2

(* The twelve rules one after the other, each over the ones before it, in the order of CoRE Stack.
   [s] and [l] are ranks, and [slope] is a level from 0 to 3. *)
let[@def] by_rules (s : int) (l : int) (slope : int) =
  let c : int = 0 in
  let c : int = if s = 1 && l = 1 && slope < 1 then 5 else c in
  let c : int = if s = 1 && l = 1 && 1 <= slope && slope < 3 then 6 else c in
  let c : int = if s = 1 && l = 2 && slope < 2 then 7 else c in
  let c : int = if s = 1 && l = 1 && 3 <= slope then 8 else c in
  let c : int = if s = 1 && l = 2 && 2 <= slope then 8 else c in
  let c : int = if s = 1 && l = 0 then 4 else c in
  let c : int = if s = 0 && l = 1 then 2 else c in
  let c : int = if s = 2 && l = 1 then 10 else c in
  let c : int = if s = 0 && l = 2 then 3 else c in
  let c : int = if s = 0 && l = 0 then 1 else c in
  let c : int = if s = 2 && l = 2 then 11 else c in
  if s = 2 && l = 0 then 9 else c

(* How many of the twelve rules hold. *)
let[@def] one (b : bool) = if b then 1 else 0
let[@def] rules_that_hold (s : int) (l : int) (slope : int) =
  one (s = 1 && l = 1 && slope < 1) + one (s = 1 && l = 1 && 1 <= slope && slope < 3) + one (s = 1 && l = 2 && slope < 2)
  + one (s = 1 && l = 1 && 3 <= slope) + one (s = 1 && l = 2 && 2 <= slope) + one (s = 1 && l = 0)
  + one (s = 0 && l = 1) + one (s = 2 && l = 1) + one (s = 0 && l = 2) + one (s = 0 && l = 0)
  + one (s = 2 && l = 2) + one (s = 2 && l = 0)

(* Exactly one rule holds for each pixel, so the order of the rules does not matter. *)
let (rules_agree @ total) (s : place) (l : place) (slope : {v : int | 0 <= v && v <= 3}) :
    {u : unit | landform s l slope = by_rules (rank s) (rank l) slope && rules_that_hold (rank s) (rank l) slope = 1
      && 1 <= landform s l slope && landform s l slope <= 11} =
  rank_def s; rank_def l; landform_def s l slope; by_rules_def (rank s) (rank l) slope;
  rules_that_hold_def (rank s) (rank l) slope; one_def true; one_def false;
  by_slope_def slope 5 6 8 1 3; by_slope_def slope 7 8 8 2 3

(* Without a slope there is a landform wherever the slope decides nothing. *)
let (without_slope @ total) (s : place) (l : place) (slope : {v : int | v < 0 || v = 4}) :
    {u : unit | landform s l slope
      = (if rank s = 1 && 1 <= rank l then (if slope < 0 then 14 else 13) else by_rules (rank s) (rank l) 0)} =
  rank_def s; rank_def l; landform_def s l slope; by_rules_def (rank s) (rank l) 0;
  by_slope_def slope 5 6 8 1 3; by_slope_def slope 7 8 8 2 3

(* The class in numbers. The place on the small ring has 0, 1 or 2 for [s], that on the large one for [l]. Off the middle
   of the small ring the classes count up from 1 and from 9. In the middle, 4 is low land, and the slope adds. *)
let (numbered @ total) (small : place) (large : place) (slope : {v : int | 0 <= v && v <= 3}) :
    {u : unit | let s = rank small in let l = rank large in
      landform small large slope
      = (if s <> 1 then 4 * s + l + 1 else if l = 0 then 4 else if slope = 3 then 8
         else if slope = 0 then 2 * l + 3 else if slope = 1 then l + 5 else 2 * l + 4)} =
  rank_def small; rank_def large; landform_def small large slope;
  by_slope_def slope 5 6 8 1 3; by_slope_def slope 7 8 8 2 3

(* {1 Rings} *)

(* A place at the outer radius is on the ring, and one at the inner radius is not. *)
let (radii @ total) (k : annulus) : {u : unit | on_ring k 0 k.outer && not (on_ring k 0 k.inner)} =
  on_ring_def k 0 k.outer; on_ring_def k 0 k.inner;
  Exact.within_def k.outer 0 k.outer; Exact.within_def k.inner 0 k.outer; Exact.within_def k.outer 0 k.inner; Exact.within_def k.inner 0 k.inner;
  let _ : {u : unit | Exact.within k.inner 0 k.inner} = () in
  Outside.farther (Bigint.of_int k.inner) (Bigint.of_int k.outer) 0Z

(* {1 Positions} *)

module Raise = struct
  open Bigint
  (* A datum moves all heights by the same amount [c], and no position changes. *)
  let (datum @ total) (h : int) (cells : int) (sum : int) (t : int) (c : int) (h' : {x : int | of_int x = of_int h + of_int c})
      (sum' : {x : int | of_int x = of_int sum + of_int cells * of_int c}) :
      {u : unit | (not (Exact.is_above_mean h' cells sum' t) || Exact.is_above_mean h cells sum t)
        && (not (Exact.is_above_mean h cells sum t) || Exact.is_above_mean h' cells sum' t)} =
    Exact.is_above_mean_def h cells sum t; Exact.is_above_mean_def h' cells sum' t

  (* On level ground every position is 0. *)
  let (level_ground @ total) (h : int) (cells : {c : int | of_int c > 0Z}) (sum : {x : int | of_int x = of_int cells * of_int h})
      (t : {t : int | Exact.is_above_mean h cells sum t}) : {u : unit | of_int t = 0Z} =
    Exact.is_above_mean_def h cells sum t

  (* A height that is half a micrometre below [t] is rounded to [t]. *)
  let (half_goes_up @ total) (h : int) (cells : {c : int | of_int c > 0Z}) (sum : int)
      (t : {t : int | 20_000Z * (of_int cells * of_int h - of_int sum) = (2Z * of_int t - 1Z) * of_int cells}) :
      {u : unit | Exact.is_above_mean h cells sum t} =
    Exact.is_above_mean_def h cells sum t

  (* A position in the middle of all is not below, nor above, the limit. *)
  let (middle @ total) (c : {c : Bigint.t | c > 0Z}) (v : {v : Bigint.t | v > 0Z}) :
      {u : unit | Exact.below_root 0Z c v} =
    Exact.below_root_def 0Z c v; Spread.square_from_0 c;
    let _ : {u : unit | c * c > 0Z} = () in
    ()
end

(* The pixel with the mean position is in the middle. *)
let (mean_is_middle @ total) (s : sums) (k : {k : int | 300 <= k && k <= 3000})
    (t : {t : int | Bigint.equal (Bigint.mul s.n (Bigint.of_int t)) s.sum}) : {u : unit | place_of s k t === Middle} =
  place_of_def s k t; Exact.distance_def s.n s.sum t; Exact.minus_def (Exact.distance s.n s.sum t);
  Exact.shifted_def k 5; Exact.shifted_def k (-5);
  if Bigint.compare (spread s) 0Z > 0 then begin
    Raise.middle (Exact.shifted k 5) (spread s); Raise.middle (Exact.shifted k (-5)) (spread s)
  end else ()

(* {1 At a limit} *)

module Root = struct
  open Bigint
  let (smaller @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | a + 1Z <= b}) : {u : unit | a * a < b * b} =
    let _ : {u : unit | a * a <= a * b} = () in
    let _ : {u : unit | a * b + b <= b * b} = () in
    ()
  let (product @ total) (c : Bigint.t) (w : Bigint.t) : {u : unit | c * c * (w * w) = (c * w) * (c * w)} = ()
  let (from_0 @ total) (c : {c : Bigint.t | 0Z <= c}) (w : {w : Bigint.t | 0Z <= w}) : {u : unit | 0Z <= c * w} = ()

  (* With the whole root [w] of [v], [below_root] is an order of numbers. *)
  let (whole @ total) (a : Bigint.t) (c : {c : Bigint.t | 0Z <= c}) (w : {w : Bigint.t | 0Z <= w}) :
      {u : unit | Exact.below_root a c (w * w) === (a < c * w)} =
    Exact.below_root_def a c (w * w); product c w; from_0 c w;
    if a < 0Z then () else if a < c * w then smaller a (c * w) else Squares.grow (c * w) a

  let[@def] far (n : Bigint.t) (sum : Bigint.t) (t : int) = 1000Z * n * of_int t - 1000Z * sum
  let[@def] low (n : Bigint.t) (sum : Bigint.t) (k : int) (w : Bigint.t) (t : int) = far n sum t <= (0Z - of_int k - 5Z) * w
  let[@def] high (n : Bigint.t) (sum : Bigint.t) (k : int) (w : Bigint.t) (t : int) = (of_int k - 5Z) * w <= far n sum t
end

(* When the spread has a whole root [w], the places need no square: low up to and with [-(k + 5) w], and high from [(k - 5) w]
   on. So a position at a limit is not in the middle. *)
let (at_a_limit @ total) (s : sums) (k : {k : int | 300 <= k && k <= 3000}) (t : int)
    (w : {w : Bigint.t | 0 < Bigint.compare w 0Z && spread s === Bigint.mul w w}) :
    {u : unit | place_of s k t === (if Root.low s.n s.sum k w t then Low else if Root.high s.n s.sum k w t then High else Middle)} =
  let a = Exact.distance s.n s.sum t in
  place_of_def s k t; Exact.distance_def s.n s.sum t; Exact.minus_def a; Exact.shifted_def k 5; Exact.shifted_def k (-5);
  Root.far_def s.n s.sum t; Root.low_def s.n s.sum k w t; Root.high_def s.n s.sum k w t;
  Root.smaller 0Z w; Root.whole (Exact.minus a) (Exact.shifted k 5) w; Root.whole a (Exact.shifted k (-5)) w

(* {1 The unit of the deviation} *)

module Metres = struct
  open Bigint
  let (hundred @ total) (n : Bigint.t) (d : Bigint.t) :
      {u : unit | 1_000_000_000_000Z * ((100Z * n * d) * (100Z * n * d)) = (100Z * n * (1_000_000Z * d)) * (100Z * n * (1_000_000Z * d))} = ()
  let (grows @ total) (n : {n : Bigint.t | n > 0Z}) (a : Bigint.t) (b : {b : Bigint.t | a + 1Z <= b}) :
      {u : unit | 100Z * n * a + 1Z <= 100Z * n * b} =
    let _ : {u : unit | n * a + n <= n * b} = () in ()
  let (more @ total) (n : {n : Bigint.t | n > 0Z}) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | a <= b}) :
      {u : unit | 0Z <= 100Z * n * a && 100Z * n * a <= 100Z * n * b} =
    let _ : {u : unit | 0Z <= n * a} = () in
    let _ : {u : unit | n * a <= n * b} = () in ()

  (* Heights in centimetres with a deviation of [d] metres have the spread [(100 n d)] squared. *)
  let (deviation @ total) (n : {n : Bigint.t | n > 0Z}) (d : {d : Bigint.t | 0Z <= d}) (g : int) :
      {u : unit | Exact.deviates_at_most n ((100Z * n * d) * (100Z * n * d)) g === (1_000_000Z + 1_000_000Z * d <= of_int g)} =
    let x : {x : Bigint.t | x = of_int g - 1_000_000Z} = of_int g - 1_000_000Z in
    let y : {y : Bigint.t | y = 1_000_000Z * d} = 1_000_000Z * d in
    Exact.deviates_at_most_def n ((100Z * n * d) * (100Z * n * d)) g; hundred n d; Exact.square_def (100Z * n * x);
    if x < 0Z then ()
    else if y <= x then begin more n y x; Squares.grow (100Z * n * y) (100Z * n * x) end
    else begin more n x x; grows n x y; Root.smaller (100Z * n * x) (100Z * n * y) end
end

(* {1 Slope} *)

module Plane = struct
  open Bigint
  let (sides @ total) (a : Bigint.t) (b : Bigint.t) (e : Bigint.t) (s : Bigint.t) :
      {u : unit | (a * e * s) * (a * e * s) + (b * s * e) * (b * s * e) = (a * a + b * b) * ((e * s) * (e * s))} = ()

  (* On a plane that rises [a / 1000] to the east and [b / 1000] to the south, the neighbours are 2 pixels apart: [2 east]
     and [2 south] millimetres. In centimetres they differ by [a east / 5000] and [b south / 5000]. The squared tangent of the slope is
     [(a^2 + b^2) / 1000^2], whatever the shape of a pixel. *)
  let (slope @ total) (a : Bigint.t) (b : Bigint.t) (east : int) (south : int)
      (dx : {d : int | 5000Z * of_int d = a * of_int east}) (dy : {d : int | 5000Z * of_int d = b * of_int south}) :
      {u : unit | 1_000_000Z * Exact.rise dx dy east south = (a * a + b * b) * Exact.ground east south} =
    let e = of_int east in let s = of_int south in let x = of_int dx in let y = of_int dy in
    Exact.rise_def dx dy east south; Exact.ground_def east south;
    Exact.square_def (x * s); Exact.square_def (y * e); Exact.square_def (e * s);
    let _ : {u : unit | 5000Z * (x * s) = a * e * s} = () in
    let _ : {u : unit | 5000Z * (y * e) = b * s * e} = () in
    let _ : {u : unit | 25_000_000Z * ((x * s) * (x * s)) = (a * e * s) * (a * e * s)} = () in
    let _ : {u : unit | 25_000_000Z * ((y * e) * (y * e)) = (b * s * e) * (b * s * e)} = () in
    sides a b e s

  let[@def] near (p : Bigint.t) (n : Bigint.t) (d : Bigint.t) = p * d < 1_000_000_000_000Z * n && 1_000_000_000_000Z * n < p * d + d
end

(* A slope is undecided exactly when its squared tangent lies between the two numbers of one of the three angles. *)
let (undecided @ total) (n : Bigint.t) (d : {d : Bigint.t | 0 < Bigint.compare d 0Z}) :
    {u : unit | (level n d = 4) = (Plane.near (squared_tangent Five) n d || Plane.near (squared_tangent Six) n d
      || Plane.near (squared_tangent Twenty) n d)} =
  level_def n d; squared_tangent_def Five; squared_tangent_def Six; squared_tangent_def Twenty;
  let (one @ total) (a : angle) : {u : unit | Plane.near (squared_tangent a) n d
      = (not (Exact.less (squared_tangent a) n d) && not (Exact.more (squared_tangent a) n d))} =
    Plane.near_def (squared_tangent a) n d; Exact.less_def (squared_tangent a) n d; Exact.more_def (squared_tangent a) n d in
  one Five; one Six; one Twenty;
  Exact.less_def (squared_tangent Five) n d; Exact.less_def (squared_tangent Six) n d; Exact.less_def (squared_tangent Twenty) n d;
  Exact.more_def (squared_tangent Five) n d; Exact.more_def (squared_tangent Six) n d; Exact.more_def (squared_tangent Twenty) n d

(* {1 What is accepted} *)

let rec (widths_when @ total) (a : grid) (b : grid) (m : {m : int | 0 <= m})
    (each : ((r : {r : int | 0 <= r && r < m}) -> {u : unit | width a r = width b r}) @ total) : {u : unit | same_widths a b m} =
  same_widths_def a b m;
  if m = 0 then () else begin
    let k : {k : int | k = m - 1 && 0 <= k} = m - 1 in
    let (fewer @ total) (r : {r : int | 0 <= r && r < k}) : {u : unit | width a r = width b r} = each r in
    widths_when a b k fewer; each k
  end
[@@decreases let m : int = m in m]

let rec (widths_at @ total) (a : grid) (b : grid) (m : {m : int | 0 <= m && same_widths a b m}) (r : {r : int | 0 <= r && r < m}) :
    {u : unit | width a r = width b r} =
  same_widths_def a b m;
  if r = m - 1 then () else widths_at a b (m - 1) r
[@@decreases let m : int = m in m]

let rec (positive_when @ total) (a : int iarray) (m : {m : int | 0 <= m})
    (each : ((r : {r : int | 0 <= r && r < m}) -> {u : unit | 1 <= length_at a r}) @ total) : {u : unit | all_positive a m} =
  all_positive_def a m;
  if m = 0 then () else begin
    let k : {k : int | k = m - 1 && 0 <= k} = m - 1 in
    let (fewer @ total) (r : {r : int | 0 <= r && r < k}) : {u : unit | 1 <= length_at a r} = each r in
    positive_when a k fewer; each k
  end
[@@decreases let m : int = m in m]

let rec (positive_at @ total) (a : int iarray) (m : {m : int | 0 <= m && all_positive a m}) (r : {r : int | 0 <= r && r < m}) :
    {u : unit | 1 <= length_at a r} =
  all_positive_def a m;
  if r = m - 1 then () else positive_at a (m - 1) r
[@@decreases let m : int = m in m]

(* A width and a height above 0 for each row of the heights and no more, and a zone with as many rows, each as long:
   that is enough for an answer. *)
let (enough @ total) (r : rule) (m : {m : land_maps | Iarray.length m.east = Iarray.length m.ground
      && Iarray.length m.south = Iarray.length m.ground && Iarray.length m.area = Iarray.length m.ground})
    (row : ((y : {y : int | 0 <= y && y < Iarray.length m.ground}) ->
      {u : unit | 1 <= length_at m.east y && 1 <= length_at m.south y && width m.area y = width m.ground y}) @ total)
    (a : {a : answer | from_right r m a}) : {u : unit | a.found.status = 0} =
  let n : {n : int | n = Iarray.length m.ground && 0 <= n} = Iarray.length m.ground in
  let (e @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | 1 <= length_at m.east y} = row y in
  let (s @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | 1 <= length_at m.south y} = row y in
  let (w @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | width m.area y = width m.ground y} = row y in
  positive_when m.east n e; positive_when m.south n s; widths_when m.area m.ground n w;
  surveyed_def m; same_shape_def m.area m.ground; from_right_def r m a

(* And all of it is needed. Without it there is no map. *)
let (needed @ total) (r : rule) (m : land_maps) (a : {a : answer | from_right r m a}) (y : {y : int | 0 <= y && y < Iarray.length m.ground}) :
    {u : unit | if a.found.status = 0 then
        Iarray.length m.east = Iarray.length m.ground && Iarray.length m.south = Iarray.length m.ground
        && Iarray.length m.area = Iarray.length m.ground
        && 1 <= length_at m.east y && 1 <= length_at m.south y && width m.area y = width m.ground y
      else a.found.status = 1 && Iarray.length a.found.classes = 0 && Iarray.length a.slope_map = 0} =
  let n : {n : int | n = Iarray.length m.ground && 0 <= n} = Iarray.length m.ground in
  from_right_def r m a; surveyed_def m; same_shape_def m.area m.ground; nothing_def a.found;
  if a.found.status = 0 then begin positive_at m.east n y; positive_at m.south n y; widths_at m.area m.ground n y end else ()

(* The same for slopes from another source: a zone and slopes with as many rows as the heights, each as long. *)
let (enough_maps @ total) (r : rule) (m : {m : maps | Iarray.length m.zone = Iarray.length m.heights
      && Iarray.length m.slopes = Iarray.length m.heights})
    (row : ((y : {y : int | 0 <= y && y < Iarray.length m.heights}) ->
      {u : unit | width m.zone y = width m.heights y && width m.slopes y = width m.heights y}) @ total)
    (o : {o : outcome | right r m o}) : {u : unit | o.status = 0} =
  let n : {n : int | n = Iarray.length m.heights && 0 <= n} = Iarray.length m.heights in
  let (z @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | width m.zone y = width m.heights y} = row y in
  let (s @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | width m.slopes y = width m.heights y} = row y in
  widths_when m.zone m.heights n z; widths_when m.slopes m.heights n s;
  accepted_def m; same_shape_def m.zone m.heights; same_shape_def m.slopes m.heights; right_def r m o

let (needed_maps @ total) (r : rule) (m : maps) (o : {o : outcome | right r m o}) (y : {y : int | 0 <= y && y < Iarray.length m.heights}) :
    {u : unit | if o.status = 0 then
        Iarray.length m.zone = Iarray.length m.heights && Iarray.length m.slopes = Iarray.length m.heights
        && width m.zone y = width m.heights y && width m.slopes y = width m.heights y
      else o.status = 1 && Iarray.length o.classes = 0} =
  let n : {n : int | n = Iarray.length m.heights && 0 <= n} = Iarray.length m.heights in
  right_def r m o; accepted_def m; same_shape_def m.zone m.heights; same_shape_def m.slopes m.heights; nothing_def o;
  if o.status = 0 then begin widths_at m.zone m.heights n y; widths_at m.slopes m.heights n y end else ()

(* {1 What an answer says at every place} *)

type yes = {o : outcome | o.status = 0}

(* The heights of the zone: those with a 1 there, from -100,000 to 1,000,000. Off the map there is nothing. *)
let (clipped_at @ total) (r : rule) (m : maps) (o : {o : yes | right r m o}) (y : int) (x : int) :
    {u : unit | at o.clipped y x
      = (if at m.zone y x = 1 && -100_000 <= at m.heights y x && at m.heights y x <= 1_000_000 then at m.heights y x else none ())} =
  right_def r m o; answered_def r m o;
  let c = { heights = m.heights; zone = m.zone } in
  let w = Clipped c in
  place w m.heights o.clipped y x; wanted_def w y x (at o.clipped y x);
  if 0 <= x && x < width m.heights y then () else beyond m.heights y x

let[@def] seen_by (r : rule) (m : maps) (o : outcome) : grid = if r.clip then o.clipped else m.heights

(* A position for the pixels of the zone alone. *)
let (positions_at @ total) (r : rule) (m : maps) (o : {o : yes | right r m o}) (y : int) (x : int) :
    {u : unit | if at m.zone y x = 1 then
        is_position (seen_by r m o) r.small y x (at o.small_position y x) && is_position (seen_by r m o) r.large y x (at o.large_position y x)
      else at o.small_position y x = none () && at o.large_position y x = none ()} =
  right_def r m o; answered_def r m o; clipped_at r m o y x; seen_by_def r m o;
  let seen : grid = if r.clip then o.clipped else m.heights in
  positions_def seen m.zone r.small; positions_def seen m.zone r.large;
  let s = positions seen m.zone r.small in
  let l = positions seen m.zone r.large in
  place s m.heights o.small_position y x; place l m.heights o.large_position y x;
  wanted_def s y x (at o.small_position y x); wanted_def l y x (at o.large_position y x);
  if 0 <= x && x < width m.heights y then () else begin
    beyond m.heights y x; is_position_def seen r.small y x (none ()); is_position_def seen r.large y x (none ())
  end

let (classes_at @ total) (r : rule) (m : maps) (o : {o : yes | right r m o}) (y : int)
    (x : {x : int | 0 <= x && x < width m.heights y}) :
    {u : unit | at o.classes y x = class_at m.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums y x
      && width o.classes y = width m.heights y && Iarray.length o.classes = Iarray.length m.heights} =
  right_def r m o; answered_def r m o;
  let c = { within = m.zone; small = o.small_position; large = o.large_position; slopes = m.slopes;
            limit = o.limit_used; s = o.small_sums; l = o.large_sums } in
  let w = Landform c in
  place w m.heights o.classes y x; wanted_def w y x (at o.classes y x); holds_def w m.heights o.classes;
  width_def m.heights y; row_of w m.heights o.classes (Iarray.length m.heights) y

let (same_width @ total) (r : rule) (m : maps) (o : {o : yes | right r m o}) (y : int) :
    {u : unit | width o.classes y = width m.heights y && Iarray.length o.classes = Iarray.length m.heights} =
  right_def r m o; answered_def r m o;
  let c = { within = m.zone; small = o.small_position; large = o.large_position; slopes = m.slopes;
            limit = o.limit_used; s = o.small_sums; l = o.large_sums } in
  let w = Landform c in
  holds_def w m.heights o.classes; width_def m.heights y; width_def o.classes y;
  if 0 <= y && y < Iarray.length m.heights then row_of w m.heights o.classes (Iarray.length m.heights) y else ()

(* The sums are those of the heights of the zone and of the two maps of positions. The limit is the given one, or that of
   these heights. *)
let (numbers @ total) (r : rule) (m : maps) (o : {o : yes | right r m o}) :
    {u : unit | sums_of o.clipped o.relief && sums_of o.small_position o.small_sums && sums_of o.large_position o.large_sums
      && o.limit_used = o.shown.k && (match r.limit with Fixed k -> o.limit_used = k | Relief -> is_limit o.relief o.shown)} =
  right_def r m o; answered_def r m o; limit_right_def r.limit o.relief o.shown o.limit_used

(* The class of a pixel with both positions: each position on the scale of its own map. *)
let (class_of_places @ total) (r : rule) (m : maps) (o : {o : yes | right r m o}) (y : int)
    (x : {x : int | 0 <= x && x < width m.heights y && at m.zone y x = 1
      && at o.small_position y x <> none () && at o.large_position y x <> none ()}) :
    {u : unit | at o.classes y x = landform (place_of o.small_sums o.limit_used (at o.small_position y x))
        (place_of o.large_sums o.limit_used (at o.large_position y x)) (at m.slopes y x)} =
  classes_at r m o y x;
  class_at_def m.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums y x

(* A place that does not have 1 in the zone has 15, and one that has it never. Inside, a pixel without a position has 14. *)
let (class_range @ total) (r : rule) (m : maps) (o : {o : yes | right r m o}) (y : int)
    (x : {x : int | 0 <= x && x < width m.heights y}) :
    {u : unit | 1 <= at o.classes y x && at o.classes y x <= 15 && at o.classes y x <> 12
      && (at o.classes y x = 15) = (at m.zone y x <> 1)
      && (at m.zone y x <> 1 || at o.small_position y x <> none () || at o.classes y x = 14)
      && (at m.zone y x <> 1 || at o.large_position y x <> none () || at o.classes y x = 14)} =
  classes_at r m o y x;
  class_at_def m.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums y x;
  let s = place_of o.small_sums o.limit_used (at o.small_position y x) in
  let l = place_of o.large_sums o.limit_used (at o.large_position y x) in
  let v : {v : int | v = at m.slopes y x} = at m.slopes y x in
  landform_def s l v; by_slope_def v 5 6 8 1 3; by_slope_def v 7 8 8 2 3

(* The slopes of an answer from elevation: a number from 0 to 4 where all four neighbours have a height, in the zone or not,
   and none elsewhere. *)
let[@def] height_there (g : grid) (r : int) (i : int) = -100_000 <= at g r i && at g r i <= 1_000_000
let (slopes_at @ total) (r : rule) (m : land_maps) (a : {a : answer | from_right r m a && a.found.status = 0}) (y : int)
    (x : {x : int | 0 <= x && x < width m.ground y}) :
    {u : unit | at a.slope_map y x = slope_level m.ground m.east m.south y x
      && (if height_there m.ground y (x + 1) && height_there m.ground y (x - 1) && height_there m.ground (y + 1) x && height_there m.ground (y - 1) x
          then 0 <= at a.slope_map y x && at a.slope_map y x <= 4 else at a.slope_map y x = none ())} =
  from_right_def r m a; slopes_of_def m;
  let c = { relief = m.ground; east = m.east; south = m.south } in
  let w = Slope c in
  place w m.ground a.slope_map y x; wanted_def w y x (at a.slope_map y x);
  slope_level_def m.ground m.east m.south y x; slope_small m.ground m.east m.south y x;
  height_there_def m.ground y (x + 1); height_there_def m.ground y (x - 1); height_there_def m.ground (y + 1) x; height_there_def m.ground (y - 1) x;
  let n = Exact.rise (at m.ground y (x + 1) - at m.ground y (x - 1)) (at m.ground (y + 1) x - at m.ground (y - 1) x) (length_at m.east y) (length_at m.south y) in
  level_def n (Exact.ground (length_at m.east y) (length_at m.south y))
