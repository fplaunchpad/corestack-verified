(* What a landform depends on: the heights of the zone and, without [clip], those on the rings around its pixels. And a
   pixel has a position as soon as one place on its ring has a height. *)
open Landforms_spec
open Ring
open Measure
open Landforms
open Landforms_laws

(* {1 Two maps with the same heights on a ring} *)

let rec (row_same @ total) (q : count) (g : grid) (h : grid) (k : ring) (r : int) (i : int) (dy : int) (n : step)
    (each : ((dx : int) -> {u : unit | not (on_ring k dy dx) || at g (r + dy) (i + dx) = at h (r + dy) (i + dx)}) @ total) :
    {u : unit | ring_row q g k r i dy n = ring_row q h k r i dy n} =
  ring_row_def q g k r i dy n; ring_row_def q h k r i dy n;
  if n < -k.outer then () else begin
    row_same q g h k r i dy (n - 1) each; each n; term_def q g (r + dy) (i + n); term_def q h (r + dy) (i + n)
  end
[@@decreases let n : int = n in n + 101]

let rec (rows_same @ total) (q : count) (g : grid) (h : grid) (k : ring) (r : int) (i : int) (m : step)
    (each : ((dy : int) -> (dx : int) -> {u : unit | not (on_ring k dy dx) || at g (r + dy) (i + dx) = at h (r + dy) (i + dx)}) @ total) :
    {u : unit | ring_rows q g k r i m = ring_rows q h k r i m} =
  ring_rows_def q g k r i m; ring_rows_def q h k r i m;
  if m < -k.outer then () else begin
    let (row @ total) (dx : int) : {u : unit | not (on_ring k m dx) || at g (r + m) (i + dx) = at h (r + m) (i + dx)} = each m dx in
    rows_same q g h k r i (m - 1) each; row_same q g h k r i m k.outer row
  end
[@@decreases let m : int = m in m + 101]

let (position_same @ total) (g : grid) (h : grid) (k : ring) (r : int) (i : int) (t : {t : int | is_position g k r i t})
    (v : {v : int | is_position h k r i v && at g r i = at h r i})
    (each : ((dy : int) -> (dx : int) -> {u : unit | not (on_ring k dy dx) || at g (r + dy) (i + dx) = at h (r + dy) (i + dx)}) @ total) :
    {u : unit | t = v} =
  rows_same Cells g h k r i k.outer each; rows_same Heights g h k r i k.outer each;
  ring_sum_def Cells g k r i; ring_sum_def Cells h k r i; ring_sum_def Heights g k r i; ring_sum_def Heights h k r i;
  is_position_def g k r i v; is_position_def h k r i v;
  one_position g k r i t v

(* {1 Two maps with the same numbers} *)

let rec (row_powers_same @ total) (e : int) (g : grid) (h : grid) (r : int) (n : {n : int | 0 <= n})
    (each : ((y : int) -> (x : int) -> {u : unit | at g y x = at h y x}) @ total) : {u : unit | row_powers e g r n === row_powers e h r n} =
  row_powers_def e g r n; row_powers_def e h r n;
  if n = 0 then () else begin row_powers_same e g h r (n - 1) each; each r (n - 1) end
[@@decreases let n : int = n in n]

let rec (powers_same @ total) (e : int) (g : grid) (h : grid) (m : {m : int | 0 <= m})
    (wide : ((y : {y : int | 0 <= y}) -> {u : unit | width g y = width h y}) @ total)
    (each : ((y : int) -> (x : int) -> {u : unit | at g y x = at h y x}) @ total) : {u : unit | powers e g m === powers e h m} =
  powers_def e g m; powers_def e h m;
  if m = 0 then () else begin
    powers_same e g h (m - 1) wide each; wide (m - 1); width_range g (m - 1); row_powers_same e g h (m - 1) (width g (m - 1)) each
  end
[@@decreases let m : int = m in m]

let (sums_same @ total) (g : grid) (h : {h : grid | Iarray.length g = Iarray.length h}) (s : {s : sums | sums_of g s}) (t : {t : sums | sums_of h t})
    (wide : ((y : {y : int | 0 <= y}) -> {u : unit | width g y = width h y}) @ total)
    (each : ((y : int) -> (x : int) -> {u : unit | at g y x = at h y x}) @ total) : {u : unit | s === t} =
  let n : {n : int | n = Iarray.length g && 0 <= n} = Iarray.length g in
  sums_of_def g s; sums_of_def h t; powers_same 0 g h n wide each; powers_same 1 g h n wide each; powers_same 2 g h n wide each

(* {1 Heights that change nothing} *)

(* A place that a pixel of the zone depends on: itself, and without [clip] the places on its two rings. *)
let[@def] in_reach (r : rule) (dy : int) (dx : int) =
  (dy = 0 && dx = 0) || (not r.clip && (on_ring r.small dy dx || on_ring r.large dy dx))

let (shape_of @ total) (w : wish) (like : grid) (g : {g : grid | holds w like g}) (y : int) :
    {u : unit | width g y = width like y && Iarray.length g = Iarray.length like} =
  holds_def w like g; width_def g y; width_def like y;
  if 0 <= y && y < Iarray.length like then row_of w like g (Iarray.length like) y else ()

let[@def] with_others (m : maps) (heights : grid) (slopes : grid) = { heights; zone = m.zone; slopes }

(* [far] is another map of heights that agrees with the first one at every place in reach of the zone, and [tilt] one of
   slopes that agrees in the zone. Then the limit, every position and every class are the same. So a height outside the zone and beyond every ring of the zone counts nowhere,
   and with [clip] no height outside the zone does. *)
let (out_of_reach @ total) (r : rule) (m : maps) (far : grid) (tilt : grid)
    (same : ((y : int) -> (x : {x : int | at m.zone y x = 1}) -> (dy : int) -> (dx : {dx : int | in_reach r dy dx}) ->
      {u : unit | at m.heights (y + dy) (x + dx) = at far (y + dy) (x + dx)}) @ total)
    (same_slope : ((y : int) -> (x : {x : int | at m.zone y x = 1}) -> {u : unit | at m.slopes y x = at tilt y x}) @ total)
    (o : {o : yes | right r m o}) (p : {p : yes | right r (with_others m far tilt) p}) (y : int) (x : int) :
    {u : unit | at o.classes y x = at p.classes y x && at o.small_position y x = at p.small_position y x
      && at o.large_position y x = at p.large_position y x && o.limit_used = p.limit_used} =
  let m' : maps = with_others m far tilt in
  with_others_def m far tilt; right_def r m o; right_def r m' p; answered_def r m o; answered_def r m' p;
  accepted_def m; accepted_def m'; same_shape_def m.zone m.heights; same_shape_def m.zone far;
  let n : {n : int | n = Iarray.length m.zone && 0 <= n} = Iarray.length m.zone in
  let (like @ total) (y : int) : {u : unit | width m.heights y = width far y && Iarray.length m.heights = Iarray.length far} =
    width_def m.heights y; width_def far y;
    if 0 <= y && y < n then begin widths_at m.zone m.heights n y; widths_at m.zone far n y end else () in
  in_reach_def r 0 0;
  let (clip @ total) (y : int) (x : int) : {u : unit | at o.clipped y x = at p.clipped y x} =
    clipped_at r m o y x; clipped_at r m' p y x;
    if at m.zone y x = 1 then same y x 0 0 else () in
  let seen : grid = seen_by r m o in
  let seen' : grid = seen_by r m' p in
  seen_by_def r m o; seen_by_def r m' p;
  let (positions @ total) (y : int) (x : int) : {u : unit | at o.small_position y x = at p.small_position y x
      && at o.large_position y x = at p.large_position y x} =
    positions_at r m o y x; positions_at r m' p y x;
    if at m.zone y x = 1 then begin
      let (small @ total) (dy : int) (dx : int) :
          {u : unit | not (on_ring r.small dy dx) || at seen (y + dy) (x + dx) = at seen' (y + dy) (x + dx)} =
        clip (y + dy) (x + dx); in_reach_def r dy dx;
        if not r.clip && on_ring r.small dy dx then same y x dy dx else () in
      let (large @ total) (dy : int) (dx : int) :
          {u : unit | not (on_ring r.large dy dx) || at seen (y + dy) (x + dx) = at seen' (y + dy) (x + dx)} =
        clip (y + dy) (x + dx); in_reach_def r dy dx;
        if not r.clip && on_ring r.large dy dx then same y x dy dx else () in
      clip y x; same y x 0 0;
      position_same seen seen' r.small y x (at o.small_position y x) (at p.small_position y x) small;
      position_same seen seen' r.large y x (at o.large_position y x) (at p.large_position y x) large
    end else () in
  let (small @ total) (y : int) (x : int) : {u : unit | at o.small_position y x = at p.small_position y x} = positions y x in
  let (large @ total) (y : int) (x : int) : {u : unit | at o.large_position y x = at p.large_position y x} = positions y x in
  let c = Clipped { heights = m.heights; zone = m.zone } in
  let c' = Clipped { heights = far; zone = m.zone } in
  positions_def seen m.zone r.small; positions_def seen m.zone r.large; positions_def seen' m.zone r.small; positions_def seen' m.zone r.large;
  let s = Landforms.positions seen m.zone r.small in let s' = Landforms.positions seen' m.zone r.small in
  let l = Landforms.positions seen m.zone r.large in let l' = Landforms.positions seen' m.zone r.large in
  let (wide @ total) (y : {y : int | 0 <= y}) : {u : unit | width o.clipped y = width p.clipped y} =
    shape_of c m.heights o.clipped y; shape_of c' far p.clipped y; like y in
  let (wide_small @ total) (y : {y : int | 0 <= y}) : {u : unit | width o.small_position y = width p.small_position y} =
    shape_of s m.heights o.small_position y; shape_of s' far p.small_position y; like y in
  let (wide_large @ total) (y : {y : int | 0 <= y}) : {u : unit | width o.large_position y = width p.large_position y} =
    shape_of l m.heights o.large_position y; shape_of l' far p.large_position y; like y in
  shape_of c m.heights o.clipped 0; shape_of c' far p.clipped 0; like 0;
  shape_of s m.heights o.small_position 0; shape_of s' far p.small_position 0;
  shape_of l m.heights o.large_position 0; shape_of l' far p.large_position 0;
  sums_same o.clipped p.clipped o.relief p.relief wide clip;
  sums_same o.small_position p.small_position o.small_sums p.small_sums wide_small small;
  sums_same o.large_position p.large_position o.large_sums p.large_sums wide_large large;
  numbers r m o; numbers r m' p; spread_from_0 o.clipped o.relief;
  (match r.limit with Fixed _ -> () | Relief -> Limits.one_limit o.relief o.shown p.shown);
  positions y x; like y;
  if 0 <= x && x < width m.heights y then begin
    classes_at r m o y x; classes_at r m' p y x;
    class_at_def m.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums y x;
    class_at_def m.zone p.small_position p.large_position tilt p.limit_used p.small_sums p.large_sums y x;
    if at m.zone y x = 1 then same_slope y x else ()
  end else begin
    let f = Landform { within = m.zone; small = o.small_position; large = o.large_position; slopes = m.slopes; limit = o.limit_used; s = o.small_sums; l = o.large_sums } in
    let f' = Landform { within = m.zone; small = p.small_position; large = p.large_position; slopes = tilt; limit = p.limit_used; s = p.small_sums; l = p.large_sums } in
    shape_of f m.heights o.classes y; shape_of f' far p.classes y; beyond o.classes y x; beyond p.classes y x
  end

(* The same from elevation, where the slopes come from the heights: the four neighbours are in reach as well. *)
let[@def] beside (dy : int) (dx : int) = (dy = 0 && (dx = 1 || dx = -1)) || (dx = 0 && (dy = 1 || dy = -1))

let (ground_out_of_reach @ total) (r : rule) (m : land_maps) (far : grid)
    (same : ((y : int) -> (x : {x : int | at m.area y x = 1}) -> (dy : int) -> (dx : {dx : int | in_reach r dy dx || beside dy dx}) ->
      {u : unit | at m.ground (y + dy) (x + dx) = at far (y + dy) (x + dx)}) @ total)
    (a : {a : answer | from_right r m a && a.found.status = 0})
    (b : {b : answer | from_right r { ground = far; area = m.area; east = m.east; south = m.south } b && b.found.status = 0})
    (y : int) (x : int) : {u : unit | at a.found.classes y x = at b.found.classes y x && a.found.limit_used = b.found.limit_used} =
  let m' : land_maps = { ground = far; area = m.area; east = m.east; south = m.south } in
  from_right_def r m a; from_right_def r m' b; surveyed_def m; surveyed_def m';
  let n = with_slopes m a.slope_map in
  let n' = with_slopes m' b.slope_map in
  with_slopes_def m a.slope_map; with_slopes_def m' b.slope_map; with_others_def n far b.slope_map;
  right_def r n a.found; right_def r n' b.found;
  let (near @ total) (y : int) (x : {x : int | at n.zone y x = 1}) (dy : int) (dx : {dx : int | in_reach r dy dx}) :
      {u : unit | at n.heights (y + dy) (x + dx) = at far (y + dy) (x + dx)} = same y x dy dx in
  same_shape_def m.area m.ground; same_shape_def m.area far;
  let (tilt @ total) (y : int) (x : {x : int | at n.zone y x = 1}) : {u : unit | at n.slopes y x = at b.slope_map y x} =
    let h : {n : int | n = Iarray.length m.area && 0 <= n} = Iarray.length m.area in
    beside_def 0 1; beside_def 0 (-1); beside_def 1 0; beside_def (-1) 0;
    same y x 0 1; same y x 0 (-1); same y x 1 0; same y x (-1) 0;
    width_def m.area y; at_def m.area y x;
    widths_at m.area m.ground h y; widths_at m.area far h y;
    (if 0 <= x && x < width m.area y then () else beyond m.area y x);
    slopes_at r m a y x; slopes_at r m' b y x;
    slope_level_def m.ground m.east m.south y x; slope_level_def far m.east m.south y x in
  out_of_reach r n far b.slope_map near tilt a.found b.found y x

(* {1 When a pixel has a position} *)

let rec (row_counts @ total) (g : grid) (k : ring) (r : spot) (i : spot) (dy : step) (n : step)
    (dx : {dx : int | -k.outer <= dx && dx <= n && on_ring k dy dx && is_height (at g (r + dy) (i + dx))}) :
    {u : unit | 1 <= ring_row Cells g k r i dy n} =
  ring_row_def Cells g k r i dy n; row_mean g k r i dy (n - 1); term_def Cells g (r + dy) (i + n);
  if dx = n then () else row_counts g k r i dy (n - 1) dx
[@@decreases let n : int = n in n + 101]

let rec (rows_count @ total) (g : grid) (k : ring) (r : spot) (i : spot) (m : step) (dy : {dy : int | -k.outer <= dy && dy <= m})
    (dx : {dx : int | -k.outer <= dx && dx <= k.outer && on_ring k dy dx && is_height (at g (r + dy) (i + dx))}) :
    {u : unit | 1 <= ring_rows Cells g k r i m} =
  ring_rows_def Cells g k r i m; rows_mean g k r i (m - 1); row_mean g k r i m k.outer;
  if dy = m then row_counts g k r i dy k.outer dx else rows_count g k r i (m - 1) dy dx
[@@decreases let m : int = m in m + 101]

(* One place on the ring that has a height is enough for a position. *)
let (one_is_enough @ total) (g : grid) (k : ring) (r : spot) (i : {i : spot | is_height (at g r i)})
    (dy : {d : int | -k.outer <= d && d <= k.outer})
    (dx : {dx : int | -k.outer <= dx && dx <= k.outer && on_ring k dy dx && is_height (at g (r + dy) (i + dx))})
    (t : {t : int | is_position g k r i t}) : {u : unit | t <> none ()} =
  is_position_def g k r i t; ring_sum_def Cells g k r i; rows_count g k r i k.outer dy dx
