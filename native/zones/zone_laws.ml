(* Laws of the zone, in other words. What needs the logarithm, the exponential, the cosine or pi is in lean/Results.lean. *)
open Bigint
open Zone_spec

(* {1 The bounds}  Each rounded number lies between two bounds with the distance [2 s / d]. When the program says that it is
   sure, both bounds and all that is between them have one nearest whole number. *)

let (one_nearest @ total) (n : t) (d : {d : t | 0Z < d}) (s : {s : t | 0Z <= s && Real_spec.clear n d s}) (v : t) (k : {k : t | 0Z < k && (n - s) * k <= v * d && v * d <= (n + s) * k}) :
    {u : unit | Figure_laws.Fact.is_nearest v k (Real_spec.nearest n d)} =
  ghost_ (Real_spec.clear_def n d s; Real_spec.nearest_def n d; let q = Real_spec.nearest n d in Figure_laws.Fact.is_nearest_def v k q;
    let e = 2Z * d in let low = 2Z * n - 2Z * s + d in let high = 2Z * n + 2Z * s + d in
    let _ : {u : unit | q * e <= low && high < q * e + e} = (let a = modulo low e in let b = modulo high e in let _ : {u : unit | low = q * e + a && high = q * e + b && 0Z <= a && b < e} = () in ()) in
    let _ : {u : unit | (2Z * q - 1Z) * d <= 2Z * (n - s) && 2Z * (n + s) < (2Z * q + 1Z) * d} = () in
    let _ : {u : unit | (2Z * q - 1Z) * d * k <= 2Z * (n - s) * k && 2Z * (n + s) * k < (2Z * q + 1Z) * d * k} = () in
    let _ : {u : unit | (2Z * q - 1Z) * k * d <= 2Z * v * d && 2Z * v * d < (2Z * q + 1Z) * k * d} = () in
    (if 2Z * v < (2Z * q - 1Z) * k then (let _ : {u : unit | 2Z * v * d < (2Z * q - 1Z) * k * d} = () in ()) else ());
    if (2Z * q + 1Z) * k <= 2Z * v then (let _ : {u : unit | (2Z * q + 1Z) * k * d <= 2Z * v * d} = () in ()) else ())

(* The bounds of the radius are 2 * 10^-12 mm apart, where the rule asks for 10^-6. *)
let (bounds_close @ total) () : {u : unit | 1_000_000_000_000Z * Real_spec.slack () = Real_spec.unit_of () && 0Z < Real_spec.slack ()} =
  ghost_ (Real_spec.slack_def (); Real_spec.unit_of_def (); Real_spec.one_def ())

(* {1 What is given out when the program is sure}  [v] / [k] is any fraction between the bounds. *)

let (sure_none @ total) (a : t) (z : {z : zone | zone_right No_round a z && z.sure_radius}) (v : t)
    (k : {k : t | 0Z < k && (let n = Real_spec.first a + Real_spec.second a in (n - Real_spec.slack ()) * k <= v * Real_spec.unit_of () && v * Real_spec.unit_of () <= (n + Real_spec.slack ()) * k)}) :
    {u : unit | Figure_laws.Fact.is_nearest v k z.radius} =
  ghost_ (zone_right_def No_round a z; radius_def No_round a; sure_def No_round a; Real_spec.radius_none_def a; Real_spec.sure_none_def a; Real_spec.slack_def (); Real_spec.unit_of_def (); Real_spec.one_def ();
    one_nearest (Real_spec.first a + Real_spec.second a) (Real_spec.unit_of ()) (Real_spec.slack ()) v k)

(* With [Whole] the radius is a whole number of metres. *)
let (whole_metres @ total) (a : t) (z : {z : zone | zone_right Whole a z}) : {u : unit | modulo z.radius 1000Z = 0Z} =
  ghost_ (zone_right_def Whole a z; radius_def Whole a; Real_spec.radius_whole_def a)

(* {1 The points of the zone} *)

(* The point on the meridian of the centre is in the zone exactly when it is no more than [r] millimetres to the north or south;
   and the same for the points to the east and west. *)
let (square_less @ total) (a : t) (b : {b : t | 0Z <= b}) : {u : unit | Stdlib.( = ) (a * a <= b * b) (~-b <= a && a <= b)} =
  ghost_ (if b < a then (let _ : {u : unit | b * b < a * a} = () in ()) else if a < ~-b then (let _ : {u : unit | b * b < a * a} = () in ()) else (let _ : {u : unit | 0Z <= (b - a) * (b + a)} = () in ()))
let (north_south @ total) (s : scales) (x : t) (y : t) (r : {r : t | 0Z <= r}) (u : {u : t | 0Z < u}) (py : t) (px : {px : t | 1_000_000_000Z * px = x * u}) :
    {q : unit | Stdlib.( = ) (in_zone s x y r u px py) ((1_000_000_000Z * py - y * u) * s.north <= r * 1_000_000_000Z * u && (y * u - 1_000_000_000Z * py) * s.north <= r * 1_000_000_000Z * u)} =
  ghost_ (in_zone_def s x y r u px py; square_less ((1_000_000_000Z * py - y * u) * s.north) (r * 1_000_000_000Z * u))
let (east_west @ total) (s : scales) (x : t) (y : t) (r : {r : t | 0Z <= r}) (u : {u : t | 0Z < u}) (px : t) (py : {py : t | 1_000_000_000Z * py = y * u}) :
    {q : unit | Stdlib.( = ) (in_zone s x y r u px py) ((1_000_000_000Z * px - x * u) * s.east <= r * 1_000_000_000Z * u && (x * u - 1_000_000_000Z * px) * s.east <= r * 1_000_000_000Z * u)} =
  ghost_ (in_zone_def s x y r u px py; square_less ((1_000_000_000Z * px - x * u) * s.east) (r * 1_000_000_000Z * u))
(* A larger radius loses no point. *)
let (larger_radius @ total) (s : scales) (x : t) (y : t) (r : {r : t | 0Z <= r}) (l : {l : t | r <= l}) (u : {u : t | 0Z < u}) (px : t) (py : {py : t | in_zone s x y r u px py}) :
    {q : unit | in_zone s x y l u px py} =
  ghost_ (in_zone_def s x y r u px py; in_zone_def s x y l u px py; let a = r * 1_000_000_000Z * u in let b = l * 1_000_000_000Z * u in let _ : {u : unit | 0Z <= a && a <= b} = () in square_less a b)

(* Nor does a point that is no farther to the east or west and no farther to the north or south than one in the zone, on
   whichever side of the centre it lies. *)
let[@def] no_farther (a : t) (b : t) = (b <= a || b <= ~-a) && (~-b <= a || ~-b <= ~-a)
let (nearer @ total) (s : scales) (x : t) (y : t) (r : t) (u : t) (px : t) (py : {py : t | in_zone s x y r u px py}) (qx : t)
    (qy : {qy : t | no_farther ((1_000_000_000Z * px - x * u) * s.east) ((1_000_000_000Z * qx - x * u) * s.east) && no_farther ((1_000_000_000Z * py - y * u) * s.north) ((1_000_000_000Z * qy - y * u) * s.north)}) :
    {q : unit | in_zone s x y r u qx qy} =
  ghost_ (in_zone_def s x y r u px py; in_zone_def s x y r u qx qy;
    let small (a : t) (b : {b : t | no_farther a b}) : {u : unit | b * b <= a * a} = (no_farther_def a b; if a < 0Z then square_less b (~-a) else square_less b a) in
    let add (a : t) (b : t) (c : t) (d : t) (e : {e : t | no_farther a b && no_farther c d && a * a + c * c <= e}) : {u : unit | b * b + d * d <= e} = (small a b; small c d) in
    let k = r * 1_000_000_000Z * u in
    add ((1_000_000_000Z * px - x * u) * s.east) ((1_000_000_000Z * qx - x * u) * s.east) ((1_000_000_000Z * py - y * u) * s.north) ((1_000_000_000Z * qy - y * u) * s.north) (k * k))

(* Every point, also off the axes. [e] and [n] are its distances to the east and to the north of the centre, in degrees times
   u 10^9. The square of e kx, and what the square of n ky leaves of the square of the radius. *)
let (circle @ total) (s : scales) (x : t) (y : t) (r : {r : t | 0Z <= r}) (u : t) (px : t) (py : t) :
    {q : unit | let e = 1_000_000_000Z * px - x * u in let n = 1_000_000_000Z * py - y * u in let k = 1_000_000_000Z * u in
      Stdlib.( = ) (in_zone s x y r u px py) (e * s.east * (e * s.east) <= r * k * (r * k) - n * s.north * (n * s.north))} =
  ghost_ (in_zone_def s x y r u px py)
(* The figures of a zone all belong to the radius that is given out, and which radius that is. *)
let (figures_of_radius @ total) (round : round) (a : t) (z : {z : zone | zone_right round a z}) :
    {u : unit | z.zone_area = Real_spec.zone_area z.radius && Stdlib.( = ) z.beyond (Real_spec.is_beyond z.radius a) && Stdlib.( = ) z.sure_area (Real_spec.sure_beyond z.radius a && Real_spec.sure_area z.radius)
      && (match round with
          | Whole -> z.radius = Real_spec.radius_whole a && Stdlib.( = ) z.sure_radius (Real_spec.sure_whole a)
          | Second -> z.radius = Real_spec.radius_second a && Stdlib.( = ) z.sure_radius (Real_spec.sure_second a)
          | No_round -> z.radius = Real_spec.radius_none a && Stdlib.( = ) z.sure_radius (Real_spec.sure_none a))} =
  ghost_ (zone_right_def round a z; radius_def round a; sure_def round a)
(* The scales are those of the latitude [y] itself. *)
let (scales_of_latitude @ total) (y : t) (s : {s : scales | scales_right y s}) :
    {u : unit | Real_spec.is_root y s.root && s.east = Real_spec.scale_east y s.root && s.north = Real_spec.scale_north y s.root && Stdlib.( = ) s.sure_scales (Real_spec.sure_north y s.root && Real_spec.sure_east y s.root)} =
  ghost_ (scales_right_def y s)

(* {1 Sure exactly when the bounds agree}  So [sure] is not false without need. [q] is the nearest whole number to [n] / [d], and both
   bounds, [s] / [d] below and above, have to be nearest to it too. *)
let[@def] agree (n : t) (d : t) (s : t) = let q = Real_spec.nearest n d in (2Z * q - 1Z) * d <= 2Z * (n - s) && 2Z * (n + s) < (2Z * q + 1Z) * d
let (clear_exactly @ total) (n : t) (d : {d : t | 0Z < d}) (s : {s : t | 0Z <= s}) : {u : unit | Stdlib.( = ) (Real_spec.clear n d s) (agree n d s)} =
  ghost_ (Real_spec.clear_def n d s; agree_def n d s; Real_spec.nearest_def n d; let q = Real_spec.nearest n d in let e = 2Z * d in
    let one (v : t) : {u : unit | Stdlib.( = ) (v / e = q) (q * e <= v && v < q * e + e)} =
      (let p = v / e in let r = modulo v e in let _ : {u : unit | v = p * e + r && 0Z <= r && r < e} = () in
       if p < q then (let _ : {u : unit | (p + 1Z) * e <= q * e} = () in ()) else if q < p then (let _ : {u : unit | (q + 1Z) * e <= p * e} = () in ()) else ()) in
    one (2Z * n - 2Z * s + d); one (2Z * n + 2Z * s + d))
let (sure_exactly @ total) (a : t) (r : t) :
    {u : unit | let n = Real_spec.first a + Real_spec.second a in let d = Real_spec.unit_of () in let s = Real_spec.slack () in
      Stdlib.( = ) (Real_spec.sure_none a) (agree n d s) && Stdlib.( = ) (Real_spec.sure_whole a) (agree n (1000Z * d) s)
      && Stdlib.( = ) (Real_spec.sure_second a) (agree (Real_spec.second a) (1000Z * d) s && agree (Real_spec.first a + 1000Z * Real_spec.whole_metres a * d) d s)
      && Stdlib.( = ) (Real_spec.sure_area r) (agree (314_159_265_358_979_323_846Z * r * r) 10_000_000_000_000_000_000_000_000_000Z (r * r))
      && Stdlib.( = ) (Real_spec.sure_beyond r a) (not (314_159_265_358_979_323_846Z * r * r < 10_000_000_000_000_000_000_000Z * a && 10_000_000_000_000_000_000_000Z * a < 314_159_265_358_979_323_847Z * r * r))} =
  ghost_ (let d = Real_spec.unit_of () in let s = Real_spec.slack () in Real_spec.unit_of_def (); Real_spec.one_def (); Real_spec.slack_def (); Real_spec.pi20_def (); Real_spec.ten20_def (); let _ : {u : unit | 0Z <= r * r} = () in
    Real_spec.sure_none_def a; Real_spec.sure_whole_def a; Real_spec.sure_second_def a; Real_spec.sure_area_def r; Real_spec.sure_beyond_def r a;
    clear_exactly (Real_spec.first a + Real_spec.second a) d s; clear_exactly (Real_spec.first a + Real_spec.second a) (1000Z * d) s; clear_exactly (Real_spec.second a) (1000Z * d) s;
    clear_exactly (Real_spec.first a + 1000Z * Real_spec.whole_metres a * d) d s; clear_exactly (314_159_265_358_979_323_846Z * r * r) 10_000_000_000_000_000_000_000_000_000Z (r * r))
let (scales_sure_exactly @ total) (y : t) (r : {r : t | 0Z < Real_spec.east_below r && 0Z < Real_spec.north_below y r}) :
    {u : unit | let k = 1_000_000_000Z in let e = Real_spec.east_below r in let n = Real_spec.north_below y r in
      Stdlib.( = ) (Real_spec.sure_east y r) (agree (k * Real_spec.east_above y) (k * e) e) && Stdlib.( = ) (Real_spec.sure_north y r) (agree (k * Real_spec.north_above ()) (k * n) n)} =
  ghost_ (Real_spec.sure_east_def y r; Real_spec.sure_north_def y r; let k = 1_000_000_000Z in let e = Real_spec.east_below r in let n = Real_spec.north_below y r in
    clear_exactly (k * Real_spec.east_above y) (k * e) e; clear_exactly (k * Real_spec.north_above ()) (k * n) n)
