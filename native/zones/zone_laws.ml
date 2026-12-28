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
