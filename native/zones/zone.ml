(* The code of the zone. *)
open Bigint
open Zone_spec

(* The root of [n], between [low] and [high]. *)
let rec (halve @ total) (n : t) (low : {l : t | 0Z <= l && l * l <= n}) (high : {h : t | low < h && n < h * h}) :
    {r : t | 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z)} =
  if high = low + 1Z then low
  else let middle = (low + high) / 2Z in if middle * middle <= n then halve n middle high else halve n low middle
[@@decreases if low < high then high - low else 0Z]

(* A few steps of Newton lead to the root of a number near 10^72. What they give is tried, and where it is not the root the slow
   way is taken. *)
let[@def] step (n : t) (x : t) = if x <= 0Z then 1Z else (x + n / x) / 2Z
let (root_of @ total) (n : {n : t | 0Z <= n}) : {r : t | 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z)} =
  let r = step n (step n (step n (step n 998_000_000_000_000_000_000_000_000_000_000_000Z))) in
  if 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z) then r
  else begin
    let high = 2_000_000_000_000_000_000_000_000_000_000_000_000Z in
    halve n 0Z (if n < high * high then high else n + 1Z) end

(* [Real_spec.shrink] is never below 0, whatever the cosine is, since the squared eccentricity is below 1. *)
let (shrink_above @ total) (y : t) : {u : unit | 0Z <= Real_spec.shrink y} =
  ghost_ (Real_spec.shrink_def y; Real_spec.one_def (); Real_spec.e_above_def (); Real_spec.e_below_def (); Real_spec.flat_def ();
    let c = Real_spec.cosine (Real_spec.angle y) in let q = c * c / Real_spec.one () in
    let _ : {u : unit | 0Z <= c * c} = () in let _ : {u : unit | 0Z <= q} = () in
    let v = Real_spec.e_above () * (Real_spec.one () - q) in let _ : {u : unit | v <= Real_spec.one () * Real_spec.e_below ()} = () in ())

(* What is needed more than once is worked out once: the cosine and [shrink] here, the logarithm and the weight below. *)
let (scales @ total) (y : t) : {s : scales | scales_right y s} =
  let cosine = Real_spec.cosine (Real_spec.angle y) in
  let one = Real_spec.one () in
  let shrink = one - Real_spec.e_above () * (one - cosine * cosine / one) / Real_spec.e_below () in
  ghost_ (shrink_above y; Real_spec.shrink_def y; Real_spec.one_def ());
  let root = root_of (shrink * one) in
  let billion = 1_000_000_000Z in
  let east_n = Real_spec.pi20 () * Real_spec.axis () * cosine in let east_d = Real_spec.east_below root in
  let north_n = Real_spec.north_above () in let north_d = 180Z * Real_spec.ten20 () * Real_spec.e_below () * shrink * root in
  let s = { east = Real_spec.nearest (billion * east_n) (billion * east_d); north = Real_spec.nearest (billion * north_n) (billion * north_d); root;
            sure_scales = Real_spec.clear (billion * east_n) (billion * east_d) east_d && Real_spec.clear (billion * north_n) (billion * north_d) north_d } in
  ghost_ (Real_spec.is_root_def y root; Real_spec.scale_east_def y root; Real_spec.scale_north_def y root; Real_spec.sure_east_def y root; Real_spec.sure_north_def y root;
    Real_spec.east_above_def y; Real_spec.north_below_def y root; scales_right_def y s);
  s

let (zone @ total) (round : round) (a : t) : {z : zone | zone_right round a z} =
  let log = Real_spec.log a in let weight = Real_spec.weight a in let one = Real_spec.one () in
  let first = 10Z * (one - weight) * (12_684Z * log + 38_357Z * one) in
  let second = 10Z * weight * (14_000Z * log + 50_000Z * one) in
  let u = Real_spec.unit_of () in let slack = Real_spec.slack () in
  ghost_ (Real_spec.first_def a; Real_spec.second_def a; radius_def round a; sure_def round a;
    Real_spec.radius_none_def a; Real_spec.sure_none_def a; Real_spec.radius_second_def a; Real_spec.sure_second_def a; Real_spec.whole_metres_def a; Real_spec.radius_whole_def a; Real_spec.sure_whole_def a);
  let finish (r : {r : t | r = radius round a}) (sure_radius : {b : bool | Stdlib.( = ) b (sure round a)}) : {z : zone | zone_right round a z} =
    let z = { radius = r; sure_radius; zone_area = Real_spec.zone_area r; beyond = Real_spec.is_beyond r a; sure_area = Real_spec.sure_area r && Real_spec.sure_beyond r a } in
    ghost_ (zone_right_def round a z); z in
  match round with
  | No_round -> finish (Real_spec.nearest (first + second) u) (Real_spec.clear (first + second) u slack)
  | Second ->
    let metres = Real_spec.nearest second (1000Z * u) in let sum = first + 1000Z * metres * u in
    finish (Real_spec.nearest sum u) (Real_spec.clear second (1000Z * u) slack && Real_spec.clear sum u slack)
  | Whole -> finish (1000Z * Real_spec.nearest (first + second) (1000Z * u)) (Real_spec.clear (first + second) (1000Z * u) slack)
