(* The zone of influence, sections 2, 6 and 7 of the rule. Definition. The numbers come from real_spec.ml. *)
open Bigint

type round = No_round | Second | Whole

(* A latitude in billionths of a degree with the millimetres in a degree there. [root] is the whole part of the root of
   [Real_spec.shrink], which there is one of. *)
type scales = { east : t; north : t; root : t; sure_scales : bool }
let[@def] scales_right (y : t) (s : scales) =
  Real_spec.is_root y s.root && s.east = Real_spec.scale_east y s.root && s.north = Real_spec.scale_north y s.root
  && Stdlib.( = ) s.sure_scales (Real_spec.sure_east y s.root && Real_spec.sure_north y s.root)

(* Millimetres, and square centimetres for [a]. *)
let[@def] radius (round : round) (a : t) = match round with No_round -> Real_spec.radius_none a | Second -> Real_spec.radius_second a | Whole -> Real_spec.radius_whole a
let[@def] sure (round : round) (a : t) = match round with No_round -> Real_spec.sure_none a | Second -> Real_spec.sure_second a | Whole -> Real_spec.sure_whole a

(* The area is in hundredths of a hectare. *)
type zone = { radius : t; sure_radius : bool; zone_area : t; beyond : bool; sure_area : bool }
let[@def] zone_right (round : round) (a : t) (z : zone) =
  z.radius = radius round a && Stdlib.( = ) z.sure_radius (sure round a) && z.zone_area = Real_spec.zone_area z.radius
  && Stdlib.( = ) z.beyond (Real_spec.is_beyond z.radius a) && Stdlib.( = ) z.sure_area (Real_spec.sure_area z.radius && Real_spec.sure_beyond z.radius a)

(* The point [px], [py] over [u] is in the zone of [r] millimetres around the centre [x], [y] in billionths of a degree. All is
   multiplied by u 10^9, and nothing is rounded. *)
let[@def] in_zone (s : scales) (x : t) (y : t) (r : t) (u : t) (px : t) (py : t) =
  let right = (1_000_000_000Z * px - x * u) * s.east in
  let up = (1_000_000_000Z * py - y * u) * s.north in
  let far = r * 1_000_000_000Z * u in
  0Z <= r && right * right + up * up <= far * far
