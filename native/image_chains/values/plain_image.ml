(* Section 2 of rule_9.md a second time: the values of an image and what is outside its range. Of the definition only the types of the question are used. A value is
   one quotient here, put together from the slope, the shift and the base that native/image_values gives to a list of lines. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Chain_spec

(* {1 The quality} *)

let[@def] rec same_number (l : t option list) (m : t list) : bool = match l, m with [], [] -> true | _ :: l, _ :: m -> same_number l m | _ -> false
let[@def] rec sensor_of (l : sensor list) (k : t) : sensor option = match l with [] -> None | s :: r -> if k = 1Z then Some s else if k < 1Z then None else sensor_of r (k - 1Z)
(* A quality number is missing, or some bit of the last 16 is in it and in its mask. *)
let[@def] rec is_dim (l : t option list) (m : t list) : bool =
  match l, m with v :: l, mask :: m -> (match v with None -> true | Some v -> not (Plain_values.bits_of_both v mask 0Z 16Z)) || is_dim l m | _ -> false

(* {1 The values of the bands}  N / 2^e becomes (slope N + shift 2^e) / (base 2^e). *)

let[@def] rec power_of_2 (e : t) : t = if e <= 0Z then 1Z else power_of_2 (e - 1Z) + power_of_2 (e - 1Z)
[@@decreases if e <= 0Z then 0Z else e]
let[@def] over (n : t) (e : t) (l : line list) : t = Plain_values.slope l * n + Plain_values.shift l * power_of_2 e
let[@def] beneath (e : t) (l : line list) : t = Plain_values.base l * power_of_2 e
let[@def] is_beyond (top : t) (low : t) (r : limits option) : bool = match r with None -> false | Some r -> top * r.below_by < r.lo * low || r.hi * low < top * r.below_by
let[@def] known (s : stored) (l : line list) (r : limits option) : Frac_spec.frac option =
  match s.n with None -> None | Some n -> let top = over n s.e l in let low = beneath s.e l in if is_beyond top low r then None else Some { Frac_spec.top; low }
(* The value of the first band of an image, or of the [second]. *)
let[@def] band_value (c : chain) (second : bool) (s : shot) : Frac_spec.frac option =
  match sensor_of c.sensors s.made_by with
  | None -> None
  | Some k -> if is_dim s.qualities k.masks then None else if second then known s.stored_q k.for_q k.range else known s.stored_p k.for_p k.range
(* For P / Q and R / S it is (P S - R Q) / (P S + R Q), with the sign in the upper number. *)
let[@def] quotient (p : Frac_spec.frac) (q : Frac_spec.frac) : Frac_spec.frac =
  let u = p.Frac_spec.top * q.Frac_spec.low in let v = q.Frac_spec.top * p.Frac_spec.low in if u + v < 0Z then { Frac_spec.top = v - u; low = 0Z - (u + v) } else { Frac_spec.top = u - v; low = u + v }
let[@def] add_up_to_0 (p : Frac_spec.frac) (q : Frac_spec.frac) : bool = p.Frac_spec.top * q.Frac_spec.low + q.Frac_spec.top * p.Frac_spec.low = 0Z
let[@def] below_0 (p : Frac_spec.frac) (q : Frac_spec.frac) : bool = p.Frac_spec.top < 0Z || q.Frac_spec.top < 0Z
let[@def] own_index (c : chain) (s : shot) : Frac_spec.frac option =
  match band_value c false s, band_value c true s with
  | Some p, Some q -> if c.strict && below_0 p q then None else if not (add_up_to_0 p q) then Some (quotient p q) else if c.zeroed then Some { Frac_spec.top = 0Z; low = 1Z } else None
  | _ -> None

(* {1 What is wrong} *)

let[@def] rec uneven (c : chain) (l : shot list) : bool =
  match l with [] -> false | s :: r -> uneven c r || (match sensor_of c.sensors s.made_by with None -> false | Some k -> not (same_number s.qualities k.masks))
let[@def] rec long_sensor (l : sensor list) : bool = match l with [] -> false | s :: r -> long_sensor r || 5Z <= many_numbers s.masks || 4Z <= many_lines s.for_p || 4Z <= many_lines s.for_q
let[@def] rec odd_sensor (l : sensor list) : bool =
  match l with [] -> false | s :: r -> odd_sensor r || Plain_values.some_off s.masks || Plain_values.bad_line s.for_p || Plain_values.bad_line s.for_q || Plain_values.bad_limits s.range
let[@def] rec nameless (n : t) (l : shot list) : bool = match l with [] -> false | s :: r -> nameless n r || outside 1Z s.made_by n
let[@def] rec odd_time (l : shot list) : bool = match l with [] -> false | s :: r -> odd_time r || outside 0Z s.time 10_000_000_000_000Z
let[@def] known_outside (low : t) (v : t option) (high : t) : bool = match v with None -> false | Some v -> outside low v high
let[@def] rec odd_number (l : t option list) : bool = match l with [] -> false | v :: r -> odd_number r || known_outside 0Z v 65_535Z
let[@def] rec odd_quality (l : shot list) : bool = match l with [] -> false | s :: r -> odd_quality r || odd_number s.qualities
let[@def] odd_stored (s : stored) : bool = known_outside (-10_000_000_000_000_000Z) s.n 10_000_000_000_000_000Z || outside 0Z s.e 149Z
let[@def] rec odd_value (l : shot list) : bool = match l with [] -> false | s :: r -> odd_value r || odd_stored s.stored_p || odd_stored s.stored_q
(* The refusals behind those of the windows, in the order of the rule: 13 Size, 14 Sensor, 15 Time, 16 Quality, 17 Value and 18 Scale. *)
let[@def] image_checks (c : chain) : check list =
  let n = many_sensors c.sensors in
  [ { code = 13Z; holds_ = outside 1Z n 8Z || 10_001Z <= many_shots c.shots || long_sensor c.sensors }; { code = 14Z; holds_ = odd_sensor c.sensors || nameless n c.shots };
    { code = 15Z; holds_ = odd_time c.shots }; { code = 16Z; holds_ = odd_quality c.shots }; { code = 17Z; holds_ = odd_value c.shots }; { code = 18Z; holds_ = Plain_values.bad_scale c.scale } ]
