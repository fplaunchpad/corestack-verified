(* Section 2 of rule_9.md: the exact values of one image, and which questions are refused. Definition, and also the code. The bits, the lines, the limits and the
   index are those of native/image_values. Nothing is rounded here. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec

(* {1 The value of one image} *)

let[@def] rec two_to (e : t) : t = if e <= 0Z then 1Z else 2Z * two_to (e - 1Z)
[@@decreases if e <= 0Z then 0Z else e]
let[@def] rec sensor_at (k : t) (l : sensor list) : sensor option = match l with [] -> None | s :: r -> if k = 1Z then Some s else sensor_at (k - 1Z) r
(* Each quality number with its mask. No bit of the mask may be there. *)
let[@def] rec tests_of (masks : t list) (qualities : t option list) : test list = match masks, qualities with mask :: m, quality :: r -> { quality; mask; allowed = [ 0Z ] } :: tests_of m r | _ -> []
(* A decimal is its whole number with one more line in front, which divides by the power of 2. *)
let[@def] band_of (s : stored) (lines : line list) (limits : limits option) : band = { x = s.n; lines = { back = false; m = 1Z; c = 0Z; d = two_to s.e } :: lines; limits }
let[@def] value_in (clear : bool) (v : band) : Frac_spec.frac option =
  if not clear then None else (match Pixel_spec.value_of v with Pixel_spec.Got y -> Some { Frac_spec.top = y.Pixel_spec.top; low = y.Pixel_spec.low } | Pixel_spec.Lost _ -> None)

let[@def] fraction (v : Frac_spec.frac) : Pixel_spec.fraction = { Pixel_spec.top = v.Frac_spec.top; low = v.Frac_spec.low }
(* (p - q) / (p + q) with the lower number above 0, for p + q that is not 0. *)
let[@def] index_value (p : Frac_spec.frac) (q : Frac_spec.frac) : Frac_spec.frac =
  let top = Pixel_spec.apart (fraction p) (fraction q) in let low = Pixel_spec.together (fraction p) (fraction q) in
  if low < 0Z then { Frac_spec.top = 0Z - top; low = 0Z - low } else { Frac_spec.top = top; low }
let[@def] is_nought (p : Frac_spec.frac) (q : Frac_spec.frac) : bool = Pixel_spec.together (fraction p) (fraction q) = 0Z
let[@def] has_negative (p : Frac_spec.frac) (q : Frac_spec.frac) : bool = p.Frac_spec.top < 0Z || q.Frac_spec.top < 0Z
let[@def] index_in (strict : bool) (zeroed : bool) (p : Frac_spec.frac option) (q : Frac_spec.frac option) : Frac_spec.frac option =
  match p, q with
  | Some p, Some q -> if strict && has_negative p q then None else if is_nought p q then (if zeroed then Some (Frac_spec.whole 0Z) else None) else Some (index_value p q)
  | _ -> None

type seen = { at : t; p_is : Frac_spec.frac option; q_is : Frac_spec.frac option; index_is : Frac_spec.frac option }
let[@def] seen_in (c : chain) (s : shot) : seen =
  match sensor_at s.made_by c.sensors with
  | None -> { at = s.time; p_is = None; q_is = None; index_is = None }
  | Some k ->
    let clear = Pixel_spec.clear_reason (tests_of k.masks s.qualities) = 0Z in let p = value_in clear (band_of s.stored_p k.for_p k.range) in let q = value_in clear (band_of s.stored_q k.for_q k.range) in
    { at = s.time; p_is = p; q_is = q; index_is = index_in c.strict c.zeroed p q }
let[@def] rec all_seen (c : chain) (l : shot list) : seen list = match l with [] -> [] | s :: r -> seen_in c s :: all_seen c r

(* {1 Which questions are refused}  An image of a sensor has as many quality numbers as the sensor has masks: else it is no question. *)

let[@def] rec is_even (c : chain) (l : shot list) : bool =
  match l with [] -> true | s :: r -> (match sensor_at s.made_by c.sensors with Some k -> many_values s.qualities = many_numbers k.masks | None -> true) && is_even c r
let[@def] sensor_sized (s : sensor) : bool = many_numbers s.masks <= 4Z && many_lines s.for_p <= 3Z && many_lines s.for_q <= 3Z
let[@def] rec sensors_sized (l : sensor list) : bool = match l with [] -> true | s :: r -> sensor_sized s && sensors_sized r
let[@def] sensor_in (s : sensor) : bool = Pixel_spec.numbers_in s.masks && Pixel_spec.lines_in s.for_p && Pixel_spec.lines_in s.for_q && Pixel_spec.limits_in s.range
let[@def] rec sensors_in (l : sensor list) : bool = match l with [] -> true | s :: r -> sensor_in s && sensors_in r
let[@def] rec all_named (n : t) (l : shot list) : bool = match l with [] -> true | s :: r -> Pixel_spec.in_ 1Z s.made_by n && all_named n r
let[@def] rec times_in (l : shot list) : bool = match l with [] -> true | s :: r -> Pixel_spec.in_ 0Z s.time 10_000_000_000_000Z && times_in r
let[@def] rec numbers_there (l : t option list) : bool = match l with [] -> true | v :: r -> Pixel_spec.in_or_missing 0Z v 65_535Z && numbers_there r
let[@def] rec qualities_in (l : shot list) : bool = match l with [] -> true | s :: r -> numbers_there s.qualities && qualities_in r
let[@def] stored_in (s : stored) : bool = Pixel_spec.in_or_missing (-10_000_000_000_000_000Z) s.n 10_000_000_000_000_000Z && Pixel_spec.in_ 0Z s.e 149Z
let[@def] rec values_in (l : shot list) : bool = match l with [] -> true | s :: r -> stored_in s.stored_p && stored_in s.stored_q && values_in r
(* 13 Size, 14 Sensor, 15 Time, 16 Quality, 17 Value and 18 Scale, the first that holds, and 0 for none. *)
let[@def] refusal (c : chain) : t =
  let n = many_sensors c.sensors in
  if not (Pixel_spec.in_ 1Z n 8Z && many_shots c.shots <= 10_000Z && sensors_sized c.sensors) then 13Z
  else if not (sensors_in c.sensors && all_named n c.shots) then 14Z else if not (times_in c.shots) then 15Z else if not (qualities_in c.shots) then 16Z
  else if not (values_in c.shots) then 17Z else if not (Pixel_spec.scale_in c.scale) then 18Z else 0Z
