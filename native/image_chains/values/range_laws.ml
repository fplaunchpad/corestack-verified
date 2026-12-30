(* The refusals are the same in both statements, and what holds of a question that is not refused. *)
open Bigint
open Word_spec
open Asked_spec
open Plain
open Common_plain
open Chain_spec
open Image_spec
open Plain_image

let (there @ total) (low : t) (v : t) (high : t) : {u : unit | Pixel_spec.in_ low v high === not (outside low v high)} = Pixel_spec.in__def low v high; outside_def low v high
let (there_or_not @ total) (low : t) (v : t option) (high : t) : {u : unit | Pixel_spec.in_or_missing low v high === not (known_outside low v high)} =
  Pixel_spec.in_or_missing_def low v high; known_outside_def low v high; match v with None -> () | Some v -> there low v high
let rec (none_there @ total) (l : sensor list) (k : {k : t | k < 1Z}) : {u : unit | sensor_at k l === None} = sensor_at_def k l; match l with [] -> () | _ :: r -> none_there r (k - 1Z)
let rec (sensor_same @ total) (l : sensor list) (k : t) : {u : unit | sensor_at k l === sensor_of l k} =
  sensor_at_def k l; sensor_of_def l k; match l with [] -> () | _ :: r -> if k < 1Z then none_there r (k - 1Z) else sensor_same r (k - 1Z)
let rec (lengths_same @ total) (l : t option list) (m : t list) : {u : unit | same_number l m === (many_values l = many_numbers m)} =
  same_number_def l m; many_values_def l; many_numbers_def m;
  match l, m with [], [] -> () | _ :: l, _ :: m -> lengths_same l m | [], _ :: m -> Reading_laws.numbers_up m | _ :: l, [] -> Format_laws.values_up l
let rec (even_is @ total) (c : chain) (l : shot list) : {u : unit | is_even c l === not (uneven c l)} =
  is_even_def c l; uneven_def c l; match l with [] -> () | s :: r -> even_is c r; sensor_same c.sensors s.made_by; (match sensor_of c.sensors s.made_by with None -> () | Some k -> lengths_same s.qualities k.masks)
let rec (sensors_are @ total) (l : sensor list) : {u : unit | sensors_sized l === not (long_sensor l) && sensors_in l === not (odd_sensor l)} =
  sensors_sized_def l; long_sensor_def l; sensors_in_def l; odd_sensor_def l;
  match l with [] -> () | s :: r -> sensors_are r; sensor_sized_def s; sensor_in_def s; Answer_laws.numbers_are s.masks; Answer_laws.lines_are s.for_p; Answer_laws.lines_are s.for_q; Answer_laws.limits_are s.range
let rec (named_are @ total) (n : t) (l : shot list) : {u : unit | all_named n l === not (nameless n l)} = all_named_def n l; nameless_def n l; match l with [] -> () | s :: r -> named_are n r; there 1Z s.made_by n
let rec (numbers_are @ total) (l : t option list) : {u : unit | numbers_there l === not (odd_number l)} = numbers_there_def l; odd_number_def l; match l with [] -> () | v :: r -> numbers_are r; there_or_not 0Z v 65_535Z
let (stored_is @ total) (s : stored) : {u : unit | stored_in s === not (odd_stored s)} = stored_in_def s; odd_stored_def s; there_or_not (-10_000_000_000_000_000Z) s.n 10_000_000_000_000_000Z; there 0Z s.e 149Z
let rec (shots_are @ total) (l : shot list) : {u : unit | times_in l === not (odd_time l) && qualities_in l === not (odd_quality l) && values_in l === not (odd_value l)} =
  times_in_def l; odd_time_def l; qualities_in_def l; odd_quality_def l; values_in_def l; odd_value_def l;
  match l with [] -> () | s :: r -> shots_are r; there 0Z s.time 10_000_000_000_000Z; numbers_are s.qualities; stored_is s.stored_p; stored_is s.stored_q
let (scale_is @ total) (s : scale) : {u : unit | Pixel_spec.scale_in s === not (Plain_values.bad_scale s)} =
  Pixel_spec.scale_in_def s; Plain_values.bad_scale_def s; Answer_laws.is_there 1Z s.a 1_000_000_000Z; Answer_laws.is_there 1Z s.b 1_000_000_000Z
let (refusal_is @ total) (c : chain) : {u : unit | refusal c = first_reason (image_checks c)} =
  refusal_def c; image_checks_def c; let n = many_sensors c.sensors in there 1Z n 8Z; sensors_are c.sensors; named_are n c.shots; shots_are c.shots; scale_is c.scale;
  let l1 = image_checks c in first_reason_def l1; match l1 with
  | _ :: l2 -> first_reason_def l2; (match l2 with
    | _ :: l3 -> first_reason_def l3; (match l3 with
      | _ :: l4 -> first_reason_def l4; (match l4 with _ :: l5 -> first_reason_def l5; (match l5 with _ :: l6 -> first_reason_def l6; (match l6 with _ :: l7 -> first_reason_def l7 | [] -> ()) | [] -> ()) | [] -> ())
      | [] -> ()) | [] -> ()) | [] -> ()
