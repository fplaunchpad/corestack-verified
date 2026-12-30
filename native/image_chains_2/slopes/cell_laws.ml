(* What a reader expects of the section, proved of the definition. *)
open Bigint
open Slope_spec
open Plain

(* {1 The slope} *)

(* At the latitudes with a fraction it is always decided. *)
let (exact_there @ total) (latitude : {l : t | Cosine_spec.fourths l <> 0Z}) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) : {u : unit | Cosine_spec.decided latitude x y per degree top under <> 2Z} =
  Cosine_spec.decided_def latitude x y per degree top under; Cosine_spec.low_part_def latitude; Cosine_spec.high_part_def latitude
let (these_four @ total) (latitude : t) :
    {u : unit | (Cosine_spec.fourths latitude = 0Z) === not (latitude = 0Z || latitude = 30_000_000_000Z || latitude = -30_000_000_000Z || latitude = 45_000_000_000Z || latitude = -45_000_000_000Z || latitude = 60_000_000_000Z || latitude = -60_000_000_000Z)} =
  Cosine_spec.fourths_def latitude;
  let (root @ total) (r : {r : t | 0Z < r}) : {u : unit | (latitude * latitude = r * r) === (latitude = r || latitude = 0Z - r)} =
    let _ : {u : unit | (latitude - r) * (latitude + r) = latitude * latitude - r * r} = () in () in
  root 30_000_000_000Z; root 45_000_000_000Z; root 60_000_000_000Z
(* The height of the cell itself matters only by being there. *)
let (own_alone @ total) (c : site) (v : t) (w : t) : {u : unit | steep_of { c with own = Some v } === steep_of { c with own = Some w }} = steep_of_def { c with own = Some v }; steep_of_def { c with own = Some w }
(* It does not matter which way is up, or left, or on which side of the equator the cell is. *)
let (same_parts @ total) (f : t) : {u : unit | let g = 0Z - f in Cosine_spec.whole f = Cosine_spec.whole g && Cosine_spec.low_part f = Cosine_spec.low_part g && Cosine_spec.high_part f = Cosine_spec.high_part g} =
  let g = 0Z - f in let _ : {u : unit | f * f = g * g && (f = 0Z) === (g = 0Z)} = () in Cosine_spec.fourths_def f; Cosine_spec.fourths_def g; Cosine_spec.whole_def f; Cosine_spec.whole_def g; Cosine_spec.turn_squared_def f; Cosine_spec.turn_squared_def g;
  Cosine_spec.low_part_def f; Cosine_spec.low_part_def g; Cosine_spec.high_part_def f; Cosine_spec.high_part_def g
let (same_reach @ total) (part : t) (all : t) (x : t) (x' : {x' : t | x' = x || x' = 0Z - x}) (y : t) (y' : {y' : t | y' = y || y' = 0Z - y}) (per : t) (degree : t) (top : t) (under : t) :
    {u : unit | Cosine_spec.reaches part all x y per degree top under === Cosine_spec.reaches part all x' y' per degree top under} =
  let _ : {u : unit | x * x = x' * x' && y * y = y' * y'} = () in
  Cosine_spec.reaches_def part all x y per degree top under; Cosine_spec.reaches_def part all x' y' per degree top under; Cosine_spec.room_def y per degree top under; Cosine_spec.room_def y' per degree top under; Cosine_spec.across_def x per under; Cosine_spec.across_def x' per under
let (all_mirrored @ total) (f : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) :
    {u : unit | let d = Cosine_spec.decided f x y per degree top under in Cosine_spec.decided (0Z - f) x y per degree top under = d && Cosine_spec.decided f (0Z - x) y per degree top under = d && Cosine_spec.decided f x (0Z - y) per degree top under = d} =
  same_parts f; let w = Cosine_spec.whole f in let i = Cosine_spec.low_part f in let j = Cosine_spec.high_part f in
  Cosine_spec.decided_def f x y per degree top under; Cosine_spec.decided_def (0Z - f) x y per degree top under; Cosine_spec.decided_def f (0Z - x) y per degree top under; Cosine_spec.decided_def f x (0Z - y) per degree top under;
  same_reach i w x (0Z - x) y y per degree top under; same_reach j w x (0Z - x) y y per degree top under; same_reach i w x x y (0Z - y) per degree top under; same_reach j w x x y (0Z - y) per degree top under

(* {1 The label} *)

(* What the three steps come to, for a slope that is steep, that is not, or that is missing. *)
let[@def] below (green : t option) (limit : t) : bool = match green with Some g -> g < limit | None -> false
let[@def] table (start : t option) (steep : bool) (green : t option) : t option =
  match start with
  | Some v -> if v = 6Z || (v = 5Z && steep) then Some (if below green 300_000Z then 7Z else 6Z) else if v = 5Z then Some (if below green 150_000Z then 7Z else 5Z) else start
  | None -> None
let (steps_come_to @ total) (start : t option) (steep : t option) (green : t option) :
    {u : unit | match Step_spec.steps_answer start [ steep; green ] (the_steps ()) with label :: _ -> label === table start (match steep with Some v -> v = 1Z | None -> false) green | [] -> false} =
  let f = [ steep; green ] in let st = (match steep with Some v -> v = 1Z | None -> false) in Step_spec.steps_answer_def start f (the_steps ()); the_steps_def (); table_def start st green; below_def green 300_000Z; below_def green 150_000Z;
  let r = Step_spec.steps_answer start f (the_steps ()) in Slope_laws.three_told start steep green; Plain_slope.three_say_def start steep green r;
  match r with
  | [ label; _; s1; d1; s2; d2; s3; d3 ] ->
    let after1 = if Plain_slope.moved s1 then Some 6Z else start in let after2 = if Plain_slope.moved s2 then Some 7Z else after1 in
    let after3 = if Plain_slope.moved s3 then Some 7Z else after2 in
    let (one @ total) (label : t option) (from : t) (seen : t option) (sign : {s : t | s = 0Z || s = 4Z}) (bound : t) (new_ : t) (s : t option) (d : {d : t option | Plain_slope.step_right label (Plain_slope.turn label from seen sign bound new_) s d}) :
        {u : unit | Plain_slope.moved s === (label === Some from && (match seen with Some v -> if sign = 0Z then v < bound else v = bound | None -> false))} =
      let x = Plain_slope.turn label from seen sign bound new_ in Plain_slope.turn_def label from seen sign bound new_; Plain_slope.step_right_def label x s d; Plain_slope.moved_def s; Row_plain.is_value_def s 2Z; Row_plain.is_value_def label from; Row_plain.is_gone_def label;
      match s with
      | Some state -> Step_plain.state_right_def label x state; (match seen with Some v -> Step_plain.agrees_def sign v bound; flag_def (Step_plain.agrees sign v bound) | None -> ())
      | None -> () in
    one start 5Z steep 4Z 1Z 6Z s1 d1; one after1 5Z green 0Z 150_000Z 7Z s2 d2; one after2 6Z green 0Z 300_000Z 7Z s3 d3;
    Row_plain.is_same_def label after3; (match after3 with Some v -> Row_plain.is_value_def label v | None -> Row_plain.is_gone_def label)
  | _ -> ()
(* What goes into the numbers of cosine_spec.ml for a question that is not refused meets the premises of the theorems of lean, and [steep] is what comes out. *)
let (for_lean @ total) (c : {c : site | cell_refusal c = 0Z}) :
    {u : unit | -60_000_000_000Z <= c.latitude && c.latitude <= 60_000_000_000Z && 1Z <= c.per && 1Z <= c.degree && 1Z <= c.top && 1Z <= c.under
      && (match c.own, c.west, c.east, c.south, c.north with
          | Some _, Some west, Some east, Some south, Some north ->
            let d = Cosine_spec.decided c.latitude (east - west) (north - south) c.per c.degree c.top c.under in let s = steep_of c in if d = 2Z then s.steep_is === None && s.why = 5Z else (d = 0Z || d = 1Z) && s.steep_is === Some d && s.why = 0Z
          | _ -> let s = steep_of c in s.steep_is === None && s.why = 0Z)} =
  cell_refusal_def c; steep_of_def c; Window_spec.from_to_def (-60_000_000_000Z) c.latitude 60_000_000_000Z; Window_spec.from_to_def 1Z c.per 1_000_000Z; Window_spec.from_to_def 1Z c.degree 112_000_000Z;
  Window_spec.from_to_def 1Z c.top 1_000_000_000Z; Window_spec.from_to_def 1Z c.under 1_000_000_000Z;
  match c.west, c.east, c.south, c.north with
  | Some west, Some east, Some south, Some north -> Cosine_spec.decided_def c.latitude (east - west) (north - south) c.per c.degree c.top c.under
  | _ -> ()
