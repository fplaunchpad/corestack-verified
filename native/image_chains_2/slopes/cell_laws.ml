(* What a reader expects of the section, proved of the definition. *)
open Bigint
open Slope_spec
open Plain

(* {1 The slope} *)

(* The centre of a cell is never at 0, 30, 45 or 60 degrees north or south, where the cosine has a square that is a fraction: [from_equator] is odd, and each of these times
   [per_half] is even. *)
let (never_there @ total) (c : site) (v : {v : t | v = 0Z || v = 30Z || v = -30Z || v = 45Z || v = -45Z || v = 60Z || v = -60Z}) : {u : unit | from_equator c <> v * per_half c} =
  from_equator_def c; per_half_def c; let k = v * c.per in let j = c.per * c.edge in let _ : {u : unit | v * (2Z * c.per) = 2Z * k && 2Z * c.per * c.edge = 2Z * j} = () in ()
(* The height of the cell itself matters only by being there. *)
let (own_alone @ total) (c : site) (v : t) (w : t) : {u : unit | steep_of { c with own = Some v } === steep_of { c with own = Some w }} =
  let a = { c with own = Some v } in let b = { c with own = Some w } in steep_of_def a; steep_of_def b; from_equator_def a; from_equator_def b; per_half_def a; per_half_def b
(* It does not matter which way is up, or left, or on which side of the equator the cell is. *)
let (same_parts @ total) (n : t) (m : t) : {u : unit | let k = 0Z - n in Cosine_spec.low_part n m = Cosine_spec.low_part k m && Cosine_spec.high_part n m = Cosine_spec.high_part k m} =
  let k = 0Z - n in let _ : {u : unit | n * n = k * k} = () in Cosine_spec.turn_squared_def n m; Cosine_spec.turn_squared_def k m; Cosine_spec.low_part_def n m; Cosine_spec.low_part_def k m; Cosine_spec.high_part_def n m; Cosine_spec.high_part_def k m
let (same_reach @ total) (part : t) (all : t) (x : t) (x' : {x' : t | x' = x || x' = 0Z - x}) (y : t) (y' : {y' : t | y' = y || y' = 0Z - y}) (per : t) (degree : t) (top : t) (under : t) :
    {u : unit | Cosine_spec.reaches part all x y per degree top under === Cosine_spec.reaches part all x' y' per degree top under} =
  let _ : {u : unit | x * x = x' * x' && y * y = y' * y'} = () in
  Cosine_spec.reaches_def part all x y per degree top under; Cosine_spec.reaches_def part all x' y' per degree top under; Cosine_spec.room_def y per degree top under; Cosine_spec.room_def y' per degree top under; Cosine_spec.across_def x per under; Cosine_spec.across_def x' per under
let (all_mirrored @ total) (n : t) (m : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) :
    {u : unit | let d = Cosine_spec.decided n m x y per degree top under in Cosine_spec.decided (0Z - n) m x y per degree top under = d && Cosine_spec.decided n m (0Z - x) y per degree top under = d && Cosine_spec.decided n m x (0Z - y) per degree top under = d} =
  same_parts n m; let w = Cosine_spec.whole () in let i = Cosine_spec.low_part n m in let j = Cosine_spec.high_part n m in
  Cosine_spec.decided_def n m x y per degree top under; Cosine_spec.decided_def (0Z - n) m x y per degree top under; Cosine_spec.decided_def n m (0Z - x) y per degree top under; Cosine_spec.decided_def n m x (0Z - y) per degree top under;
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
(* The label and its reason, for any slope: with one that is not decided it is what a steep cell and a flat one both come to. When they differ it is missing with the reason 5. *)
let[@def] told (s : steep) (start : t option) (green : t option) : (t option * t) =
  let one = table start true green in let other = table start false green in if s.why = 5Z then (if differ one other then (None, 5Z) else (one, 0Z)) else (table start (match s.steep_is with Some v -> v = 1Z | None -> false) green, 0Z)
let (label_is @ total) (s : steep) (start : t option) (green : t option) : {u : unit | match label_told s start green with label :: why :: _ -> let (a, b) = told s start green in label === a && why === Some b | _ -> false} =
  label_told_def s start green; told_def s start green; followed_def start s.steep_is green; followed_def start (Some 1Z) green; followed_def start (Some 0Z) green; steps_come_to start s.steep_is green; steps_come_to start (Some 1Z) green; steps_come_to start (Some 0Z) green;
  let one = table start true green in let other = table start false green in same_or_none_def one other; differ_def one other
(* The two indices of the images are the same for any slope and any start. *)
let (images_alone @ total) (s : steep) (s' : steep) (start : t option) (start' : t option) (y : t) (zone : t) (cloud : t) (l : Image_spec.scene list) :
    {u : unit | match label_answer s start y zone cloud l, label_answer s' start' y zone cloud l with _ :: _ :: _ :: wet :: green :: _, _ :: _ :: _ :: wet' :: green' :: _ -> wet === wet' && green === green' | _ -> false} =
  label_answer_def s start y zone cloud l; label_answer_def s' start' y zone cloud l
(* What else is said of the steps of a slope that is not decided: a figure that a steep cell and a flat one both have, and else M. For the figure number [i] behind the label, counted from 0. *)
let[@def] rec figure_no (i : t) (l : t option list) : t option = match l with [] -> None | v :: r -> if i <= 0Z then v else figure_no (i - 1Z) r
let rec (agrees_at @ total) (i : {i : t | 0Z <= i}) (l : t option list) (m : t option list) : {u : unit | figure_no i (what_agrees l m) === (if figure_no i l === figure_no i m then figure_no i l else None)} =
  what_agrees_def l m; let w = what_agrees l m in figure_no_def i w; figure_no_def i l; figure_no_def i m; match l, m with a :: r, b :: s -> same_or_none_def a b; if i = 0Z then () else agrees_at (i - 1Z) r s | _ -> ()
(* What goes into the numbers of cosine_spec.ml for a question that is not refused meets the premises of the theorems of lean, and [steep] is what comes out. *)
let (for_lean @ total) (c : {c : site | cell_refusal c = 0Z}) :
    {u : unit | 1Z <= per_half c && -60Z * per_half c <= from_equator c && from_equator c <= 60Z * per_half c && 1Z <= c.per && 1Z <= c.degree && 1Z <= c.top && 1Z <= c.under
      && (match c.own, c.west, c.east, c.south, c.north with
          | Some _, Some west, Some east, Some south, Some north ->
            let d = Cosine_spec.decided (from_equator c) (per_half c) (east - west) (north - south) c.per c.degree c.top c.under in let s = steep_of c in if d = 2Z then s.steep_is === None && s.why = 5Z else (d = 0Z || d = 1Z) && s.steep_is === Some d && s.why = 0Z
          | _ -> let s = steep_of c in s.steep_is === None && s.why = 1Z)} =
  cell_refusal_def c; steep_of_def c; from_equator_def c; per_half_def c; Window_spec.from_to_def (-59Z) c.edge 60Z; Window_spec.from_to_def 0Z c.row ((c.edge + 60Z) * c.per - 1Z);
  let j = c.per * c.edge in let _ : {u : unit | (c.edge + 60Z) * c.per = j + 60Z * c.per && 2Z * c.per * c.edge = 2Z * j} = () in (if 1Z <= c.per && c.edge <= 60Z then (let _ : {u : unit | 0Z <= c.per * (60Z - c.edge) && c.per * (60Z - c.edge) = 60Z * c.per - j} = () in ()) else ()); Window_spec.from_to_def 1Z c.per 1_000_000Z; Window_spec.from_to_def 1Z c.degree 112_000_000Z;
  Window_spec.from_to_def 1Z c.top 1_000_000_000Z; Window_spec.from_to_def 1Z c.under 1_000_000_000Z;
  match c.west, c.east, c.south, c.north with
  | Some west, Some east, Some south, Some north -> Cosine_spec.decided_def (from_equator c) (per_half c) (east - west) (north - south) c.per c.degree c.top c.under
  | _ -> ()
