(* Section 4 of rule_10.md a second time. Places: 1 own, 2 west, 3 east, 4 south, 5 north, 6 per, 7 edge, 8 row, 9 degree, 10 top, 11 under. Behind
   these a question of a label has 12 start, 13 y, 14 zone, 15 the share of clouds from which on an image does not count, 16 how many images, and from place 17 on the
   images, each as in row 6 of native/image_labels: a time, the share of clouds, QA60, and the bands 3, 4 and 8. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain
open Image_plain

(* {1 The slope} *)

(* Line 3 of the rule, x^2 + y^2 c >= t s^2 c with s = 2 degree / (1,000 per), for c = [part] / [all] and times all that stands below a line. *)
let[@def] is_steep (l : word list) (part : t) (all : t) : bool =
  let x = number_at l 3Z - number_at l 2Z in let y = number_at l 5Z - number_at l 4Z in let k = 1_000Z * number_at l 6Z in let d = 2Z * number_at l 9Z in
  number_at l 10Z * d * d * part <= (x * x * all + y * y * part) * number_at l 11Z * k * k
let[@def] some_gone (l : word list) : bool = is_mark l 1Z || is_mark l 2Z || is_mark l 3Z || is_mark l 4Z || is_mark l 5Z
(* The latitude in degrees is edge - (row + 1/2) / per. Its bounds of c are those of cosine_spec.ml, and lean says what they are of it. *)
let[@def] half_cells (l : word list) : t = 2Z * (number_at l 7Z * number_at l 6Z - number_at l 8Z) - 1Z
let[@def] at_low (l : word list) : bool = is_steep l (Cosine_spec.low_part (half_cells l) (number_at l 6Z * 2Z)) (Cosine_spec.whole ())
let[@def] at_high (l : word list) : bool = is_steep l (Cosine_spec.high_part (half_cells l) (number_at l 6Z * 2Z)) (Cosine_spec.whole ())
(* The heights are there, and the bounds do not say the same. *)
let[@def] is_open (l : word list) : bool = not (some_gone l) && (if at_low l then not (at_high l) else at_high l)
let[@def] steep_says (l : word list) (v : t option) (why : t option) : bool =
  is_value why (if some_gone l then 1Z else if is_open l then 5Z else 0Z) && if some_gone l || is_open l then is_gone v else is_value v (flag (at_low l))

let[@def] steep_question (l : word list) : bool = all_words l 1Z 5Z && all_numbers l 6Z 6Z
let[@def] steep_checks (l : word list) : check list =
  [ { code = 31Z; holds_ = some_wrong l 1Z 5Z (-1_000Z) 10_000Z }; { code = 33Z; holds_ = wrong_at l 6Z 1Z 1_000_000Z || wrong_at l 9Z 1Z 112_000_000Z };
    { code = 32Z; holds_ = wrong_at l 7Z (-59Z) 60Z || number_at l 8Z < 0Z || 60Z * number_at l 6Z <= number_at l 8Z - number_at l 7Z * number_at l 6Z }; { code = 34Z; holds_ = some_wrong l 10Z 2Z 1Z 1_000_000_000Z } ]
let[@def] steep_right (l : word list) (a : t option list) : bool =
  ends_right (amount l = 12Z && steep_question l) (steep_checks l) (match a with [ _; v; why ] -> steep_says l v why | _ -> false) a

(* {1 The label}  A step is for one label, and asks for a figure. *)

let[@def] turn (label : t option) (from : t) (seen : t option) (sign : t) (bound : t) (new_ : t) : Step_plain.turn = { Step_plain.asked = is_value label from; seen; sign; bound; new_; drops = false }
(* What is left of the label [label] behind the step, and its two values. *)
let[@def] step_right (label : t option) (x : Step_plain.turn) (state : t option) (d : t option) : bool =
  match state with Some state -> Step_plain.state_right label x state && Step_plain.distance_right x state d | None -> false
let[@def] moved (state : t option) : bool = is_value state 2Z
(* From 5 to 6 when it is steep, from 5 to 7 when the largest green is below 0.15, and from 6 to 7 when it is below 0.3. *)
let[@def] three_say (start : t option) (steep : t option) (green : t option) (r : t option list) : bool =
  match r with
  | [ label; last; s1; d1; s2; d2; s3; d3 ] ->
    let x1 = turn start 5Z steep 4Z 1Z 6Z in let after1 = if moved s1 then Some 6Z else start in
    let x2 = turn after1 5Z green 0Z 150_000Z 7Z in let after2 = if moved s2 then Some 7Z else after1 in
    let x3 = turn after2 6Z green 0Z 300_000Z 7Z in let after3 = if moved s3 then Some 7Z else after2 in
    step_right start x1 s1 d1 && step_right after1 x2 s2 d2 && step_right after2 x3 s3 d3 && is_same label after3
    && is_value last (if moved s3 then 3Z else if moved s2 then 2Z else if moved s1 then 1Z else 0Z)
  | _ -> false
(* The label with its reason, and the steps. When the slope is not decided, a label 5 is 5 or 6 behind the first step, and no step comes to the same from both. The label is 7
   from both when the largest green is below 0.15, and else from one of them at most. Any other label has no question about the slope. *)
let[@def] label_says (l : word list) (start : t option) (steep : t option) (green : t option) (r : t option list) : bool =
  match r with
  | label :: why :: more ->
    if is_open l && is_value start 5Z then
      (match green with Some g when g < 150_000Z -> is_value label 7Z && is_value why 0Z | _ -> is_gone label && is_value why 5Z)
      && (match more with [ a; b; c; d; e; f; g ] -> is_gone a && is_gone b && is_gone c && is_gone d && is_gone e && is_gone f && is_gone g | _ -> false)
    else is_value why 0Z && three_say start steep green (label :: more)
  | _ -> false

let[@def] label_question (l : word list) : bool = steep_question l && is_word l 12Z && all_numbers l 13Z 4Z && images_there l 17Z 0Z (number_at l 16Z) 0Z
let[@def] label_checks (l : word list) : check list =
  let own = first_reason (steep_checks l) in let why = first_reason (images_checks l (number_at l 13Z) (number_at l 14Z) (number_at l 15Z) 17Z 0Z (number_at l 16Z) 0Z) in
  [ { code = own; holds_ = own <> 0Z }; { code = 27Z; holds_ = wrong_at l 12Z 0Z 255Z }; { code = why; holds_ = why <> 0Z } ]
let[@def] label_say (l : word list) (a : t option list) : bool =
  let k = july (number_at l 13Z) in let s = all_but_last (number_at l 14Z) k (k + 12Z) in let cloud = number_at l 15Z in let n = number_at l 16Z in
  match a with
  | _ :: v :: why :: wet :: green :: r -> steep_says l v why && top_say l true cloud s 17Z n wet && top_say l false cloud s 17Z n green && label_says l (value_at l 12Z) v green r
  | _ -> false
let[@def] label_right (l : word list) (a : t option list) : bool = ends_right (label_question l) (label_checks l) (label_say l a) a
