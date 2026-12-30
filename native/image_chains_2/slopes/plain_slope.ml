(* Section 4 of rule_10.md a second time. Places: 1 own, 2 west, 3 east, 4 south, 5 north, 6 the latitude in billionths of a degree, 7 per, 8 degree, 9 top, 10 under. Behind
   these a question of a label has 11 start, 12 y, 13 zone, 14 the share of clouds from which on an image does not count, 15 how many images, and from place 16 on the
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
  let x = number_at l 3Z - number_at l 2Z in let y = number_at l 5Z - number_at l 4Z in let k = 1_000Z * number_at l 7Z in let d = 2Z * number_at l 8Z in
  number_at l 9Z * d * d * part <= (x * x * all + y * y * part) * number_at l 10Z * k * k
let[@def] some_gone (l : word list) : bool = is_mark l 1Z || is_mark l 2Z || is_mark l 3Z || is_mark l 4Z || is_mark l 5Z
(* The bounds of c are those of cosine_spec.ml, and lean says what they are of the latitude. *)
let[@def] at_low (l : word list) : bool = let f = number_at l 6Z in is_steep l (Cosine_spec.low_part f) (Cosine_spec.whole f)
let[@def] at_high (l : word list) : bool = let f = number_at l 6Z in is_steep l (Cosine_spec.high_part f) (Cosine_spec.whole f)
(* The heights are there, and the bounds do not say the same. *)
let[@def] is_open (l : word list) : bool = not (some_gone l) && (if at_low l then not (at_high l) else at_high l)
let[@def] steep_says (l : word list) (v : t option) (why : t option) : bool =
  is_value why (if is_open l then 5Z else 0Z) && if some_gone l || is_open l then is_gone v else is_value v (flag (at_low l))

let[@def] steep_question (l : word list) : bool = all_words l 1Z 5Z && all_numbers l 6Z 5Z
let[@def] steep_checks (l : word list) : check list =
  [ { code = 31Z; holds_ = some_wrong l 1Z 5Z (-1_000Z) 10_000Z }; { code = 32Z; holds_ = wrong_at l 6Z (-60_000_000_000Z) 60_000_000_000Z };
    { code = 33Z; holds_ = wrong_at l 7Z 1Z 1_000_000Z || wrong_at l 8Z 1Z 112_000_000Z }; { code = 34Z; holds_ = some_wrong l 9Z 2Z 1Z 1_000_000_000Z } ]
let[@def] steep_right (l : word list) (a : t option list) : bool =
  ends_right (amount l = 11Z && steep_question l) (steep_checks l) (match a with [ _; v; why ] -> steep_says l v why | _ -> false) a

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
(* A label 5 is lost when the slope is not decided. *)
let[@def] begins_with (l : word list) : t option = if is_open l && is_number l 11Z && number_at l 11Z = 5Z then None else value_at l 11Z

let[@def] label_question (l : word list) : bool = steep_question l && is_word l 11Z && all_numbers l 12Z 4Z && images_there l 16Z 0Z (number_at l 15Z) 0Z
let[@def] label_checks (l : word list) : check list =
  let own = first_reason (steep_checks l) in let why = first_reason (images_checks l (number_at l 12Z) (number_at l 13Z) (number_at l 14Z) 16Z 0Z (number_at l 15Z) 0Z) in
  [ { code = own; holds_ = own <> 0Z }; { code = 27Z; holds_ = wrong_at l 11Z 0Z 255Z }; { code = why; holds_ = why <> 0Z } ]
let[@def] label_say (l : word list) (a : t option list) : bool =
  let k = july (number_at l 12Z) in let s = all_but_last (number_at l 13Z) k (k + 12Z) in let cloud = number_at l 14Z in let n = number_at l 15Z in
  match a with
  | _ :: v :: why :: wet :: green :: r -> steep_says l v why && top_say l true cloud s 16Z n wet && top_say l false cloud s 16Z n green && three_say (begins_with l) v green r
  | _ -> false
let[@def] label_right (l : word list) (a : t option list) : bool = ends_right (label_question l) (label_checks l) (label_say l a) a
