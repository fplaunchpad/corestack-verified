(* The answers of slope_spec.ml are right by plain_slope.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Image_spec
open Slope_spec
open Plain
open Common_plain
open Row_plain
open Image_plain
open Plain_slope
open Common_laws
open Row_laws
open Image_laws

(* {1 The slope} *)

(* The cell whose numbers stand at the places 1 to 10. *)
let[@def] cell_at (l : word list) : site =
  { own = value_at l 1Z; west = value_at l 2Z; east = value_at l 3Z; south = value_at l 4Z; north = value_at l 5Z; latitude = number_at l 6Z; per = number_at l 7Z; degree = number_at l 8Z; top = number_at l 9Z; under = number_at l 10Z }
let (words_ten @ total) (l : word list) :
    {u : unit | steep_question l === (is_word l 1Z && is_word l 2Z && is_word l 3Z && is_word l 4Z && is_word l 5Z && is_number l 6Z && is_number l 7Z && is_number l 8Z && is_number l 9Z && is_number l 10Z)} =
  steep_question_def l; all_words_def l 1Z 5Z; all_words_def l 2Z 4Z; all_words_def l 3Z 3Z; all_words_def l 4Z 2Z; all_words_def l 5Z 1Z; all_words_def l 6Z 0Z;
  all_numbers_def l 6Z 5Z; all_numbers_def l 7Z 4Z; all_numbers_def l 8Z 3Z; all_numbers_def l 9Z 2Z; all_numbers_def l 10Z 1Z; all_numbers_def l 11Z 0Z
let (cell_read @ total) (l : word list) : {u : unit | match cell_in l with None -> not (steep_question l) | Some c -> steep_question l && c === cell_at l} =
  cell_in_def l; words_ten l; words_from_def l 0Z; cell_at_def l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z; place_is l 4Z; place_is l 5Z; place_is l 6Z; place_is l 7Z; place_is l 8Z; place_is l 9Z; place_is l 10Z
(* Both statements ask the same of a bound of the cosine: what is taken to one side here is on the other there. *)
let (same_test @ total) (l : word list) (part : t) (all : t) :
    {u : unit | Cosine_spec.reaches part all (number_at l 3Z - number_at l 2Z) (number_at l 5Z - number_at l 4Z) (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (number_at l 10Z) === is_steep l part all} =
  let x = number_at l 3Z - number_at l 2Z in let y = number_at l 5Z - number_at l 4Z in let k = 1_000Z * number_at l 7Z in let d = 2Z * number_at l 8Z in let top = number_at l 9Z in let under = number_at l 10Z in
  Cosine_spec.reaches_def part all x y (number_at l 7Z) (number_at l 8Z) top under; is_steep_def l part all; Cosine_spec.room_def y (number_at l 7Z) (number_at l 8Z) top under; Cosine_spec.across_def x (number_at l 7Z) under;
  let r = under * (k * k) in
  let _ : {u : unit | part * (top * (d * d) - y * y * r) = part * (top * (d * d)) - part * (y * y * r)} = () in
  let _ : {u : unit | top * d * d * part = part * (top * (d * d))} = () in
  let _ : {u : unit | (x * x * all + y * y * part) * under * k * k = x * x * r * all + part * (y * y * r)} = () in ()
let (height_is @ total) (l : word list) (i : {i : t | is_word l i}) : {u : unit | value_at l i === (if is_mark l i then None else Some (number_at l i))} = value_at_def l i; is_word_def l i; word_told l i
let (steep_told @ total) (l : {l : word list | steep_question l}) : {u : unit | let s = steep_of (cell_at l) in steep_says l s.steep_is (Some s.why) && (s.why = 5Z) === is_open l} =
  let c = cell_at l in let s = steep_of c in cell_at_def l; steep_of_def c; words_ten l; height_is l 1Z; height_is l 2Z; height_is l 3Z; height_is l 4Z; height_is l 5Z; steep_says_def l s.steep_is (Some s.why); some_gone_def l; is_open_def l; at_low_def l; at_high_def l;
  let f = number_at l 6Z in let w = Cosine_spec.whole f in same_test l (Cosine_spec.low_part f) w; same_test l (Cosine_spec.high_part f) w;
  Cosine_spec.decided_def f (number_at l 3Z - number_at l 2Z) (number_at l 5Z - number_at l 4Z) (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (number_at l 10Z);
  flag_def (at_low l); is_gone_def s.steep_is; is_value_def (Some s.why) (if is_open l then 5Z else 0Z); is_value_def s.steep_is (flag (at_low l))
let (steep_one @ total) (l : word list) (v : t option) (why : t option) (v' : t option) (why' : {w : t option | steep_says l v why && steep_says l v' w}) : {u : unit | v === v' && why === why'} =
  steep_says_def l v why; steep_says_def l v' why'; value_same why why' (if is_open l then 5Z else 0Z); if some_gone l || is_open l then gone_same v v' else value_same v v' (flag (at_low l))

(* {1 Refusals} *)

let (two_wrong @ total) (l : word list) (i : t) (low : t) (high : t) : {u : unit | some_wrong l i 2Z low high === (wrong_at l i low high || wrong_at l (i + 1Z) low high)} =
  some_wrong_def l i 2Z low high; some_wrong_def l (i + 1Z) 1Z low high; some_wrong_def l (i + 2Z) 0Z low high
let (inside_is @ total) (l : word list) (i : {i : t | is_number l i}) (low : t) (high : t) : {u : unit | from_to low (number_at l i) high === not (wrong_at l i low high)} = wrong_at_def l i low high; range_is low (number_at l i) high
let (steep_checks_told @ total) (l : {l : word list | steep_question l}) : {u : unit | first_reason (steep_checks l) = cell_refusal (cell_at l)} =
  let c = cell_at l in cell_at_def l; cell_refusal_def c; words_ten l; steep_checks_def l; is_height_def c.own; is_height_def c.west; is_height_def c.east; is_height_def c.south; is_height_def c.north;
  between_is l 1Z (-1_000Z) 10_000Z; between_is l 2Z (-1_000Z) 10_000Z; between_is l 3Z (-1_000Z) 10_000Z; between_is l 4Z (-1_000Z) 10_000Z; between_is l 5Z (-1_000Z) 10_000Z;
  some_wrong_def l 1Z 5Z (-1_000Z) 10_000Z; some_wrong_def l 2Z 4Z (-1_000Z) 10_000Z; some_wrong_def l 3Z 3Z (-1_000Z) 10_000Z; two_wrong l 4Z (-1_000Z) 10_000Z; two_wrong l 9Z 1Z 1_000_000_000Z;
  inside_is l 6Z (-60_000_000_000Z) 60_000_000_000Z; inside_is l 7Z 1Z 1_000_000Z; inside_is l 8Z 1Z 112_000_000Z; inside_is l 9Z 1Z 1_000_000_000Z; inside_is l 10Z 1Z 1_000_000_000Z;
  Step_laws.four_checks { code = 31Z; holds_ = some_wrong l 1Z 5Z (-1_000Z) 10_000Z } { code = 32Z; holds_ = wrong_at l 6Z (-60_000_000_000Z) 60_000_000_000Z }
    { code = 33Z; holds_ = wrong_at l 7Z 1Z 1_000_000Z || wrong_at l 8Z 1Z 112_000_000Z } { code = 34Z; holds_ = some_wrong l 9Z 2Z 1Z 1_000_000_000Z }

(* {1 The question of a slope} *)

let[@def] steep_says_all (l : word list) (a : t option list) : bool = match a with [ _; v; why ] -> steep_says l v why | _ -> false
let (steep_reply_told @ total) (l : word list) : {u : unit | steep_right l (steep_reply l)} =
  let a = steep_reply l in steep_right_def l a; steep_reply_def l; cell_read l; words_up l; steep_says_all_def l a; ends_right_def (amount l = 11Z && steep_question l) (steep_checks l) (steep_says_all l a) a; alone_told 2Z; words_from_def l 0Z;
  if steep_question l then begin
    past_is l 0Z 11Z; words_ten l; place_is l 10Z; amount_from l 11Z; (let r = words_from l 11Z in amount_def r; match r with [] -> () | _ :: more -> words_up more);
    steep_checks_told l; let c = cell_at l in alone_told (cell_refusal c); steep_told l; let s = steep_of c in begins_told [ s.steep_is; Some s.why ] end
  else ()
let (steep_reply_one @ total) (l : word list) (a : {a : t option list | steep_right l a}) (b : {b : t option list | steep_right l b}) : {u : unit | a === b} =
  steep_right_def l a; steep_right_def l b; steep_says_all_def l a; steep_says_all_def l b;
  ends_one (amount l = 11Z && steep_question l) (steep_checks l) a b (steep_says_all l a) (steep_says_all l b) (fun _ -> Window_laws.first_same a b; match a, b with [ _; v; why ], [ _; v'; why' ] -> steep_one l v why v' why' | _ -> ())

(* {1 The label} *)

(* One step of both statements, for a step that is for one label. *)
let (turn_right @ total) (label : t option) (from : t) (seen : t option) (sign : {s : t | 0Z <= s && s <= 4Z}) (bound : t) (new_ : t) (figure : t) :
    {u : unit | let s = { Step_spec.among = [ from ]; figure; test = sign; limit = bound; to_ = new_; drop = false } in let state = Step_spec.state_of label seen s in
      step_right label (turn label from seen sign bound new_) (Some state) (Step_spec.distance_of seen state s) && Step_spec.label_after label state s === (if state = 2Z then Some new_ else label) && state <> 4Z} =
  let s = { Step_spec.among = [ from ]; figure; test = sign; limit = bound; to_ = new_; drop = false } in let x = turn label from seen sign bound new_ in let state = Step_spec.state_of label seen s in
  turn_def label from seen sign bound new_; is_value_def label from; (match label with Some v -> Class_spec.is_among_def v [ from ]; Class_spec.is_among_def v [] | None -> ());
  Step_laws.is_turn_def label seen s x; Step_laws.turn_told label seen s x; Step_spec.state_of_def label seen s; Step_spec.label_after_def label state s; step_right_def label x (Some state) (Step_spec.distance_of seen state s)
let (three_told @ total) (start : t option) (steep : t option) (green : t option) : {u : unit | three_say start steep green (Step_spec.steps_answer start [ steep; green ] (the_steps ()))} =
  let f = [ steep; green ] in let r = Step_spec.steps_answer start f (the_steps ()) in Step_spec.steps_answer_def start f (the_steps ()); the_steps_def (); three_say_def start steep green r;
  Step_spec.figure_at_def f 1Z; Step_spec.figure_at_def f 2Z; Step_spec.figure_at_def [ green ] 1Z;
  let s1 = { Step_spec.among = [ 5Z ]; figure = 1Z; test = 4Z; limit = 1Z; to_ = 6Z; drop = false } in let s2 = { Step_spec.among = [ 5Z ]; figure = 2Z; test = 0Z; limit = 150_000Z; to_ = 7Z; drop = false } in
  let s3 = { Step_spec.among = [ 6Z ]; figure = 2Z; test = 0Z; limit = 300_000Z; to_ = 7Z; drop = false } in
  turn_right start 5Z steep 4Z 1Z 6Z 1Z; let n1 = Step_spec.state_of start steep s1 in let l1 = Step_spec.label_after start n1 s1 in
  turn_right l1 5Z green 0Z 150_000Z 7Z 2Z; let n2 = Step_spec.state_of l1 green s2 in let l2 = Step_spec.label_after l1 n2 s2 in
  turn_right l2 6Z green 0Z 300_000Z 7Z 2Z; let n3 = Step_spec.state_of l2 green s3 in let l3 = Step_spec.label_after l2 n3 s3 in
  let k1 = if n1 = 2Z then 1Z else 0Z in let k2 = if n2 = 2Z then 2Z else k1 in let k3 = if n3 = 2Z then 3Z else k2 in
  Step_spec.course_of_def f start 0Z 1Z [ s1; s2; s3 ]; Step_spec.course_of_def f l1 k1 2Z [ s2; s3 ]; Step_spec.course_of_def f l2 k2 3Z [ s3 ]; Step_spec.course_of_def f l3 k3 4Z [];
  moved_def (Some n1); moved_def (Some n2); moved_def (Some n3); is_value_def (Some n1) 2Z; is_value_def (Some n2) 2Z; is_value_def (Some n3) 2Z; value_told l3; is_value_def (Some k3) k3
let (step_one @ total) (label : t option) (x : Step_plain.turn) (s : t option) (d : t option) (s' : t option) (d' : {d' : t option | step_right label x s d && step_right label x s' d'}) : {u : unit | s === s' && d === d'} =
  step_right_def label x s d; step_right_def label x s' d'; match s, s' with Some a, Some b -> Step_laws.one_state label x a b d d' | _ -> ()
let (three_one @ total) (start : t option) (steep : t option) (green : t option) (r : {r : t option list | three_say start steep green r}) (r' : {r : t option list | three_say start steep green r}) : {u : unit | r === r'} =
  three_say_def start steep green r; three_say_def start steep green r';
  match r, r' with
  | [ label; last; s1; d1; s2; d2; s3; d3 ], [ label'; last'; s1'; d1'; s2'; d2'; s3'; d3' ] ->
    let x1 = turn start 5Z steep 4Z 1Z 6Z in step_one start x1 s1 d1 s1' d1'; let after1 = if moved s1 then Some 6Z else start in
    let x2 = turn after1 5Z green 0Z 150_000Z 7Z in step_one after1 x2 s2 d2 s2' d2'; let after2 = if moved s2 then Some 7Z else after1 in
    let x3 = turn after2 6Z green 0Z 300_000Z 7Z in step_one after2 x3 s3 d3 s3' d3'; let after3 = if moved s3 then Some 7Z else after2 in
    same_same label label' after3; value_same last last' (if moved s3 then 3Z else if moved s2 then 2Z else if moved s1 then 1Z else 0Z)
  | _ -> ()

(* {1 The question of a label} *)

let (words_five_more @ total) (l : word list) : {u : unit | label_question l === (steep_question l && is_word l 11Z && is_number l 12Z && is_number l 13Z && is_number l 14Z && is_number l 15Z && images_there l 16Z 0Z (number_at l 15Z) 0Z)} =
  label_question_def l; all_numbers_def l 12Z 4Z; all_numbers_def l 13Z 3Z; all_numbers_def l 14Z 2Z; all_numbers_def l 15Z 1Z; all_numbers_def l 16Z 0Z
let (label_checks_told @ total) (l : word list) :
    {u : unit | let own = first_reason (steep_checks l) in let why = first_reason (images_checks l (number_at l 12Z) (number_at l 13Z) (number_at l 14Z) 16Z 0Z (number_at l 15Z) 0Z) in
      first_reason (label_checks l) = (if own <> 0Z then own else if wrong_at l 11Z 0Z 255Z then 27Z else why)} =
  let own = first_reason (steep_checks l) in let why = first_reason (images_checks l (number_at l 12Z) (number_at l 13Z) (number_at l 14Z) 16Z 0Z (number_at l 15Z) 0Z) in label_checks_def l;
  let c1 = { code = own; holds_ = own <> 0Z } in let c2 = { code = 27Z; holds_ = wrong_at l 11Z 0Z 255Z } in let c3 = { code = why; holds_ = why <> 0Z } in
  first_reason_def [ c1; c2; c3 ]; first_reason_def [ c2; c3 ]; first_reason_def [ c3 ]; first_reason_def []
let (year_fine @ total) (l : word list) (y : t) (zone : t) (cloud : t) (p : t) (r : t) (n : t) (i : {i : t | first_reason (images_checks l y zone cloud p r n i) = 0Z}) : {u : unit | 1_970Z <= y && y <= 2_199Z} =
  images_checks_def l y zone cloud p r n i; first_reason_def (images_checks l y zone cloud p r n i); outside_def 1_970Z y 2_199Z
let[@def] scenes_16 (l : word list) : scene list = scenes_of (scenes_at l 16Z (number_at l 15Z))
let (begins_is @ total) (l : word list) (w : {w : t | (w = 5Z) === is_open l}) : {u : unit | begins_with l === first_label (value_at l 11Z) w} = begins_with_def l; first_label_def (value_at l 11Z) w; value_at_def l 11Z
let (label_answer_told @ total) (l : {l : word list | label_question l && first_reason (label_checks l) = 0Z}) :
    {u : unit | label_say l (label_answer (steep_of (cell_at l)) (value_at l 11Z) (number_at l 12Z) (number_at l 13Z) (number_at l 14Z) (scenes_16 l))} =
  let y = number_at l 12Z in let zone = number_at l 13Z in let cloud = number_at l 14Z in let n = number_at l 15Z in let s = steep_of (cell_at l) in let c = scenes_16 l in let a = label_answer s (value_at l 11Z) y zone cloud c in
  label_answer_def s (value_at l 11Z) y zone cloud c; label_say_def l a; words_five_more l; label_checks_told l; year_fine l y zone cloud 16Z 0Z n 0Z; scenes_16_def l; steep_told l; begins_is l s.why;
  images_there_def l 16Z 0Z n 0Z; let k = july y in let sp = all_but_last zone k (k + 12Z) in let w = label_year y in label_year_is zone y; top_told l true cloud sp zone w 16Z n; top_told l false cloud sp zone w 16Z n;
  three_told (first_label (value_at l 11Z) s.why) s.steep_is (top_index false cloud zone w c)
let (label_reply_told @ total) (l : word list) : {u : unit | label_right l (label_reply l)} =
  let a = label_reply l in label_right_def l a; label_reply_def l; cell_read l; words_up l; words_five_more l; ends_right_def (label_question l) (label_checks l) (label_say l a) a; alone_told 2Z; words_from_def l 0Z;
  if steep_question l then begin
    let n = number_at l 15Z in let y = number_at l 12Z in let zone = number_at l 13Z in let cloud = number_at l 14Z in
    past_is l 0Z 11Z; place_is l 11Z; place_is l 12Z; place_is l 13Z; place_is l 14Z; place_is l 15Z; word_told l 11Z; word_told l 15Z; is_word_def l 11Z; value_at_def l 11Z;
    if is_word l 11Z && is_number l 12Z && is_number l 13Z && is_number l 14Z && is_number l 15Z then begin
      (if amount l < 16Z then word_on l 15Z else ());
      images_read_is l 16Z 0Z n 0Z; steep_checks_told l; let c = cell_at l in alone_told (cell_refusal c); alone_told 27Z; is_class_def (value_at l 11Z); between_is l 11Z 0Z 255Z; label_checks_told l;
      if images_there l 16Z 0Z n 0Z then begin
        images_refusal_is l y zone cloud 16Z 0Z n 0Z; let x = images_at l 16Z 0Z n in images_at_def l 16Z 0Z n; scenes_16_def l; alone_told (images_refusal y zone cloud 0Z n 0Z x);
        let b = label_answer (steep_of c) (value_at l 11Z) y zone cloud (scenes_16 l) in label_answer_def (steep_of c) (value_at l 11Z) y zone cloud (scenes_16 l); (match b with _ :: r -> begins_told r | [] -> ());
        if first_reason (label_checks l) = 0Z then label_answer_told l else () end
      else () end
    else () end
  else ()
let (label_reply_one @ total) (l : word list) (a : {a : t option list | label_right l a}) (b : {b : t option list | label_right l b}) : {u : unit | a === b} =
  label_right_def l a; label_right_def l b;
  ends_one (label_question l) (label_checks l) a b (label_say l a) (label_say l b) (fun _ ->
    Window_laws.first_same a b; label_say_def l a; label_say_def l b;
    let k = july (number_at l 12Z) in let s = all_but_last (number_at l 13Z) k (k + 12Z) in let cloud = number_at l 14Z in let n = number_at l 15Z in
    match a, b with
    | _ :: v :: why :: wet :: green :: r, _ :: v' :: why' :: wet' :: green' :: r' ->
      steep_one l v why v' why'; top_one l true cloud s 16Z n wet wet'; top_one l false cloud s 16Z n green green'; three_one (begins_with l) v green r r'
    | _ -> ())
