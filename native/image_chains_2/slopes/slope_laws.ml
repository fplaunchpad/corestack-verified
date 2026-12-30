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

(* The cell whose numbers stand at the places 1 to 11. *)
let[@def] cell_at (l : word list) : site =
  { own = value_at l 1Z; west = value_at l 2Z; east = value_at l 3Z; south = value_at l 4Z; north = value_at l 5Z; per = number_at l 6Z; edge = number_at l 7Z; row = number_at l 8Z; degree = number_at l 9Z; top = number_at l 10Z; under = number_at l 11Z }
let (words_eleven @ total) (l : word list) :
    {u : unit | steep_question l === (is_word l 1Z && is_word l 2Z && is_word l 3Z && is_word l 4Z && is_word l 5Z && is_number l 6Z && is_number l 7Z && is_number l 8Z && is_number l 9Z && is_number l 10Z && is_number l 11Z)} =
  steep_question_def l; all_words_def l 1Z 5Z; all_words_def l 2Z 4Z; all_words_def l 3Z 3Z; all_words_def l 4Z 2Z; all_words_def l 5Z 1Z; all_words_def l 6Z 0Z;
  all_numbers_def l 6Z 6Z; all_numbers_def l 7Z 5Z; all_numbers_def l 8Z 4Z; all_numbers_def l 9Z 3Z; all_numbers_def l 10Z 2Z; all_numbers_def l 11Z 1Z; all_numbers_def l 12Z 0Z
let (cell_read @ total) (l : word list) : {u : unit | match cell_in l with None -> not (steep_question l) | Some c -> steep_question l && c === cell_at l} =
  cell_in_def l; words_eleven l; words_from_def l 0Z; cell_at_def l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z; place_is l 4Z; place_is l 5Z; place_is l 6Z; place_is l 7Z; place_is l 8Z; place_is l 9Z; place_is l 10Z; place_is l 11Z
(* Both statements ask the same of a bound of the cosine: what is taken to one side here is on the other there. So the two sides have the same difference in both. *)
let (all_in @ total) (n : t) (u : t) (k : t) : {ok : unit | n * u * k * k = n * (u * (k * k))} = ()
let (put_last @ total) (u : t) (d : t) (part : t) : {ok : unit | u * d * d * part = part * (u * (d * d))} = ()
let (left_side @ total) (t : t) (b : t) (r : t) (part : t) : {ok : unit | part * (t - b * r) = part * t - b * part * r} = let _ : {ok : unit | part * (b * r) = b * part * r} = () in ()
let (right_side @ total) (a : t) (b : t) (r : t) (part : t) (all : t) : {ok : unit | (a * all + b * part) * r = a * r * all + b * part * r} = let _ : {ok : unit | a * all * r = a * r * all} = () in ()
let (same_sides @ total) (x : t) (y : t) (k : t) (d : t) (top : t) (under : t) (part : t) (all : t) :
    {ok : unit | x * x * (under * (k * k)) * all - part * (top * (d * d) - y * y * (under * (k * k))) = (x * x * all + y * y * part) * under * k * k - top * d * d * part} =
  put_last top d part; all_in (x * x * all + y * y * part) under k; left_side (top * (d * d)) (y * y) (under * (k * k)) part; right_side (x * x) (y * y) (under * (k * k)) part all
let (same_cell @ total) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) (part : t) (all : t) :
    {ok : unit | let k = 1_000Z * per in let d = 2Z * degree in Cosine_spec.across x per under * all - part * Cosine_spec.room y per degree top under = (x * x * all + y * y * part) * under * k * k - top * d * d * part} =
  Cosine_spec.room_def y per degree top under; Cosine_spec.across_def x per under; let k = 1_000Z * per in let d = 2Z * degree in same_sides x y k d top under part all
let (same_test @ total) (l : word list) (part : t) (all : t) :
    {u : unit | Cosine_spec.reaches part all (number_at l 3Z - number_at l 2Z) (number_at l 5Z - number_at l 4Z) (number_at l 6Z) (number_at l 9Z) (number_at l 10Z) (number_at l 11Z) === is_steep l part all} =
  let x = number_at l 3Z - number_at l 2Z in let y = number_at l 5Z - number_at l 4Z in let per = number_at l 6Z in let degree = number_at l 9Z in let top = number_at l 10Z in let under = number_at l 11Z in
  Cosine_spec.reaches_def part all x y per degree top under; is_steep_def l part all; same_cell x y per degree top under part all
let (height_is @ total) (l : word list) (i : {i : t | is_word l i}) : {u : unit | value_at l i === (if is_mark l i then None else Some (number_at l i))} = value_at_def l i; is_word_def l i; word_told l i
let (steep_told @ total) (l : {l : word list | steep_question l}) : {u : unit | let s = steep_of (cell_at l) in steep_says l s.steep_is (Some s.why) && (s.why = 5Z) === is_open l} =
  let c = cell_at l in let s = steep_of c in cell_at_def l; steep_of_def c; words_eleven l; height_is l 1Z; height_is l 2Z; height_is l 3Z; height_is l 4Z; height_is l 5Z; steep_says_def l s.steep_is (Some s.why); some_gone_def l; is_open_def l; at_low_def l; at_high_def l;
  let n = from_equator c in let m = per_half c in from_equator_def c; per_half_def c; half_cells_def l; let _ : {u : unit | n = half_cells l && m = number_at l 6Z * 2Z} = () in
  let w = Cosine_spec.whole () in same_test l (Cosine_spec.low_part n m) w; same_test l (Cosine_spec.high_part n m) w;
  Cosine_spec.decided_def n m (number_at l 3Z - number_at l 2Z) (number_at l 5Z - number_at l 4Z) (number_at l 6Z) (number_at l 9Z) (number_at l 10Z) (number_at l 11Z);
  flag_def (at_low l); is_gone_def s.steep_is; is_value_def (Some s.why) (if some_gone l then 1Z else if is_open l then 5Z else 0Z); is_value_def s.steep_is (flag (at_low l))
let (steep_one @ total) (l : word list) (v : t option) (why : t option) (v' : t option) (why' : {w : t option | steep_says l v why && steep_says l v' w}) : {u : unit | v === v' && why === why'} =
  steep_says_def l v why; steep_says_def l v' why'; value_same why why' (if some_gone l then 1Z else if is_open l then 5Z else 0Z); if some_gone l || is_open l then gone_same v v' else value_same v v' (flag (at_low l))

(* {1 Refusals} *)

let (two_wrong @ total) (l : word list) (i : t) (low : t) (high : t) : {u : unit | some_wrong l i 2Z low high === (wrong_at l i low high || wrong_at l (i + 1Z) low high)} =
  some_wrong_def l i 2Z low high; some_wrong_def l (i + 1Z) 1Z low high; some_wrong_def l (i + 2Z) 0Z low high
let (inside_is @ total) (l : word list) (i : {i : t | is_number l i}) (low : t) (high : t) : {u : unit | from_to low (number_at l i) high === not (wrong_at l i low high)} = wrong_at_def l i low high; range_is low (number_at l i) high
let (steep_checks_told @ total) (l : {l : word list | steep_question l}) : {u : unit | first_reason (steep_checks l) = cell_refusal (cell_at l)} =
  let c = cell_at l in cell_at_def l; cell_refusal_def c; words_eleven l; steep_checks_def l; is_height_def c.own; is_height_def c.west; is_height_def c.east; is_height_def c.south; is_height_def c.north;
  between_is l 1Z (-1_000Z) 10_000Z; between_is l 2Z (-1_000Z) 10_000Z; between_is l 3Z (-1_000Z) 10_000Z; between_is l 4Z (-1_000Z) 10_000Z; between_is l 5Z (-1_000Z) 10_000Z;
  some_wrong_def l 1Z 5Z (-1_000Z) 10_000Z; some_wrong_def l 2Z 4Z (-1_000Z) 10_000Z; some_wrong_def l 3Z 3Z (-1_000Z) 10_000Z; two_wrong l 4Z (-1_000Z) 10_000Z; two_wrong l 10Z 1Z 1_000_000_000Z;
  inside_is l 7Z (-59Z) 60Z; inside_is l 6Z 1Z 1_000_000Z; inside_is l 9Z 1Z 112_000_000Z; inside_is l 10Z 1Z 1_000_000_000Z; inside_is l 11Z 1Z 1_000_000_000Z; range_is 0Z c.row ((c.edge + 60Z) * c.per - 1Z); outside_def 0Z c.row ((c.edge + 60Z) * c.per - 1Z);
  let _ : {u : unit | (c.edge + 60Z) * c.per = c.edge * c.per + 60Z * c.per} = () in
  Step_laws.four_checks { code = 31Z; holds_ = some_wrong l 1Z 5Z (-1_000Z) 10_000Z } { code = 33Z; holds_ = wrong_at l 6Z 1Z 1_000_000Z || wrong_at l 9Z 1Z 112_000_000Z }
    { code = 32Z; holds_ = wrong_at l 7Z (-59Z) 60Z || number_at l 8Z < 0Z || 60Z * number_at l 6Z <= number_at l 8Z - number_at l 7Z * number_at l 6Z } { code = 34Z; holds_ = some_wrong l 10Z 2Z 1Z 1_000_000_000Z }

(* {1 The question of a slope} *)

let[@def] steep_says_all (l : word list) (a : t option list) : bool = match a with [ _; v; why ] -> steep_says l v why | _ -> false
let (steep_reply_told @ total) (l : word list) : {u : unit | steep_right l (steep_reply l)} =
  let a = steep_reply l in steep_right_def l a; steep_reply_def l; cell_read l; words_up l; steep_says_all_def l a; ends_right_def (amount l = 12Z && steep_question l) (steep_checks l) (steep_says_all l a) a; alone_told 2Z; words_from_def l 0Z;
  if steep_question l then begin
    past_is l 0Z 12Z; words_eleven l; place_is l 11Z; amount_from l 12Z; (let r = words_from l 12Z in amount_def r; match r with [] -> () | _ :: more -> words_up more);
    steep_checks_told l; let c = cell_at l in alone_told (cell_refusal c); steep_told l; let s = steep_of c in begins_told [ s.steep_is; Some s.why ] end
  else ()
let (steep_reply_one @ total) (l : word list) (a : {a : t option list | steep_right l a}) (b : {b : t option list | steep_right l b}) : {u : unit | a === b} =
  steep_right_def l a; steep_right_def l b; steep_says_all_def l a; steep_says_all_def l b;
  ends_one (amount l = 12Z && steep_question l) (steep_checks l) a b (steep_says_all l a) (steep_says_all l b) (fun _ -> Window_laws.first_same a b; match a, b with [ _; v; why ], [ _; v'; why' ] -> steep_one l v why v' why' | _ -> ())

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

(* A label that is not 5 has no question about the slope. *)
let (no_question_asked @ total) (start : {s : t option | not (s === Some 5Z)}) (steep : t option) (other : t option) (green : t option) : {u : unit | followed start steep green === followed start other green} =
  followed_def start steep green; followed_def start other green; three_told start steep green; three_told start other green; let r = followed start steep green in let r' = followed start other green in three_say_def start steep green r'; three_say_def start other green r';
  turn_def start 5Z steep 4Z 1Z 6Z; turn_def start 5Z other 4Z 1Z 6Z; let x = turn start 5Z steep 4Z 1Z 6Z in let y = turn start 5Z other 4Z 1Z 6Z in is_value_def start 5Z; is_gone_def start;
  (match r' with
    | [ _; _; s1; d1; _; _; _; _ ] ->
      step_right_def start x s1 d1; step_right_def start y s1 d1;
      (match s1 with Some a -> Step_plain.state_right_def start x a; Step_plain.state_right_def start y a; Step_plain.distance_right_def x a d1; Step_plain.distance_right_def y a d1 | None -> ())
    | _ -> ());
  three_one start steep green r r'
let rec (agrees_alone @ total) (l : t option list) : {u : unit | what_agrees l l === l} = what_agrees_def l l; match l with [] -> () | a :: r -> same_or_none_def a a; agrees_alone r
(* A label 5 is followed to 7 from both, or to two labels, and no step comes to the same. *)
let (five_told @ total) (green : t option) :
    {u : unit | match followed (Some 5Z) (Some 1Z) green, followed (Some 5Z) (Some 0Z) green with
      | a :: r, b :: s -> let n = None in (match green with Some g when g < 150_000Z -> a === Some 7Z && b === Some 7Z | _ -> not (a === b)) && what_agrees r s === [ n; n; n; n; n; n; n ]
      | _ -> false} =
  let one = Some 1Z in let other = Some 0Z in let five = Some 5Z in followed_def five one green; followed_def five other green; let r = followed five one green in let s = followed five other green in three_told five one green; three_told five other green;
  three_say_def five one green r; three_say_def five other green s;
  let (step @ total) (label : t option) (from : t) (seen : t option) (sign : {s : t | s = 0Z || s = 4Z}) (bound : t) (new_ : t) (s : t option) (d : {d : t option | step_right label (turn label from seen sign bound new_) s d}) :
      {u : unit | s === (if is_gone label then Some 5Z else if not (is_value label from) then Some 0Z else match seen with None -> Some 3Z | Some v -> if (if sign = 0Z then v < bound else v = bound) then Some 2Z else Some 1Z)
        && d === (if s === Some 1Z || s === Some 2Z then (match seen with Some v -> Some (v - bound) | None -> None) else None) && moved s === (s === Some 2Z)} =
    let x = turn label from seen sign bound new_ in turn_def label from seen sign bound new_; step_right_def label x s d; moved_def s; is_value_def s 2Z; is_value_def label from; is_gone_def label;
    match s with
    | Some a -> Step_plain.state_right_def label x a; Step_plain.distance_right_def x a d; (match seen with Some v -> Step_plain.agrees_def sign v bound; flag_def (Step_plain.agrees sign v bound) | None -> ()); (match d with Some d -> is_value_def seen (bound + d) | None -> ())
    | None -> () in
  match r, s with
  | [ a; la; s1; d1; s2; d2; s3; d3 ], [ b; lb; t1; e1; t2; e2; t3; e3 ] ->
    step five 5Z one 4Z 1Z 6Z s1 d1; let p1 = if moved s1 then Some 6Z else five in step p1 5Z green 0Z 150_000Z 7Z s2 d2; let p2 = if moved s2 then Some 7Z else p1 in step p2 6Z green 0Z 300_000Z 7Z s3 d3; let p3 = if moved s3 then Some 7Z else p2 in
    step five 5Z other 4Z 1Z 6Z t1 e1; let q1 = if moved t1 then Some 6Z else five in step q1 5Z green 0Z 150_000Z 7Z t2 e2; let q2 = if moved t2 then Some 7Z else q1 in step q2 6Z green 0Z 300_000Z 7Z t3 e3; let q3 = if moved t3 then Some 7Z else q2 in
    is_value_def five 5Z; is_value_def p1 5Z; is_value_def p2 6Z; is_value_def q1 5Z; is_value_def q2 6Z; is_gone_def five; is_gone_def p1; is_gone_def p2; is_gone_def q1; is_gone_def q2;
    is_same_def a p3; is_same_def b q3; is_value_def a 5Z; is_value_def a 6Z; is_value_def a 7Z; is_value_def b 5Z; is_value_def b 6Z; is_value_def b 7Z; is_gone_def a; is_gone_def b;
    is_value_def la (if moved s3 then 3Z else if moved s2 then 2Z else if moved s1 then 1Z else 0Z); is_value_def lb (if moved t3 then 3Z else if moved t2 then 2Z else if moved t1 then 1Z else 0Z);
    let n = None in what_agrees_def [ la; s1; d1; s2; d2; s3; d3 ] [ lb; t1; e1; t2; e2; t3; e3 ]; what_agrees_def [ s1; d1; s2; d2; s3; d3 ] [ t1; e1; t2; e2; t3; e3 ]; what_agrees_def [ d1; s2; d2; s3; d3 ] [ e1; t2; e2; t3; e3 ];
    what_agrees_def [ s2; d2; s3; d3 ] [ t2; e2; t3; e3 ]; what_agrees_def [ d2; s3; d3 ] [ e2; t3; e3 ]; what_agrees_def [ s3; d3 ] [ t3; e3 ]; what_agrees_def [ d3 ] [ e3 ]; what_agrees_def [] [];
    same_or_none_def la lb; same_or_none_def s1 t1; same_or_none_def d1 e1; same_or_none_def s2 t2; same_or_none_def d2 e2; same_or_none_def s3 t3; same_or_none_def d3 e3; let _ : {u : unit | same_or_none la lb === n} = () in ()
  | _ -> ()
let (label_right_told @ total) (l : word list) (start : t option) (s : {s : steep | (s.why = 5Z) === is_open l && (not (is_open l) || s.steep_is === None)}) (green : t option) : {u : unit | label_says l start s.steep_is green (label_told s start green)} =
  let a = label_told s start green in label_told_def s start green; label_says_def l start s.steep_is green a; is_value_def start 5Z; followed_def start s.steep_is green; three_told start s.steep_is green; three_say_def start s.steep_is green (followed start s.steep_is green);
  is_value_def (Some 0Z) 0Z; is_value_def (Some 5Z) 5Z;
  if s.why = 5Z then begin
    let one = followed start (Some 1Z) green in let other = followed start (Some 0Z) green in
    match one, other with
    | x :: r, y :: t ->
      same_or_none_def x y; differ_def x y;
      if is_value start 5Z then begin five_told green; let n = None in is_gone_def n; is_value_def (Some 7Z) 7Z; is_gone_def (same_or_none x y); is_value_def (same_or_none x y) 7Z; let _ : {u : unit | what_agrees r t === [ n; n; n; n; n; n; n ]} = () in () end
      else begin no_question_asked start (Some 1Z) None green; no_question_asked start (Some 0Z) None green; agrees_alone r end
    | _ -> followed_def start (Some 1Z) green; followed_def start (Some 0Z) green; three_told start (Some 1Z) green; three_told start (Some 0Z) green; three_say_def start (Some 1Z) green one; three_say_def start (Some 0Z) green other end
  else ()
let (label_one @ total) (l : word list) (start : t option) (steep : t option) (green : t option) (r : {r : t option list | label_says l start steep green r}) (r' : {r : t option list | label_says l start steep green r}) : {u : unit | r === r'} =
  label_says_def l start steep green r; label_says_def l start steep green r';
  match r, r' with
  | label :: why :: more, label' :: why' :: more' ->
    if is_open l && is_value start 5Z then begin
      (match green with Some g when g < 150_000Z -> value_same label label' 7Z; value_same why why' 0Z | _ -> gone_same label label'; value_same why why' 5Z);
      (match more, more' with
        | [ a; b; c; d; e; f; g ], [ a'; b'; c'; d'; e'; f'; g' ] -> gone_same a a'; gone_same b b'; gone_same c c'; gone_same d d'; gone_same e e'; gone_same f f'; gone_same g g'
        | _ -> ()) end
    else begin value_same why why' 0Z; three_one start steep green (label :: more) (label' :: more') end
  | _ -> ()

(* {1 The question of a label} *)

let (words_five_more @ total) (l : word list) : {u : unit | label_question l === (steep_question l && is_word l 12Z && is_number l 13Z && is_number l 14Z && is_number l 15Z && is_number l 16Z && images_there l 17Z 0Z (number_at l 16Z) 0Z)} =
  label_question_def l; all_numbers_def l 13Z 4Z; all_numbers_def l 14Z 3Z; all_numbers_def l 15Z 2Z; all_numbers_def l 16Z 1Z; all_numbers_def l 17Z 0Z
let (label_checks_told @ total) (l : word list) :
    {u : unit | let own = first_reason (steep_checks l) in let why = first_reason (images_checks l (number_at l 13Z) (number_at l 14Z) (number_at l 15Z) 17Z 0Z (number_at l 16Z) 0Z) in
      first_reason (label_checks l) = (if own <> 0Z then own else if wrong_at l 12Z 0Z 255Z then 27Z else why)} =
  let own = first_reason (steep_checks l) in let why = first_reason (images_checks l (number_at l 13Z) (number_at l 14Z) (number_at l 15Z) 17Z 0Z (number_at l 16Z) 0Z) in label_checks_def l;
  let c1 = { code = own; holds_ = own <> 0Z } in let c2 = { code = 27Z; holds_ = wrong_at l 12Z 0Z 255Z } in let c3 = { code = why; holds_ = why <> 0Z } in
  first_reason_def [ c1; c2; c3 ]; first_reason_def [ c2; c3 ]; first_reason_def [ c3 ]; first_reason_def []
let (year_fine @ total) (l : word list) (y : t) (zone : t) (cloud : t) (p : t) (r : t) (n : t) (i : {i : t | first_reason (images_checks l y zone cloud p r n i) = 0Z}) : {u : unit | 1_970Z <= y && y <= 2_199Z} =
  images_checks_def l y zone cloud p r n i; first_reason_def (images_checks l y zone cloud p r n i); outside_def 1_970Z y 2_199Z
let[@def] scenes_17 (l : word list) : scene list = scenes_of (scenes_at l 17Z (number_at l 16Z))
let (label_answer_told @ total) (l : {l : word list | label_question l && first_reason (label_checks l) = 0Z}) :
    {u : unit | label_say l (label_answer (steep_of (cell_at l)) (value_at l 12Z) (number_at l 13Z) (number_at l 14Z) (number_at l 15Z) (scenes_17 l))} =
  let y = number_at l 13Z in let zone = number_at l 14Z in let cloud = number_at l 15Z in let n = number_at l 16Z in let s = steep_of (cell_at l) in let c = scenes_17 l in let a = label_answer s (value_at l 12Z) y zone cloud c in
  label_answer_def s (value_at l 12Z) y zone cloud c; label_say_def l a; words_five_more l; label_checks_told l; year_fine l y zone cloud 17Z 0Z n 0Z; scenes_17_def l; steep_told l; steep_says_def l s.steep_is (Some s.why); is_gone_def s.steep_is;
  images_there_def l 17Z 0Z n 0Z; let k = july y in let sp = all_but_last zone k (k + 12Z) in let w = label_year y in label_year_is zone y; top_told l true cloud sp zone w 17Z n; top_told l false cloud sp zone w 17Z n;
  label_right_told l (value_at l 12Z) s (top_index false cloud zone w c)
let (label_reply_told @ total) (l : word list) : {u : unit | label_right l (label_reply l)} =
  let a = label_reply l in label_right_def l a; label_reply_def l; cell_read l; words_up l; words_five_more l; ends_right_def (label_question l) (label_checks l) (label_say l a) a; alone_told 2Z; words_from_def l 0Z;
  if steep_question l then begin
    let n = number_at l 16Z in let y = number_at l 13Z in let zone = number_at l 14Z in let cloud = number_at l 15Z in
    past_is l 0Z 12Z; place_is l 12Z; place_is l 13Z; place_is l 14Z; place_is l 15Z; place_is l 16Z; word_told l 12Z; word_told l 16Z; is_word_def l 12Z; value_at_def l 12Z;
    if is_word l 12Z && is_number l 13Z && is_number l 14Z && is_number l 15Z && is_number l 16Z then begin
      (if amount l < 17Z then word_on l 16Z else ());
      images_read_is l 17Z 0Z n 0Z; steep_checks_told l; let c = cell_at l in alone_told (cell_refusal c); alone_told 27Z; is_class_def (value_at l 12Z); between_is l 12Z 0Z 255Z; label_checks_told l;
      if images_there l 17Z 0Z n 0Z then begin
        images_refusal_is l y zone cloud 17Z 0Z n 0Z; let x = images_at l 17Z 0Z n in images_at_def l 17Z 0Z n; scenes_17_def l; alone_told (images_refusal y zone cloud 0Z n 0Z x);
        let b = label_answer (steep_of c) (value_at l 12Z) y zone cloud (scenes_17 l) in label_answer_def (steep_of c) (value_at l 12Z) y zone cloud (scenes_17 l); (match b with _ :: r -> begins_told r | [] -> ());
        if first_reason (label_checks l) = 0Z then label_answer_told l else () end
      else () end
    else () end
  else ()
let (label_reply_one @ total) (l : word list) (a : {a : t option list | label_right l a}) (b : {b : t option list | label_right l b}) : {u : unit | a === b} =
  label_right_def l a; label_right_def l b;
  ends_one (label_question l) (label_checks l) a b (label_say l a) (label_say l b) (fun _ ->
    Window_laws.first_same a b; label_say_def l a; label_say_def l b;
    let k = july (number_at l 13Z) in let s = all_but_last (number_at l 14Z) k (k + 12Z) in let cloud = number_at l 15Z in let n = number_at l 16Z in
    match a, b with
    | _ :: v :: why :: wet :: green :: r, _ :: v' :: why' :: wet' :: green' :: r' ->
      steep_one l v why v' why'; top_one l true cloud s 17Z n wet wet'; top_one l false cloud s 17Z n green green'; label_one l (value_at l 12Z) v green r r'
    | _ -> ())
