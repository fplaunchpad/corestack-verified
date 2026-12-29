(* Section 4: the answer of step_spec.ml is right by step_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Step_spec
open Plain
open Common_plain
open Row_plain
open Step_plain
open Common_laws
open Row_laws

(* {1 The words of a step} *)

let rec (numbers_parted @ total) (l : word list) (i : t) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) : {u : unit | all_numbers l i (n + m) === (all_numbers l i n && all_numbers l (i + n) m)} =
  all_numbers_def l i (n + m); all_numbers_def l i n; if n = 0Z then () else numbers_parted l (i + 1Z) (n - 1Z) m
[@@decreases n]
let (five_numbers @ total) (l : word list) (i : t) : {u : unit | all_numbers l i 5Z === (is_number l i && is_number l (i + 1Z) && is_number l (i + 2Z) && is_number l (i + 3Z) && is_number l (i + 4Z))} =
  all_numbers_def l i 5Z; all_numbers_def l (i + 1Z) 4Z; all_numbers_def l (i + 2Z) 3Z; all_numbers_def l (i + 3Z) 2Z; all_numbers_def l (i + 4Z) 1Z; all_numbers_def l (i + 5Z) 0Z
(* The five words behind the labels, from place [q] on. *)
let (end_is @ total) (l : word list) (q : {q : t | 0Z <= q}) (among : t list) :
    {u : unit | let w = words_from l q in
      is_end w === (all_numbers l q 5Z && not (outside 0Z (number_at l (q + 1Z)) 4Z) && not (outside 0Z (number_at l (q + 4Z)) 1Z))
      && (not (is_end w) || step_of among w === { among; figure = number_at l q; test = number_at l (q + 1Z); limit = number_at l (q + 2Z); to_ = number_at l (q + 3Z); drop = number_at l (q + 4Z) = 1Z })} =
  let w = words_from l q in is_end_def w; step_of_def among w; five_numbers l q; place_is l q; place_is l (q + 1Z); place_is l (q + 2Z); place_is l (q + 3Z); place_is l (q + 4Z); range_is 0Z (number_at l (q + 1Z)) 4Z; range_is 0Z (number_at l (q + 4Z)) 1Z
(* What the words from place [p] on say of one step, whose number of labels is there. *)
let (one_step @ total) (l : word list) (p : {p : t | 0Z <= p}) (k : {k : t | 0Z <= k && k = number_at l p}) :
    {u : unit | let rest = words_from l (p + 1Z) in let q = p + k + 1Z in let r = past k rest in
      r === words_from l q && past 5Z r === words_from l (p + k + 6Z) && are_numbers k rest === all_numbers l (p + 1Z) k && all_numbers l p (k + 6Z) === (is_number l p && all_numbers l (p + 1Z) k && all_numbers l q 5Z)} =
  past_is l (p + 1Z) k; past_is l (p + k + 1Z) 5Z; numbers_are l (p + 1Z) k; numbers_parted l p 1Z (k + 5Z); numbers_parted l (p + 1Z) k 5Z; all_numbers_def l p 1Z; all_numbers_def l (p + 1Z) 0Z
let rec (steps_are @ total) (l : word list) (p : {p : t | 0Z <= p}) (m : {m : t | 0Z <= m}) :
    {u : unit | let w = words_from l p in are_steps m w === steps_there l p m && (not (are_steps m w) || (past_steps m w === words_from l (place_behind l p m) && p <= place_behind l p m))} =
  let w = words_from l p in are_steps_def m w; steps_there_def l p m; past_steps_def m w; place_behind_def l p m; place_is l p; let k = number_at l p in
  if m = 0Z then () else if 0Z <= k then begin one_step l p k; end_is l (p + k + 1Z) []; numbers_parted l p 1Z (k + 5Z); all_numbers_def l p 1Z; steps_are l (p + k + 6Z) (m - 1Z) end else ()
[@@decreases m]

(* {1 What the words of a step may be} *)

let rec (steps_fine @ total) (l : word list) (p : {p : t | 0Z <= p}) (m : {m : t | 0Z <= m && steps_there l p m}) (n : t) : {u : unit | all_steps n (steps_of m (words_from l p)) === not (odd_step l p m n)} =
  let w = words_from l p in steps_there_def l p m; steps_of_def m w; all_steps_def n (steps_of m w); odd_step_def l p m n; place_is l p; let k = number_at l p in
  if m = 0Z then ()
  else begin
    one_step l p k; let rest = words_from l (p + 1Z) in let among = numbers_of k rest in end_is l (p + k + 1Z) among; let q = p + k in steps_fine l (p + k + 6Z) (m - 1Z) n; numbers_say l (p + 1Z) k 0Z 255Z 0Z;
    let s = step_of among (past k rest) in is_step_def n s; range_is 1Z k 256Z; range_is 1Z (number_at l (q + 1Z)) n; is_measure_def s.limit; range_is (-1_000_000_000_000Z) s.limit 1_000_000_000_000Z; is_label_def s.to_; range_is 0Z s.to_ 255Z end
[@@decreases m]

(* {1 The steps} *)

let rec (figure_is @ total) (figures : t option list) (k : {k : t | 1Z <= k}) : {u : unit | figure_at figures k === out figures (k - 1Z)} = figure_at_def figures k; out_def figures (k - 1Z); match figures with [] -> () | _ :: r -> if k = 1Z then () else figure_is r (k - 1Z)
let (passes_is @ total) (test : {t : t | 0Z <= t && t <= 4Z}) (v : t) (limit : t) : {u : unit | passes test v limit === agrees test v limit} = passes_def test v limit; agrees_def test v limit
(* The turn of a step. *)
let[@def] is_turn (label : t option) (v : t option) (s : step) (x : turn) : bool @ ghost = ghost_ (
  0Z <= s.test && s.test <= 4Z && x.seen === v && x.sign = s.test && x.bound = s.limit && x.new_ = s.to_ && x.drops === s.drop && x.asked === (match label with Some v -> Class_spec.is_among v s.among | None -> false))
let (turn_told @ total) (label : t option) (v : t option) (s : step) (x : {x : turn | is_turn label v s x}) :
    {u : unit | let state = state_of label v s in state_right label x state && distance_right x state (distance_of v state s) && label_then label x state === label_after label state s} =
  is_turn_def label v s x; let state = state_of label v s in state_of_def label v s; state_right_def label x state; let d = distance_of v state s in distance_of_def v state s; distance_right_def x state d; label_then_def label x state; label_after_def label state s; is_gone_def label;
  match v with Some y -> passes_is s.test y s.limit; flag_def (agrees x.sign y x.bound); is_value_def x.seen y | None -> ()
let rec (steps_told @ total) (l : word list) (p : {p : t | 0Z <= p}) (m : {m : t | 0Z <= m && steps_there l p m}) (n : {n : t | not (odd_step l p m n)}) (figures : t option list) (i : t) (label : t option) (last : t) :
    {u : unit | let c = course_of figures label last i (steps_of m (words_from l p)) in steps_say l p m figures i label last c.label c.last c.states} =
  let w = words_from l p in let steps = steps_of m w in let c = course_of figures label last i steps in
  steps_there_def l p m; steps_of_def m w; course_of_def figures label last i steps; steps_say_def l p m figures i label last c.label c.last c.states; odd_step_def l p m n; place_is l p; let k = number_at l p in
  if m = 0Z then value_told label
  else begin
    one_step l p k; let rest = words_from l (p + 1Z) in let among = numbers_of k rest in end_is l (p + k + 1Z) among; let q = p + k in let s = step_of among (past k rest) in
    outside_def 0Z (number_at l (q + 2Z)) 4Z; outside_def 1Z (number_at l (q + 1Z)) n; figure_is figures s.figure; let v = figure_at figures s.figure in let x = turn_at l p figures label in turn_at_def l p figures label;
    (match label with Some v -> numbers_say l (p + 1Z) k 0Z 0Z v | None -> ()); is_turn_def label v s x; turn_told label v s x; let state = state_of label v s in
    steps_told l (p + k + 6Z) (m - 1Z) n figures (i + 1Z) (label_after label state s) (if state = 2Z || state = 4Z then i else last) end
[@@decreases m]
let (course_told @ total) (l : word list) (p : {p : t | 0Z <= p}) (m : {m : t | 0Z <= m && steps_there l p m}) (n : {n : t | not (odd_step l p m n)}) (figures : t option list) (start : t option) :
    {u : unit | course_say l p m figures start (steps_answer start figures (steps_of m (words_from l p)))} =
  let steps = steps_of m (words_from l p) in steps_answer_def start figures steps; course_say_def l p m figures start (steps_answer start figures steps); steps_told l p m n figures 1Z start 0Z

(* {1 No other answer} *)

let (one_state @ total) (label : t option) (x : turn) (s : {s : t | state_right label x s}) (s' : {s' : t | state_right label x s'}) (d : {d : t option | distance_right x s d}) (d' : {d' : t option | distance_right x s' d'}) : {u : unit | s = s' && d === d'} =
  state_right_def label x s; state_right_def label x s'; distance_right_def x s d; distance_right_def x s' d'; match d, d' with Some d, Some d' -> is_value_def x.seen (x.bound + d); is_value_def x.seen (x.bound + d') | _ -> ()
let rec (steps_one @ total) (l : word list) (p : t) (m : t) (figures : t option list) (i : t) (label : t option) (last : t) (a : t option) (a' : t) (r : {r : t option list | steps_say l p m figures i label last a a' r})
    (b : t option) (b' : t) (s : {s : t option list | steps_say l p m figures i label last b b' s}) : {u : unit | r === s && a === b && a' = b'} =
  steps_say_def l p m figures i label last a a' r; steps_say_def l p m figures i label last b b' s;
  if m <= 0Z then same_same a b label
  else
    match r, s with
    | Some state :: d :: more, Some state' :: d' :: more' ->
      let x = turn_at l p figures label in one_state label x state state' d d'; steps_one l (p + number_at l p + 6Z) (m - 1Z) figures (i + 1Z) (label_then label x state) (if state = 2Z || state = 4Z then i else last) a a' more b b' more'
    | _ -> ()
[@@decreases if m < 0Z then 0Z else m]
let (course_one @ total) (l : word list) (p : t) (m : t) (figures : t option list) (start : t option) (r : {r : t option list | course_say l p m figures start r}) (s : {s : t option list | course_say l p m figures start s}) : {u : unit | r === s} =
  course_say_def l p m figures start r; course_say_def l p m figures start s; match r, s with a :: Some a' :: more, b :: Some b' :: more' -> steps_one l p m figures 1Z start 0Z a a' more b b' more' | _ -> ()

(* {1 The question} *)

let (four_checks @ total) (c1 : check) (c2 : check) (c3 : check) (c4 : check) : {u : unit | first_reason [ c1; c2; c3; c4 ] = (if c1.holds_ then c1.code else if c2.holds_ then c2.code else if c3.holds_ then c3.code else if c4.holds_ then c4.code else 0Z)} =
  first_reason_def [ c1; c2; c3; c4 ]; Vote_laws.three_checks c2 c3 c4
let (steps_checks_told @ total) (l : word list) : {u : unit | let n = number_at l 2Z in let m = number_at l 3Z in first_reason (steps_checks l) =
    (if 101Z <= n || 101Z <= m then 13Z else if wrong_at l 1Z 0Z 255Z then 27Z else if some_wrong l 4Z n (-1_000_000_000_000Z) 1_000_000_000_000Z then 28Z else if odd_step l (4Z + n) m n then 29Z else 0Z)} =
  let n = number_at l 2Z in let m = number_at l 3Z in steps_checks_def l;
  four_checks { code = 13Z; holds_ = 101Z <= n || 101Z <= m } { code = 27Z; holds_ = wrong_at l 1Z 0Z 255Z } { code = 28Z; holds_ = some_wrong l 4Z n (-1_000_000_000_000Z) 1_000_000_000_000Z } { code = 29Z; holds_ = odd_step l (4Z + n) m n }
let rec (behind_there @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (m : {m : t | 0Z <= m && steps_there l p m}) : {u : unit | place_behind l p m <= amount l} =
  steps_there_def l p m; place_behind_def l p m; if m = 0Z then () else begin let k = number_at l p in words_enough l p (k + 6Z); behind_there l (p + k + 6Z) (m - 1Z) end
[@@decreases m]
let (nothing_left @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | (match words_from l i with [] -> true | _ :: _ -> false) === (amount l = i)} =
  let w = words_from l i in amount_from l i; amount_def w; match w with [] -> () | _ :: r -> words_up r
let (steps_reply_told @ total) (l : word list) : {u : unit | steps_right l (steps_reply l)} =
  let a = steps_reply l in steps_right_def l a; steps_reply_def l; steps_question_def l; steps_checks_told l; let n = number_at l 2Z in let m = number_at l 3Z in let figures = values_at l 4Z n in let start = value_at l 1Z in
  ends_right_def (steps_question l) (steps_checks l) (match a with [] -> false | _ :: r -> course_say l (4Z + n) m figures start r) a;
  alone_told 2Z; alone_told 13Z; alone_told 27Z; alone_told 28Z; alone_told 29Z; words_from_def l 0Z; words_up l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z;
  match l with
  | _ :: Word _ :: Word (Some _) :: Word (Some _) :: rest ->
    if 0Z <= n && 0Z <= m then begin
      figures_are l 4Z n; past_is l 4Z n; steps_are l (4Z + n) m;
      if all_words l 4Z n && steps_there l (4Z + n) m then begin
        words_enough l 4Z n; behind_there l (4Z + n) m; nothing_left l (place_behind l (4Z + n) m); all_between_is l 4Z n (-1_000_000_000_000Z) 1_000_000_000_000Z; is_class_def start; between_is l 1Z 0Z 255Z; steps_fine l (4Z + n) m n;
        begins_told (steps_answer start figures (steps_of m (past n rest))); if odd_step l (4Z + n) m n then () else course_told l (4Z + n) m n figures start end else () end else ()
  | _ -> ()
let (steps_reply_one @ total) (l : word list) (a : {a : t option list | steps_right l a}) (b : {b : t option list | steps_right l b}) : {u : unit | a === b} =
  let n = number_at l 2Z in let m = number_at l 3Z in let figures = values_at l 4Z n in let start = value_at l 1Z in steps_right_def l a; steps_right_def l b;
  ends_one (steps_question l) (steps_checks l) a b (match a with [] -> false | _ :: r -> course_say l (4Z + n) m figures start r) (match b with [] -> false | _ :: r -> course_say l (4Z + n) m figures start r) (fun _ ->
    Window_laws.first_same a b; match a, b with _ :: r, _ :: s -> course_one l (4Z + n) m figures start r s | _ -> ())
