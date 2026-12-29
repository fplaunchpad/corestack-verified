(* Section 4 of rule_4.md a second time: a label by steps. A step at place [p] is k at [p], its k labels behind it, and then figure, test, limit, to and gap. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain

(* {1 One step}  [asked] is whether the label is one of those that the step is for, and [seen] is the figure. *)

type turn = { asked : bool; seen : t option; sign : t; bound : t; new_ : t; drops : bool }
(* The signs are 0 smaller, 1 not larger, 2 larger, 3 not smaller and 4 equal. *)
let[@def] agrees (sign : t) (x : t) (y : t) : bool = if x < y then sign = 0Z || sign = 1Z else if y < x then sign = 2Z || sign = 3Z else sign = 1Z || sign = 3Z || sign = 4Z
let[@def] state_right (label : t option) (x : turn) (state : t) : bool =
  if is_gone label then state = 5Z
  else if not x.asked then state = 0Z
  else match x.seen with None -> state = (if x.drops then 4Z else 3Z) | Some v -> state = 1Z + flag (agrees x.sign v x.bound)
let[@def] distance_right (x : turn) (state : t) (d : t option) : bool =
  match d with None -> state <> 1Z && state <> 2Z | Some d -> (state = 1Z || state = 2Z) && is_value x.seen (x.bound + d)
let[@def] label_then (label : t option) (x : turn) (state : t) : t option = if state = 2Z then Some x.new_ else if state = 4Z then None else label

(* {1 The steps of a line}  [figures] are the figures, the first is number 1. *)

let[@def] turn_at (l : word list) (p : t) (figures : t option list) (label : t option) : turn =
  let k = number_at l p in let q = p + k in
  { asked = (match label with Some v -> one_of l (p + 1Z) k v | None -> false); seen = out figures (number_at l (q + 1Z) - 1Z); sign = number_at l (q + 2Z); bound = number_at l (q + 3Z);
    new_ = number_at l (q + 4Z); drops = number_at l (q + 5Z) = 1Z }
(* The place behind [m] steps that begin at place [p]. *)
let[@def] rec place_behind (l : word list) (p : t) (m : t) : t = if m <= 0Z then p else place_behind l (p + number_at l p + 6Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec steps_there (l : word list) (p : t) (m : t) : bool =
  let k = number_at l p in m <= 0Z || (0Z <= k && all_numbers l p (k + 6Z) && not (outside 0Z (number_at l (p + k + 2Z)) 4Z) && not (outside 0Z (number_at l (p + k + 5Z)) 1Z) && steps_there l (p + k + 6Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec odd_step (l : word list) (p : t) (m : t) (figures : t) : bool =
  let k = number_at l p in
  1Z <= m
  && (outside 1Z k 256Z || some_wrong l (p + 1Z) k 0Z 255Z || outside 1Z (number_at l (p + k + 1Z)) figures || outside (-1_000_000_000_000Z) (number_at l (p + k + 3Z)) 1_000_000_000_000Z
      || outside 0Z (number_at l (p + k + 4Z)) 255Z || odd_step l (p + k + 6Z) (m - 1Z) figures)
[@@decreases if m < 0Z then 0Z else m]
(* [r] has two values for each of the [m] steps from place [p] on: the state and the distance. The first is number [i], and finds the label [label], which step
   [last] made. Behind the last step the label is [label_], made by step [last_]. *)
let[@def] rec steps_say (l : word list) (p : t) (m : t) (figures : t option list) (i : t) (label : t option) (last : t) (label_ : t option) (last_ : t) (r : t option list) : bool =
  if m <= 0Z then (match r with [] -> is_same label_ label && last_ = last | _ :: _ -> false)
  else
    match r with
    | Some state :: d :: more ->
      let x = turn_at l p figures label in
      state_right label x state && distance_right x state d
      && steps_say l (p + number_at l p + 6Z) (m - 1Z) figures (i + 1Z) (label_then label x state) (if state = 2Z || state = 4Z then i else last) label_ last_ more
    | _ -> false
[@@decreases if m < 0Z then 0Z else m]
let[@def] course_say (l : word list) (p : t) (m : t) (figures : t option list) (start : t option) (r : t option list) : bool =
  match r with label :: Some last :: states -> steps_say l p m figures 1Z start 0Z label last states | _ -> false

(* {1 The question}  Places: 1 start, 2 how many figures, 3 how many steps, and from place 4 on the figures and then the steps. *)

let[@def] steps_question (l : word list) : bool =
  let n = number_at l 2Z in let m = number_at l 3Z in
  is_word l 1Z && is_number l 2Z && is_number l 3Z && 0Z <= n && 0Z <= m && all_words l 4Z n && steps_there l (4Z + n) m && amount l = place_behind l (4Z + n) m
let[@def] steps_checks (l : word list) : check list =
  let n = number_at l 2Z in let m = number_at l 3Z in
  [ { code = 13Z; holds_ = 101Z <= n || 101Z <= m }; { code = 27Z; holds_ = wrong_at l 1Z 0Z 255Z }; { code = 28Z; holds_ = some_wrong l 4Z n (-1_000_000_000_000Z) 1_000_000_000_000Z };
    { code = 29Z; holds_ = odd_step l (4Z + n) m n } ]
let[@def] steps_right (l : word list) (a : t option list) : bool =
  let n = number_at l 2Z in ends_right (steps_question l) (steps_checks l) (match a with [] -> false | _ :: r -> course_say l (4Z + n) (number_at l 3Z) (values_at l 4Z n) (value_at l 1Z) r) a
