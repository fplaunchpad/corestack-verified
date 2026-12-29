(* Section 4 of rule_4.md: a label by steps. Definition.

   A question is [3 start n m], [n] figures and [m] steps. A step is [k], its [k] labels, and then figure, test, limit, to and gap. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec

(* {1 One step}  [test] is 0 for below, 1 for most, 2 for above, 3 for least and 4 for equal. *)

type step = { among : t list; figure : t; test : t; limit : t; to_ : t; drop : bool }
let[@def] passes (test : t) (v : t) (limit : t) : bool =
  if test = 0Z then v < limit else if test = 1Z then v <= limit else if test = 2Z then limit < v else if test = 3Z then limit <= v else v = limit
(* The figure at place [k], from 1 on. *)
let[@def] rec figure_at (l : t option list) (k : t) : t option = match l with [] -> None | v :: rest -> if k <= 1Z then v else figure_at rest (k - 1Z)
let[@def] state_of (label : t option) (v : t option) (s : step) : t =
  match label with
  | None -> 5Z
  | Some label -> if not (Class_spec.is_among label s.among) then 0Z else (match v with None -> if s.drop then 4Z else 3Z | Some v -> if passes s.test v s.limit then 2Z else 1Z)
let[@def] label_after (label : t option) (state : t) (s : step) : t option = if state = 4Z then None else if state = 2Z then Some s.to_ else label
let[@def] distance_of (v : t option) (state : t) (s : step) : t option = match v with Some v -> if state = 1Z || state = 2Z then Some (v - s.limit) else None | None -> None

(* {1 The steps one after the other} *)

(* The label, the last step that changed it, and the state and the distance of each step. The first of [steps] is number [i], and [last] is the last one before
   it that changed the label. *)
type course = { label : t option; last : t; states : t option list }
let[@def] rec course_of (figures : t option list) (label : t option) (last : t) (i : t) (steps : step list) : course =
  match steps with
  | [] -> { label; last; states = [] }
  | s :: rest ->
    let v = figure_at figures s.figure in let state = state_of label v s in
    let more = course_of figures (label_after label state s) (if state = 2Z || state = 4Z then i else last) (i + 1Z) rest in
    { more with states = Some state :: distance_of v state s :: more.states }
let[@def] steps_answer (start : t option) (figures : t option list) (steps : step list) : t option list =
  let c = course_of figures start 0Z 1Z steps in c.label :: Some c.last :: c.states

(* {1 The question} *)

(* The words behind the labels of a step. *)
let[@def] is_end (l : word list) : bool =
  match l with Word (Some _) :: Word (Some test) :: Word (Some _) :: Word (Some _) :: Word (Some gap) :: _ -> from_to 0Z test 4Z && from_to 0Z gap 1Z | _ -> false
let[@def] step_of (among : t list) (l : word list) : step =
  match l with
  | Word (Some figure) :: Word (Some test) :: Word (Some limit) :: Word (Some to_) :: Word (Some gap) :: _ -> { among; figure; test; limit; to_; drop = gap = 1Z }
  | _ -> { among; figure = 0Z; test = 0Z; limit = 0Z; to_ = 0Z; drop = false }
let[@def] rec are_steps (m : t) (l : word list) : bool =
  if m <= 0Z then true
  else match l with Word (Some k) :: rest -> 0Z <= k && are_numbers k rest && is_end (past k rest) && are_steps (m - 1Z) (past 5Z (past k rest)) | _ -> false
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec steps_of (m : t) (l : word list) : step list =
  if m <= 0Z then [] else match l with Word (Some k) :: rest -> step_of (numbers_of k rest) (past k rest) :: steps_of (m - 1Z) (past 5Z (past k rest)) | _ -> []
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec past_steps (m : t) (l : word list) : word list =
  if m <= 0Z then l else match l with Word (Some k) :: rest -> past_steps (m - 1Z) (past 5Z (past k rest)) | _ -> []
[@@decreases if m < 0Z then 0Z else m]
let[@def] is_step (figures : t) (s : step) : bool =
  from_to 1Z (Figure_spec.long_ s.among) 256Z && all_from_to 0Z 255Z s.among && from_to 1Z s.figure figures && is_measure s.limit && is_label s.to_
let[@def] rec all_steps (figures : t) (l : step list) : bool = match l with [] -> true | s :: rest -> is_step figures s && all_steps figures rest
(* Reasons: 13 Size, 27 Label, 28 Figure, 29 Step. *)
let[@def] steps_reply (l : word list) : t option list =
  match l with
  | _ :: Word start :: Word (Some n) :: Word (Some m) :: rest ->
    let later = past n rest in
    if not (0Z <= n && 0Z <= m && are_figures n rest && are_steps m later && (match past_steps m later with [] -> true | _ :: _ -> false)) then refuse 2Z
    else if not (n <= 100Z && m <= 100Z) then refuse 13Z
    else
      let figures = figures_of n rest in let steps = steps_of m later in
      if not (is_class start) then refuse 27Z else if not (all_between (-1_000_000_000_000Z) 1_000_000_000_000Z figures) then refuse 28Z else if not (all_steps n steps) then refuse 29Z else Some 0Z :: steps_answer start figures steps
  | _ -> refuse 2Z
