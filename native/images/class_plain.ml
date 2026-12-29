(* Section 4 of rule_1.md a second time: the most frequent class of a window. There is no list of all classes here, only the images with their classes.

   Places: 1 from, 2 to, 3 zone, 4 tie, 5 how many images, and from place 6 on the time and the class of each. *)
open Bigint
open Word_spec
open Plain
open Common_plain

(* {1 Votes}  An image votes when its local day is in the window and it has a class. [w] are words of images. *)

type span = { from_ : t; behind_ : t; zone_ : t }
let[@def] votes_at (s : span) (time : t) : bool = falls_in s.from_ s.behind_ s.zone_ time
let[@def] rec voters (s : span) (w : word list) : t =
  match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word (Some time), Word (Some _) -> voters s rest + flag (votes_at s time) | _ -> voters s rest)
let[@def] rec support (s : span) (c : t) (w : word list) : t =
  match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word (Some time), Word (Some d) -> support s c rest + flag (votes_at s time && d = c) | _ -> support s c rest)
(* The most votes that a class of an image in [w] has in all. *)
let[@def] rec most (s : span) (all : word list) (w : word list) : t =
  match w with
  | [] | [ _ ] -> 0Z
  | time :: v :: rest -> let m = most s all rest in (match time, v with Word (Some time), Word (Some c) -> if votes_at s time && m < support s c all then support s c all else m | _ -> m)
(* How many classes in [w] have [m] votes in all: each counts at the last image that has it. *)
let[@def] rec leading (s : span) (all : word list) (m : t) (w : word list) : t =
  match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word (Some time), Word (Some c) -> leading s all m rest + flag (votes_at s time && support s c all = m && support s c rest = 0Z) | _ -> leading s all m rest)

(* {1 The class} *)

(* Some class with [m] votes is lower than [c]. *)
let[@def] rec some_lower (s : span) (all : word list) (m : t) (c : t) (w : word list) : bool =
  match w with [] | [ _ ] -> false | time :: v :: rest -> (match time, v with Word (Some time), Word (Some d) -> votes_at s time && support s d all = m && d < c | _ -> false) || some_lower s all m c rest
(* Some vote for a class with [m] votes is later than [at], or as late and for a lower class than [c]. *)
let[@def] rec some_later (s : span) (all : word list) (m : t) (at : t) (c : t) (w : word list) : bool =
  match w with
  | [] | [ _ ] -> false
  | time :: v :: rest -> (match time, v with Word (Some time), Word (Some d) -> votes_at s time && support s d all = m && (at < time || (at = time && d < c)) | _ -> false) || some_later s all m at c rest
(* One of the votes for [c] in [w] has no such vote. *)
let[@def] rec said_last (s : span) (all : word list) (m : t) (c : t) (w : word list) : bool =
  match w with [] | [ _ ] -> false | time :: v :: rest -> (match time, v with Word (Some time), Word (Some d) -> votes_at s time && d = c && not (some_later s all m time c all) | _ -> false) || said_last s all m c rest

(* {1 The answer} *)

let[@def] shows (v : t option) (w : t) : bool = match v with Some v -> v = w | None -> false
let[@def] rec odd_class (w : word list) : bool = match w with [] | [ _ ] -> false | _ :: v :: rest -> (match v with Word (Some c) -> outside 0Z c 255Z | _ -> false) || odd_class rest
let[@def] class_question (l : word list) : bool = all_numbers l 1Z 5Z && not (outside 0Z (number_at l 4Z) 2Z) && amount l = 6Z + 2Z * number_at l 5Z && Window_plain.are_pairs (words_from l 6Z)
let[@def] class_checks (l : word list) : check list =
  [ { code = 11Z; holds_ = no_window (number_at l 1Z) (number_at l 2Z) }; { code = 12Z; holds_ = no_zone (number_at l 3Z) }; { code = 13Z; holds_ = 100_001Z <= number_at l 5Z };
    { code = 14Z; holds_ = Window_plain.odd_time (words_from l 6Z) }; { code = 18Z; holds_ = odd_class (words_from l 6Z) } ]
let[@def] class_say (l : word list) (a : t option list) : bool =
  let w = words_from l 6Z in let tie = number_at l 4Z in let s = { from_ = number_at l 1Z; behind_ = number_at l 2Z; zone_ = number_at l 3Z } in
  let n = Window_plain.number_in_window s.from_ s.behind_ s.zone_ w in let k = voters s w in let m = most s w w in let several = leading s w m w in
  match a with
  | [ _; c; why; votes; known; lead ] ->
    let reason = if n = 0Z then 1Z else if k = 0Z then 2Z else if 2Z <= several && tie = 2Z then 3Z else 0Z in
    shows why reason && shows votes m && shows known k && shows lead several
    && (match c with None -> reason <> 0Z | Some c -> reason = 0Z && support s c w = m && (if tie = 1Z then said_last s w m c w else not (some_lower s w m c w)))
  | _ -> false
let[@def] class_right (l : word list) (a : t option list) : bool = ends_right (class_question l) (class_checks l) (class_say l a) a
