(* Section 17, what 311 and 316 share, a second time: whether two conditions hold, and the area of the watersheds where they do. *)
open Bigint
open Word_spec
open Plain
open Grid_plain

(* Of a condition: why its figure is missing, 0 when it is there, and whether it is met then. *)
type condition = { open_ : t; met : bool }
let[@def] is_false (c : condition) : bool = c.open_ = 0Z && not c.met
let[@def] is_true (c : condition) : bool = c.open_ = 0Z && c.met
(* One that is false decides, and with [unknown] = 1 a missing one is false. *)
let[@def] both_reason (unknown : t) (c : condition) (d : condition) : t = if unknown = 1Z || is_false c || is_false d then 0Z else or_else c.open_ d.open_
let[@def] both_hold (c : condition) (d : condition) : bool = is_true c && is_true d

(* A watershed: why it cannot be used, whether it is marked, and its area. *)
type part = { lack_ : t; marked : bool; area : t }
let[@def] rec used_parts (l : part list) : t = match l with [] -> 0Z | x :: rest -> used_parts rest + flag (x.lack_ = 0Z)
let[@def] rec first_unused (l : part list) : t = match l with [] -> 0Z | x :: rest -> or_else x.lack_ (first_unused rest)
let[@def] rec used_area (l : part list) : t = match l with [] -> 0Z | x :: rest -> used_area rest + (if x.lack_ = 0Z then x.area else 0Z)
let[@def] rec marked_area (l : part list) : t = match l with [] -> 0Z | x :: rest -> marked_area rest + (if x.lack_ = 0Z && x.marked then x.area else 0Z)
let[@def] parts_reason (gaps : t) (l : part list) : t = match l with [] -> 5Z | _ :: _ -> if gaps = 1Z && 1Z <= used_parts l then 0Z else first_unused l
(* The marked area, and its share in the area that is used, in millionths. *)
let[@def] marked_items (gaps : t) (l : part list) (rest : item list) : item list =
  let r = parts_reason gaps l in Figure (r, marked_area l, 1Z) :: Figure (or_else r (no_answer_if (used_area l <= 0Z)), 1_000_000Z * marked_area l, used_area l) :: rest
