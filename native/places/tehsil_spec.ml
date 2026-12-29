(* The watersheds of a tehsil, section 3 of the rule. Definition. A line of an answer is a list of cells. *)
open Form_spec
open Name_spec
open Shape_spec
open Region_spec

let[@def] rec same_rows (l : row list) (m : row list) : bool =
  match l with [] -> (match m with [] -> true | _ -> false) | r :: l -> (match m with [] -> false | s :: m -> same_name r s && same_rows l m)
let[@def] rec some_blank (l : row list) : bool = match l with [] -> false | r :: later -> blank r || some_blank later
let[@def] is_found (asked : row list) (h : line) : bool = not (some_blank h.rows) && same_rows h.rows asked
let[@def] rec found_count (asked : row list) (l : line list) : Bigint.t = match l with [] -> 0Z | h :: later -> Bigint.add (if is_found asked h then 1Z else 0Z) (found_count asked later)
let[@def] rec blank_count (l : line list) : Bigint.t = match l with [] -> 0Z | h :: later -> Bigint.add (if some_blank h.rows then 1Z else 0Z) (blank_count later)
(* One outline with the parts of all lines that are found. *)
let[@def] rec tehsil (asked : row list) (l : line list) : outline = match l with [] -> [] | h :: later -> if is_found asked h then joined (shape_of h) (tehsil asked later) else tehsil asked later

(* The share [s] / [a] is at least [least] millionths. *)
let[@def] enough (least : Bigint.t) (s : Area_spec.fraction) (a : Area_spec.fraction) : bool =
  Bigint.( <= ) (Bigint.mul (Bigint.mul least a.Area_spec.n) s.Area_spec.d) (Bigint.mul (Bigint.mul 1_000_000Z s.Area_spec.n) a.Area_spec.d)
let[@def] is_chosen (meet : int) (least : int) (t : outline) (g : region) : bool =
  if meet = 1 then touch g.shape t else let s = shared g.shape t in positive s && enough (big least) s (area g.shape)
let[@def] rec chosen (meet : int) (least : int) (t : outline) (l : region list) : cell list list =
  match l with [] -> [] | g :: later -> if is_chosen meet least t g then [ N (big g.number); share (shared g.shape t) (area g.shape) ] :: chosen meet least t later else chosen meet least t later
let[@def] rec empty_count (l : region list) : Bigint.t = match l with [] -> 0Z | g :: later -> Bigint.add (if positive (area g.shape) then 0Z else 1Z) (empty_count later)

let[@def] answer (q : question) : cell list list =
  let r = regions q.two in
  [ N (found_count q.asked q.one); N (blank_count q.one); N (empty_count r) ] :: chosen q.a q.b (tehsil q.asked q.one) r
