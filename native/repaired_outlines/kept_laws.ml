(* What stands between the numbers of a question and the shape that the laws of the edges speak of, in other words than those of the definition: nothing of an outline is lost on the way,
   every corner begins an edge of its ring, and what a part does to the outline. *)
open Bigint
open In_shapes
open Shape_spec

(* {1 The shape has every part, ring and corner of the question, in their order}  The way back from the shape gives the outline that was read. *)

let[@def] rec ring_back (r : ring) : Land_spec.ring = match r with [] -> [] | c :: s -> { Area_spec.x = c.x; y = c.y } :: ring_back s
let[@def] rec part_back (p : part) : Land_spec.part = match p with [] -> [] | r :: s -> ring_back r :: part_back s
let[@def] rec shape_back (o : outline) : Land_spec.outline = match o with [] -> [] | p :: s -> part_back p :: shape_back s
let rec (ring_kept @ total) (r : Land_spec.ring) : {u : unit | ring_back (Question_spec.ring_of r) === r} = Question_spec.ring_of_def r; ring_back_def (Question_spec.ring_of r); match r with [] -> () | c :: s -> Question_spec.corner_of_def c; ring_kept s
let rec (part_kept @ total) (p : Land_spec.part) : {u : unit | part_back (Question_spec.part_of p) === p} = Question_spec.part_of_def p; part_back_def (Question_spec.part_of p); match p with [] -> () | r :: s -> ring_kept r; part_kept s
let rec (shape_kept @ total) (o : Land_spec.outline) : {u : unit | shape_back (Question_spec.shape_of o) === o} = Question_spec.shape_of_def o; shape_back_def (Question_spec.shape_of o); match o with [] -> () | p :: s -> part_kept p; shape_kept s
let (ways_are @ total) (u : unit) : {u : unit | Question_spec.fill_of 0Z === Odd && Question_spec.fill_of 1Z === Round && Question_spec.fill_of 2Z === Side} = Question_spec.fill_of_def 0Z; Question_spec.fill_of_def 1Z; Question_spec.fill_of_def 2Z

(* {1 Every corner begins an edge}  A ring has as many edges as corners. *)

let[@def] rec corners_in (r : ring) : t = match r with [] -> 0Z | _ :: s -> corners_in s + 1Z
let[@def] rec edges_in (l : edge list) : t = match l with [] -> 0Z | _ :: s -> edges_in s + 1Z
let rec (path_long @ total) (f : corner) (c : corner) (r : ring) : {u : unit | edges_in (path f c r) = corners_in r + 1Z} =
  path_def f c r; corners_in_def r; edges_in_def (path f c r); let none : edge list = [] in edges_in_def none; match r with [] -> () | d :: s -> path_long f d s
let (edges_as_corners @ total) (r : ring) : {u : unit | edges_in (ring_edges r) = corners_in r} =
  ring_edges_def r; corners_in_def r; edges_in_def (ring_edges r); match r with [] -> () | c :: s -> path_long c c s

(* {1 Parts on their own}  With odd and round a point is in the outline when it is in one of the parts alone. With side a part that has the point alone never takes it away. *)

let (odd_part_alone @ total) (p : part) (o : outline) (x : t) (y : t) : {u : unit | is_filled Odd (p :: o) x y === (is_filled Odd [ p ] x y || is_filled Odd o x y)} =
  let l = p :: o in let k : outline = [ p ] in let none : outline = [] in is_filled_def Odd l x y; is_filled_def Odd k x y; is_filled_def Odd o x y; in_outline_def l x y; in_outline_def k x y; in_outline_def none x y
let (round_part_alone @ total) (p : part) (o : outline) (x : t) (y : t) : {u : unit | is_filled Round (p :: o) x y === (is_filled Round [ p ] x y || is_filled Round o x y)} =
  let l = p :: o in let k : outline = [ p ] in let none : outline = [] in is_filled_def Round l x y; is_filled_def Round k x y; is_filled_def Round o x y; in_round_def l x y; in_round_def k x y; in_round_def none x y
let (side_part_adds @ total) (p : part) (o : outline) (x : t) (y : t) :
    {u : unit | let one = is_filled Side [ p ] x y in let rest = is_filled Side o x y in let all = is_filled Side (p :: o) x y in (not (one && rest) || all) && (one || rest || not all)} =
  let l = p :: o in let k : outline = [ p ] in let none : outline = [] in is_filled_def Side l x y; is_filled_def Side k x y; is_filled_def Side o x y; side_sum_def l x y; side_sum_def k x y; side_sum_def none x y
(* A plain ring without holes: with round it has the points that it goes round, however often. *)
let (round_one_ring @ total) (r : ring) (x : t) (y : t) : {u : unit | is_filled Round [ [ r ] ] x y === not (turns (ring_edges r) x y = 0Z)} =
  let p : part = [ r ] in let o : outline = [ p ] in let none : outline = [] in let no : part = [] in is_filled_def Round o x y; in_round_def o x y; in_round_def none x y; still_def no x y
