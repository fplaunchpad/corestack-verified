(* Section 6 of the rule, entry 322: the distances to services, and how far the schools are, in three steps. Definition.

   A question is [6 322 far near le lh] and a table with a line for each village. A line is one bag: how many numbers, and the cells of the distances. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec

(* {1 The distance of a group}  [far] is whether the farthest of its classes counts, or the nearest. *)

type group = { far : bool; classes : t list }
let[@def] groups (u : unit) : group list =
  [ { far = true; classes = [ 1Z; 2Z; 3Z ] }; { far = false; classes = [ 4Z; 5Z; 6Z ] }; { far = true; classes = [ 7Z; 8Z ] }; { far = false; classes = [ 9Z; 10Z; 11Z ] };
    { far = true; classes = [ 12Z; 13Z; 14Z; 15Z ] }; { far = false; classes = [ 16Z; 17Z; 18Z; 19Z ] }; { far = false; classes = [ 20Z; 21Z ] }; { far = false; classes = [ 22Z ] };
    { far = false; classes = [ 23Z ] }; { far = false; classes = [ 18Z ] } ]
let[@def] rec class_at (l : figure list) (k : t) : figure = match l with [] -> missing 5Z | c :: rest -> if k <= 1Z then c else class_at rest (k - 1Z)
let[@def] rec chosen (l : figure list) (classes : t list) : figure list = match classes with [] -> [] | k :: rest -> class_at l k :: chosen l rest
(* The smallest known one, M when there is none. *)
let[@def] rec smallest (l : figure list) : t = match l with [] -> m () | c :: rest -> let r = smallest rest in if c.why <> 0Z || (r <> m () && r < c.v) then r else c.v
let[@def] distance (far : t) (near : t) (l : figure list) (g : group) : figure =
  let l = chosen l g.classes in over (gap_reason (if g.far then far else near) l) (if g.far then Rule_spec.largest l else smallest l)

(* {1 The answer} *)

let[@def] rec distances (far : t) (near : t) (l : figure list) (groups : group list) (rest : t list) : t list = match groups with [] -> rest | g :: more -> put (distance far near l g) (distances far near l more rest)
let[@def] rec known_classes (l : figure list) (groups : group list) (rest : t list) : t list = match groups with [] -> rest | g :: more -> knowns (chosen l g.classes) :: known_classes l more rest
let[@def] schools (le : t) (lh : t) (far : t) (near : t) (l : figure list) : figure =
  match groups () with e :: more -> (match more with h :: _ -> Rule_spec.schools le lh (distance far near l e) (distance far near l h) | [] -> missing 5Z) | [] -> missing 5Z
let[@def] services (l : word list) (x : line) (rest : t list) : t list =
  let cells = cells_of (Rule_spec.entries x) in let far = arg l 2Z in let near = arg l 3Z in
  distances far near cells (groups ()) (Rule_spec.put_class (schools (arg l 4Z) (arg l 5Z) far near cells) (known_classes cells (groups ()) rest))
let[@def] rec all_services (l : word list) (xs : line list) : t list = match xs with [] -> [] | x :: rest -> services l x (all_services l rest)

(* {1 A question} *)

(* The bag of a village is there, and two numbers make a cell. *)
let[@def] rec all_paired (xs : line list) : bool = match xs with [] -> true | x :: rest -> (match x.one with Blank -> false | Full l -> length l mod 2Z = 0Z) && all_paired rest
let[@def] reach_arguments (l : word list) : bool =
  not (odd_args l 2Z 6Z) && is_choice (arg l 2Z) && is_choice (arg l 3Z) && from_to 0Z (arg l 4Z) 20_015_114_000Z && from_to 0Z (arg l 5Z) 20_015_114_000Z
let[@def] rec all_complete (xs : line list) : bool = match xs with [] -> true | x :: rest -> length (Rule_spec.entries x) = 46Z && all_complete rest
let[@def] reach_sizes (xs : line list) : bool = from_to 1Z (how_many xs) 100_000Z && all_complete xs
let[@def] rec distances_right (xs : line list) : bool = match xs with [] -> true | x :: rest -> cells_right 0Z 20_015_114_000Z (cells_of (Rule_spec.entries x)) && distances_right rest
let[@def] reach_ranges (xs : line list) : bool = none_odd xs && distances_right xs
let[@def] reach_reply (l : word list) : t list =
  match tables_behind 6Z [ { g = 0Z; h = 1Z } ] l with
  | Tables [ Lines xs ] when all_paired xs -> let why = reason (reach_arguments l) (reach_sizes xs) (reach_ranges xs) in if why <> 0Z then [ why ] else 0Z :: all_services l xs
  | _ -> [ 2Z ]
