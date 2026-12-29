(* Numbered outlines: all lines with one number are one region, section 2 of the rule. Definition. *)
open Form_spec

(* [first] is the place of the first line with this number, counted from 0. *)
type region = { number : int; first : int; shape : outline }
let[@def] rec joined (a : outline) (b : outline) : outline = match a with [] -> b | p :: later -> p :: joined later b
let[@def] shape_of (h : line) : outline = match h.place with Shape o -> o | _ -> []
let[@def] is_numbered (v : int) (h : line) : bool = match h.number with None -> false | Some n -> n = v
(* The parts of all lines with the number [v]. *)
let[@def] rec all_parts (v : int) (l : line list) : outline = match l with [] -> [] | h :: later -> if is_numbered v h then joined (shape_of h) (all_parts v later) else all_parts v later
let[@def] rec has_number (v : int) (l : line list) : bool = match l with [] -> false | h :: later -> is_numbered v h || has_number v later
(* The numbers, each once, in growing order. *)
let[@def] rec put_in (v : int) (l : int list) : int list = match l with [] -> [ v ] | w :: later -> if v < w then v :: l else if v = w then l else w :: put_in v later
let[@def] rec numbers_of (l : line list) : int list = match l with [] -> [] | h :: later -> (match h.number with None -> numbers_of later | Some v -> put_in v (numbers_of later))
let[@def] rec place_of (v : int) (l : line list) (i : int) : int = match l with [] -> -1 | h :: later -> if is_numbered v h then i else place_of v later (i + 1)
let[@def] rec regions_for (numbers : int list) (l : line list) : region list =
  match numbers with [] -> [] | v :: later -> { number = v; first = place_of v l 0; shape = all_parts v l } :: regions_for later l
let[@def] regions (l : line list) : region list = regions_for (numbers_of l) l
