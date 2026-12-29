(* Cleaning a text, section 1 of the rule, step by step. Definition. A text is the list of the numbers of its characters. *)
open Form_spec

let[@def] small (c : int) : int = if 65 <= c && c <= 90 then c + 32 else c
let[@def] rec small_letters (l : int list) : int list = match l with [] -> [] | c :: later -> small c :: small_letters later
(* Hyphen, underscore, tab, line end and carriage return. *)
let[@def] is_gap (c : int) : bool = c = 45 || c = 95 || c = 9 || c = 10 || c = 13
let[@def] rec gaps_to_spaces (l : int list) : int list = match l with [] -> [] | c :: later -> (if is_gap c then 32 else c) :: gaps_to_spaces later
let[@def] rec no_front (l : int list) : int list = match l with [] -> [] | c :: later -> if c = 32 then no_front later else l
let[@def] rec only_spaces (l : int list) : bool = match l with [] -> true | c :: later -> c = 32 && only_spaces later
let[@def] rec no_end (l : int list) : int list = match l with [] -> [] | c :: later -> if only_spaces l then [] else c :: no_end later
(* Of several spaces in a row the last one stays. *)
let[@def] rec one_space (l : int list) : int list =
  match l with [] -> [] | c :: later -> if c = 32 && (match later with [] -> false | d :: _ -> d = 32) then one_space later else c :: one_space later
let[@def] clean (l : int list) : int list = one_space (no_end (no_front (gaps_to_spaces (small_letters l))))

let[@def] is_empty (l : int list) : bool = match l with [] -> true | _ -> false
let[@def] blank (r : row) : bool = match r with None -> true | Some l -> is_empty (clean l)
let[@def] rec same_letters (a : int list) (b : int list) : bool =
  match a with [] -> is_empty b | c :: a -> (match b with [] -> false | d :: b -> c = d && same_letters a b)
let[@def] same_name (r : row) (s : row) : bool = match r with None -> false | Some a -> (match s with None -> false | Some b -> same_letters (clean a) (clean b))
