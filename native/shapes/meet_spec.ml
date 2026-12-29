(* Sections 5 and 7 of the rule: which outlines meet, the identifier and the villages of a body, and bodies and ponds that are joined. Definition. *)
open Bigint
open Shape_spec
open Cell_spec
open Map_spec
open Text_order

type meet = Touch | Area
let[@def] meets (how : meet) (o : outline) (p : outline) : bool = match how with Touch -> touches o p | Area -> share_area o p

(* {1 Section 5} *)

type place = { name : letters option; land_ : outline }
(* The names of the places that a body meets, in the order of the list. *)
let[@def] rec met (how : meet) (o : outline) (l : place list) : letters option list =
  match l with [] -> [] | p :: rest -> if meets how o p.land_ then p.name :: met how o rest else met how o rest
let[@def] rec length (l : letters option list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let[@def] rec nameless (l : letters option list) : t = match l with [] -> 0Z | None :: rest -> 1Z + nameless rest | Some _ :: rest -> nameless rest
let[@def] rec how_many (l : letters list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
(* The texts with a low line between two, one more, and the place of the body. *)
let[@def] rec identifier (l : letters option list) (i : t) : letters =
  match l with
  | [] -> 95Z :: decimal i []
  | n :: rest -> join (match n with None -> [] | Some n -> n) (match rest with [] -> 95Z :: decimal i [] | _ -> 95Z :: identifier rest i)
type villages = { count_ : t; without_name : t; names : t; text_ : letters option; list_ : letters }
type record = { id : letters; watersheds : t; of_villages : villages option }
let[@def] villages_of (l : letters option list) : villages =
  let names = in_order l in { count_ = length l; without_name = nameless l; names = how_many names; text_ = (match names with [] -> None | _ -> Some (with_commas names)); list_ = as_list names }
let[@def] record_of (how : meet) (watersheds : place list) (villages : place list option) (o : outline) (i : t) : record =
  let w = met how o watersheds in { id = identifier w i; watersheds = length w; of_villages = (match villages with None -> None | Some l -> Some (villages_of (met how o l))) }
let[@def] rec records (how : meet) (watersheds : place list) (villages : place list option) (l : outline list) (i : t) : record list =
  match l with [] -> [] | o :: rest -> record_of how watersheds villages o i :: records how watersheds villages rest (i + 1Z)

(* {1 Section 7}  In a pair and in a group a body is its number, from 1, and a pond is minus its number. *)

type join = Groups | Each_body
type pair = { body : t; pond : t }
let[@def] rec pairs_of (how : meet) (o : outline) (i : t) (ponds : outline list) (j : t) (more : pair list) : pair list =
  match ponds with [] -> more | p :: rest -> let later = pairs_of how o i rest (j + 1Z) more in if meets how o p then { body = i; pond = 0Z - j } :: later else later
let[@def] rec pairs (how : meet) (bodies : outline list) (i : t) (ponds : outline list) : pair list =
  match bodies with [] -> [] | o :: rest -> pairs_of how o i ponds 1Z (pairs how rest (i + 1Z) ponds)

let[@def] rec has (l : t list) (v : t) : bool = match l with [] -> false | w :: rest -> w = v || has rest v
let[@def] with_ (v : t) (l : t list) : t list = if has l v then l else v :: l
(* The pairs with an end in the group are gone through once: their ends are put into it, and the other pairs are left. *)
type sweep = { group : t list; left_ : pair list; moved : bool }
let[@def] rec swept_once (group : t list) (l : pair list) : sweep =
  match l with
  | [] -> { group = group; left_ = []; moved = false }
  | p :: rest ->
    if has group p.body || has group p.pond then begin let s = swept_once (with_ p.body (with_ p.pond group)) rest in { group = s.group; left_ = s.left_; moved = true } end
    else begin let s = swept_once group rest in { group = s.group; left_ = p :: s.left_; moved = s.moved } end
let[@def] rec many (l : pair list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many rest
let rec (many_0 @ total) (l : pair list) : {u : unit | 0Z <= many l} = many_def l; match l with [] -> () | _ :: rest -> many_0 rest
let rec (fewer @ total) (group : t list) (l : pair list) : {u : unit | let s = swept_once group l in many s.left_ <= many l && (not s.moved || many s.left_ < many l)} =
  swept_once_def group l; many_def l; many_def []; let s = swept_once group l in many_def s.left_;
  match l with [] -> () | p :: rest -> if has group p.body || has group p.pond then fewer (with_ p.body (with_ p.pond group)) rest else fewer group rest
(* Until no pair is moved. *)
let[@def] rec tied (group : t list) (l : pair list) : t list =
  let s = swept_once group l in ghost_ (fewer group l; many_0 s.left_; many_0 l); if s.moved then tied s.group s.left_ else s.group
[@@decreases many l]

type line = { bodies : t list; ponds : t list }
(* The numbers from [i] to [n] that are in the group, with [sign] before them. *)
let[@def] rec those_in (group : t list) (sign : t) (i : t) (n : t) : t list = if n < i then [] else if has group (sign * i) then i :: those_in group sign (i + 1Z) n else those_in group sign (i + 1Z) n
[@@decreases if n < i then 0Z else n - i + 1Z]
let[@def] rec has_pond (l : pair list) (j : t) : bool = match l with [] -> false | p :: rest -> p.pond = 0Z - j || has_pond rest j
(* One pond after the other that meets no body. *)
let[@def] rec single_ponds (l : pair list) (j : t) (n : t) : line list = if n < j then [] else if has_pond l j then single_ponds l (j + 1Z) n else { bodies = []; ponds = [ j ] } :: single_ponds l (j + 1Z) n
[@@decreases if n < j then 0Z else n - j + 1Z]
(* A group is given out at its lowest body. *)
let[@def] rec groups (l : pair list) (i : t) (nb : t) (np : t) : line list =
  if nb < i then single_ponds l 1Z np
  else
    let g = tied [ i ] l in let bodies = those_in g 1Z 1Z nb in let later = groups l (i + 1Z) nb np in
    match bodies with [] -> later | first :: _ -> if first = i then { bodies = bodies; ponds = those_in g (-1Z) 1Z np } :: later else later
[@@decreases if nb < i then 0Z else nb - i + 1Z]
let[@def] rec partners (l : pair list) (i : t) : t list = match l with [] -> [] | p :: rest -> if p.body = i then p.pond :: partners rest i else partners rest i
let[@def] rec each_body (l : pair list) (i : t) (nb : t) (np : t) : line list =
  if nb < i then single_ponds l 1Z np else { bodies = [ i ]; ponds = those_in (partners l i) (-1Z) 1Z np } :: each_body l (i + 1Z) nb np
[@@decreases if nb < i then 0Z else nb - i + 1Z]
let[@def] rec number_of_outlines (l : outline list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + number_of_outlines rest
let[@def] lines (how : meet) (join : join) (bodies : outline list) (ponds : outline list) : line list =
  let l = pairs how bodies 1Z ponds in let nb = number_of_outlines bodies in let np = number_of_outlines ponds in
  match join with Groups -> groups l 1Z nb np | Each_body -> each_body l 1Z nb np

(* All parts of the outlines with these numbers. *)
let[@def] rec outline_no (l : outline list) (i : t) : outline = match l with [] -> [] | o :: rest -> if i = 1Z then o else outline_no rest (i - 1Z)
let[@def] rec parts_and (o : outline) (more : outline) : outline = match o with [] -> more | p :: rest -> p :: parts_and rest more
let[@def] rec all_parts (l : outline list) (numbers : t list) (more : outline) : outline = match numbers with [] -> more | i :: rest -> parts_and (outline_no l i) (all_parts l rest more)
(* The ponds that are in more than one line. *)
let[@def] rec lines_with (l : line list) (j : t) : t = match l with [] -> 0Z | k :: rest -> (if has k.ponds j then 1Z else 0Z) + lines_with rest j
let[@def] rec shared_ponds (l : line list) (j : t) (n : t) : t list = if n < j then [] else if 1Z < lines_with l j then j :: shared_ponds l (j + 1Z) n else shared_ponds l (j + 1Z) n
[@@decreases if n < j then 0Z else n - j + 1Z]
