(* The questions, and their outlines and positions: how a line of the input says them, how many things they are, and which of them are in range. Sections 1 and 7 of rule_2.md. Definition,
   and shared by both statements. The corners are those of native/overlaps, whole numbers of 10^-15 degree. *)
open Bigint
open Word_spec

type ring = Area_spec.corner list
type part = ring list
type outline = part list

(* {1 The questions}  Section 2: [source] is 0 for column, 1 for each and 2 for drawn. The stored areas are a list of their own, one for each watershed. *)
type sheds = { source : t; least : t; lands : outline option list; stored : t option list }
(* Section 3: [pick] is 0 for largest and 1 for first, [among] is 0 for chosen and 1 for all. *)
type shed = { number : t; land_ : outline }
type village = { pick : t; among : t; sheds : shed list; homes : Area_spec.corner option list; wells : Area_spec.corner option list }

let[@def] rec many : ('a : immutable_data). 'a list @ immutable total -> t = fun l -> match l with [] -> 0Z | _ :: r -> 1Z + many r

(* {1 Writing}  The words of a thing, and behind them [l]. A list is how many it has and then each of them. *)

let[@def] rec put_corners (r : ring) (l : word list) : word list = match r with [] -> l | c :: s -> Word (Some c.Area_spec.x) :: Word (Some c.Area_spec.y) :: put_corners s l
let[@def] rec put_rings (p : part) (l : word list) : word list = match p with [] -> l | r :: s -> Word (Some (many r)) :: put_corners r (put_rings s l)
let[@def] rec put_parts (o : outline) (l : word list) : word list = match o with [] -> l | p :: s -> Word (Some (many p)) :: put_rings p (put_parts s l)
let[@def] put_outline (o : outline) (l : word list) : word list = Word (Some (many o)) :: put_parts o l
(* An outline that is not there is the mark alone, and so is a position. *)
let[@def] put_land (o : outline option) (l : word list) : word list = match o with None -> Word None :: l | Some o -> put_outline o l
let[@def] put_place (p : Area_spec.corner option) (l : word list) : word list = match p with None -> Word None :: l | Some c -> Word (Some c.Area_spec.x) :: Word (Some c.Area_spec.y) :: l

(* {1 Size}  Each part, each ring and each corner is one. *)

let[@def] rec part_size (p : part) : t = match p with [] -> 0Z | r :: s -> 1Z + many r + part_size s
let[@def] rec land_size (o : outline) : t = match o with [] -> 0Z | p :: s -> 1Z + part_size p + land_size s

(* {1 Range} *)

let[@def] in_ (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] is_place (c : Area_spec.corner) : bool = in_ (-180_000_000_000_000_000Z) c.Area_spec.x 180_000_000_000_000_000Z && in_ (-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z
let[@def] rec ring_fits (r : ring) : bool = match r with [] -> true | c :: s -> is_place c && ring_fits s
let[@def] rec part_fits (p : part) : bool = match p with [] -> true | r :: s -> ring_fits r && part_fits s
let[@def] rec land_fits (o : outline) : bool = match o with [] -> true | p :: s -> part_fits p && land_fits s
let[@def] is_area (v : t option) : bool = match v with None -> true | Some v -> in_ 0Z v 100_000_000_000_000_000Z
