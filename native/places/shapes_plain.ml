(* Points, outlines, shares and regions a second time. A point in an outline is counted by its edges, two at a time from the list of corners, and no
   function of the definition is used. Two edges that meet are those of ../near/number_spec.ml, and an area is that of ../overlaps/area_spec.ml. *)
open Form_spec

let[@def] big (v : int) : Bigint.t = Bigint.of_int v

(* {1 In} *)

(* The side from [a] to [b] counts for [p]: one end is strictly north of [p] and the other is not, and at the height of [p] the side is strictly east. *)
let[@def] counts (p : corner) (a : corner) (b : corner) : bool =
  let less = Bigint.( < ) in let minus = Bigint.sub in
  let way = minus (Bigint.mul (minus (big p.x) (big a.x)) (minus (big b.y) (big a.y))) (Bigint.mul (minus (big p.y) (big a.y)) (minus (big b.x) (big a.x))) in
  if p.y < b.y && a.y <= p.y then less way 0Z else if p.y < a.y && b.y <= p.y then less 0Z way else false
(* The corners of a ring from the second on, and the first behind them: where each side ends. *)
let[@def] rec turned (l : corner list) (first : corner) : corner list = match l with [] -> [ first ] | q :: later -> q :: turned later first
let[@def] ends (r : corner list) : corner list = match r with [] -> [] | a :: later -> turned later a
let[@def] rec how_many (p : corner) (from : corner list) (upto : corner list) : Bigint.t =
  match from with [] -> 0Z | a :: from -> (match upto with [] -> 0Z | b :: upto -> Bigint.add (how_many p from upto) (if counts p a b then 1Z else 0Z))
let[@def] odd (n : Bigint.t) : bool = Bigint.equal (Bigint.modulo n 2Z) 1Z
let[@def] rec rings_with (p : corner) (l : corner list list) : Bigint.t = match l with [] -> 0Z | r :: later -> Bigint.add (rings_with p later) (if odd (how_many p r (ends r)) then 1Z else 0Z)
let[@def] rec is_in (p : corner) (o : outline) : bool = match o with [] -> false | l :: later -> odd (rings_with p l) || is_in p later

(* {1 Touch} *)

type side = { a : corner; b : corner }
let[@def] rec between (from : corner list) (upto : corner list) (rest : side list) : side list =
  match from with [] -> rest | a :: from -> (match upto with [] -> rest | b :: upto -> { a; b } :: between from upto rest)
let[@def] rec ring_sides (l : corner list list) (rest : side list) : side list = match l with [] -> rest | r :: later -> between r (ends r) (ring_sides later rest)
let[@def] rec sides (o : outline) : side list = match o with [] -> [] | l :: later -> ring_sides l (sides later)

let[@def] lies_on (p : corner) (s : side) : bool = Number_spec.on_side (big p.x) (big p.y) (big s.a.x) (big s.a.y) (big s.b.x) (big s.b.y)
(* The two sides have a point in common: they cross, or an end of one lies on the other. *)
let[@def] common (s : side) (t : side) : bool =
  lies_on t.a s || lies_on t.b s || lies_on s.a t || lies_on s.b t
  || Number_spec.crossing (big s.a.x) (big s.a.y) (big s.b.x) (big s.b.y) (big t.a.x) (big t.a.y) (big t.b.x) (big t.b.y)
let[@def] rec some_common (s : side) (l : side list) : bool = match l with [] -> false | t :: later -> some_common s later || common s t
let[@def] rec some_pair (l : side list) (m : side list) : bool = match l with [] -> false | s :: later -> some_pair later m || some_common s m
let[@def] rec some_corner_in (l : side list) (o : outline) : bool = match l with [] -> false | s :: later -> some_corner_in later o || is_in s.a o
let[@def] touching (o : outline) (r : outline) : bool = some_corner_in (sides r) o || some_corner_in (sides o) r || some_pair (sides o) (sides r)
let[@def] rec some_side_with (p : corner) (l : side list) : bool = match l with [] -> false | s :: later -> some_side_with p later || lies_on p s
let[@def] point_touching (p : corner) (o : outline) : bool = some_side_with p (sides o) || is_in p o

(* {1 Areas and shares}  [size_of] is the area of an outline, and [both] the area that two have in common: fractions [n] / [d] in 1 / 100,000 of a square
   degree. *)

let[@def] at (p : corner) : Area_spec.corner = { Area_spec.x = big p.x; y = big p.y }
let[@def] rec ring_at (l : corner list) : Area_spec.corner list = match l with [] -> [] | p :: later -> at p :: ring_at later
let[@def] rec rings_at (l : corner list list) : Area_spec.corner list list = match l with [] -> [] | r :: later -> ring_at r :: rings_at later
let[@def] rec parts_at (l : outline) : Area_spec.corner list list list = match l with [] -> [] | p :: later -> rings_at p :: parts_at later
let[@def] hundredth (u : unit) : Bigint.t = 10_000_000_000_000Z
let[@def] sound (f : Area_spec.fraction) : Area_spec.fraction = if Bigint.( <= ) f.Area_spec.d 0Z || Bigint.( < ) f.Area_spec.n 0Z then { Area_spec.n = 0Z; d = 1Z } else f
let[@def] size_of (o : outline) : Area_spec.fraction = sound (Area_spec.area Area_spec.Degrees (hundredth ()) (parts_at o))
let[@def] both (o : outline) (r : outline) : Area_spec.fraction = sound (Area_spec.shared Area_spec.Degrees (hundredth ()) (parts_at o) (parts_at r))
let[@def] is_some (f : Area_spec.fraction) : bool = Bigint.( <= ) 1Z f.Area_spec.n
let[@def] is_more (f : Area_spec.fraction) (g : Area_spec.fraction) : bool = Bigint.( < ) 0Z (Bigint.sub (Bigint.mul f.Area_spec.n g.Area_spec.d) (Bigint.mul g.Area_spec.n f.Area_spec.d))

type cell = Shape_spec.cell
let[@def] is_missing (c : cell) : bool = match c with Shape_spec.M -> true | Shape_spec.N _ -> false
let[@def] says (c : cell) (v : Bigint.t) : bool = match c with Shape_spec.M -> false | Shape_spec.N w -> Bigint.equal w v
(* a / b - 1/2 < v <= a / b + 1/2. *)
let[@def] is_nearest (a : Bigint.t) (b : Bigint.t) (v : Bigint.t) : bool =
  let twice = Bigint.mul 2Z (Bigint.mul b v) in Bigint.( <= ) twice (Bigint.add (Bigint.mul 2Z a) b) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))
(* [f] / [g] in millionths. *)
let[@def] is_share (c : cell) (f : Area_spec.fraction) (g : Area_spec.fraction) : bool =
  match c with
  | Shape_spec.M -> Bigint.equal g.Area_spec.n 0Z
  | Shape_spec.N v -> not (Bigint.equal g.Area_spec.n 0Z) && is_nearest (Bigint.mul 1_000_000Z (Bigint.mul f.Area_spec.n g.Area_spec.d)) (Bigint.mul f.Area_spec.d g.Area_spec.n) v

(* {1 Regions} *)

let[@def] rec onto (a : outline) (b : outline) : outline = match a with [] -> b | p :: later -> p :: onto later b
let[@def] parts_of (h : line) : outline = match h.place with Nowhere -> [] | At _ -> [] | Shape o -> o
let[@def] has (v : int) (h : line) : bool = match h.number with Some n -> n = v | None -> false
(* All parts of all lines with the number [v]. *)
let[@def] rec land_of (v : int) (l : line list) : outline = match l with [] -> [] | h :: later -> onto (if has v h then parts_of h else []) (land_of v later)
(* The smallest number of a line that is above [low]. From one to the next these are all numbers, each once and in growing order. *)
let[@def] rec after (low : int) (l : line list) : int option =
  match l with
  | [] -> None
  | h :: later ->
    (match h.number with
     | None -> after low later
     | Some v -> if v <= low then after low later else (match after low later with None -> Some v | Some w -> if w < v then Some w else Some v))
(* How many lines have a number above [low]. *)
let[@def] rec lines_after (low : int) (l : line list) : Bigint.t =
  match l with [] -> 0Z | h :: later -> Bigint.add (lines_after low later) (match h.number with None -> 0Z | Some v -> if v <= low then 0Z else 1Z)
let rec (no_more @ total) (low : int) (v : {v : int | low <= v}) (l : line list) : {u : unit | Bigint.( <= ) (lines_after v l) (lines_after low l)} =
  lines_after_def low l; lines_after_def v l; match l with [] -> () | _ :: later -> no_more low v later
let rec (fewer @ total) (low : int) (l : line list) : {u : unit | Bigint.( <= ) 0Z (lines_after low l)
    && (match after low l with None -> true | Some v -> low < v && Bigint.( < ) (lines_after v l) (lines_after low l)) } =
  lines_after_def low l; after_def low l;
  match l with [] -> () | h :: later -> fewer low later; (match after low l with None -> () | Some v -> lines_after_def v l; no_more low v later)
