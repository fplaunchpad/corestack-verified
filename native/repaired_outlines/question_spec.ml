(* The answer to a line: that of its question, a reason alone when the question is refused, or 2 alone when the line says none. Definition. *)
open Bigint
open Word_spec
open Land_spec
open Asked_form
open Edge_spec

(* {1 The outline}  in the words of native/shapes. *)

let[@def] corner_of (c : Area_spec.corner) : In_shapes.Shape_spec.corner = { In_shapes.Shape_spec.x = c.Area_spec.x; y = c.Area_spec.y }
let[@def] rec ring_of (r : ring) : In_shapes.Shape_spec.ring = match r with [] -> [] | c :: s -> corner_of c :: ring_of s
let[@def] rec part_of (p : part) : In_shapes.Shape_spec.part = match p with [] -> [] | r :: s -> ring_of r :: part_of s
let[@def] rec shape_of (o : outline) : In_shapes.Shape_spec.outline = match o with [] -> [] | p :: s -> part_of p :: shape_of s
let[@def] fill_of (fill : t) : In_shapes.Shape_spec.fill = if fill = 0Z then In_shapes.Shape_spec.Odd else if fill = 1Z then In_shapes.Shape_spec.Round else In_shapes.Shape_spec.Side

(* {1 The answer}  For each outline its reason, how many edges it has, and the edges, each with its two corners: longitude and latitude, each a number above and one
   below the line. *)

let[@def] corner_out (p : point) (l : t option list) : t option list =
  Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: l
let[@def] rec edges_out (e : arrow list) (l : t option list) : t option list = match e with [] -> l | a :: r -> corner_out a.from_ (corner_out a.to_ (edges_out r l))
(* 1 for an outline that is not there, and 2 for one that has no edge, and so no area. *)
let[@def] outline_out (fill : In_shapes.Shape_spec.fill) (o : outline option) (l : t option list) : t option list =
  match o with
  | None -> Some 1Z :: Some 0Z :: l
  | Some o -> let e = repaired fill (shape_of o) in Some (match e with [] -> 2Z | _ -> 0Z) :: Some (length e) :: edges_out e l
let[@def] rec outlines_out (fill : In_shapes.Shape_spec.fill) (l : outline option list) : t option list = match l with [] -> [] | o :: r -> outline_out fill o (outlines_out fill r)

(* {1 What is refused}  11 Argument, 12 Size and 13 Range, the first that holds, and 0 for none. *)

let[@def] rec lands_size (l : outline option list) : t = match l with [] -> 0Z | o :: r -> (match o with None -> 0Z | Some o -> land_size o) + lands_size r
let[@def] rec lands_in (l : outline option list) : bool = match l with [] -> true | o :: r -> (match o with None -> true | Some o -> land_fits o) && lands_in r
let[@def] refusal (q : question) : t =
  if not (in_ 0Z q.fill 2Z) then 11Z else if not (many q.lands <= 1_000_000Z && lands_size q.lands <= 100_000_000Z) then 12Z else if not (lands_in q.lands) then 13Z else 0Z
let[@def] answered (q : question) : t option list = let why = refusal q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: outlines_out (fill_of q.fill) q.lands
let[@def] reply (l : word list) : t option list = match Reading.question_in l with Question q -> answered q | Nothing -> Cell_spec.refuse 2Z
