(* What is right for a line: 2 alone when no question is written like this, a reason alone when the question is refused, and else a 0 and the outlines one after the
   other. The numbers are said by the places at which they stand. What the edges of an outline are is said in edge_laws.ml, for every point of the plane. *)
open Bigint
open Word_spec
open Land_spec
open Asked_form
open Edge_spec
open Plain

(* The values from place [i] on that say one fraction, and those that say one edge. *)
let[@def] fraction_at (a : t option list) (i : t) (f : Area_spec.fraction) : bool = gives a i f.Area_spec.n && gives a (i + 1Z) f.Area_spec.d
let[@def] corner_told (a : t option list) (i : t) (p : point) : bool = fraction_at a i p.px && fraction_at a (i + 2Z) p.py
(* A ring is the number of its corners and the corners, a part the number of its rings and the rings, and before the parts stands their number. *)
let[@def] rec corners_from (a : t option list) (i : t) (r : Part_plain.ring_) : bool = match r with [] -> true | p :: s -> corner_told a i p && corners_from a (i + 4Z) s
let[@def] ring_wide (r : Part_plain.ring_) : t = 1Z + 4Z * Part_plain.corners_in r
let[@def] rec rings_wide (p : Part_plain.part_) : t = match p with [] -> 0Z | r :: s -> ring_wide r + rings_wide s
let[@def] rec parts_wide (l : Part_plain.part_ list) : t = match l with [] -> 0Z | p :: s -> 1Z + rings_wide p + parts_wide s
let[@def] ring_told (a : t option list) (i : t) (r : Part_plain.ring_) : bool = gives a i (Part_plain.corners_in r) && corners_from a (i + 1Z) r
let[@def] rec rings_from (a : t option list) (i : t) (p : Part_plain.part_) : bool = match p with [] -> true | r :: s -> ring_told a i r && rings_from a (i + ring_wide r) s
let[@def] part_told (a : t option list) (i : t) (p : Part_plain.part_) : bool = gives a i (Part_plain.rings_in p) && rings_from a (i + 1Z) p
let[@def] rec parts_from (a : t option list) (i : t) (l : Part_plain.part_ list) : bool = match l with [] -> true | p :: s -> part_told a i p && parts_from a (i + 1Z + rings_wide p) s
let[@def] parts_told (a : t option list) (i : t) (l : Part_plain.part_ list) : bool = gives a i (Part_plain.parts_in l) && parts_from a (i + 1Z) l
(* The parts of an outline that is there, or None when they are not found; how many values it has in the answer; and its reason. *)
let[@def] parts_of (fill : t) (o : outline) : Part_plain.part_ list option = Part_spec.parts_given (Question_spec.fill_of fill) (Question_spec.shape_of o)
let[@def] given_of (fill : t) (o : outline option) : Part_plain.part_ list = match o with None -> [] | Some o -> (match parts_of fill o with None -> [] | Some l -> l)
let[@def] how_wide (fill : t) (o : outline option) : t = 2Z + parts_wide (given_of fill o)
let[@def] reason_of (fill : t) (o : outline option) : t = match o with None -> 1Z | Some o -> (match parts_of fill o with None -> 3Z | Some l -> (match l with [] -> 2Z | _ :: _ -> 0Z))
let[@def] outline_told (fill : t) (a : t option list) (i : t) (o : outline option) : bool = gives a i (reason_of fill o) && parts_told a (i + 1Z) (given_of fill o)
(* From place [i] on the answer has the outlines [l] and nothing behind them. *)
let[@def] rec outlines_told (fill : t) (a : t option list) (i : t) (l : outline option list) : bool =
  match l with [] -> size a = i | o :: r -> outline_told fill a i o && outlines_told fill a (i + how_wide fill o) r

let[@def] rec some_outside (l : outline option list) : bool = match l with [] -> false | o :: r -> some_outside r || (match o with None -> false | Some o -> not (land_fits o))
let[@def] rec things_in (l : outline option list) : t = match l with [] -> 0Z | o :: r -> things_in r + (match o with None -> 0Z | Some o -> land_size o)
let[@def] why_refused (q : question) : t =
  if q.fill <> 0Z && q.fill <> 1Z && q.fill <> 2Z then 11Z else if 1_000_000Z < many q.lands || 100_000_000Z < things_in q.lands then 12Z else if some_outside q.lands then 13Z else 0Z
let[@def] right_for (q : question) (a : t option list) : bool = let why = why_refused q in if why <> 0Z then alone a why else gives a 0Z 0Z && outlines_told q.fill a 1Z q.lands
let[@def] right (l : word list) (a : t option list) : bool = match Reading.question_in l with Nothing -> alone a 2Z | Question q -> right_for q a
