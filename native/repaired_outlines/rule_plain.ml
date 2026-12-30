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
let[@def] edge_told (a : t option list) (i : t) (e : arrow) : bool = fraction_at a i e.from_.px && fraction_at a (i + 2Z) e.from_.py && fraction_at a (i + 4Z) e.to_.px && fraction_at a (i + 6Z) e.to_.py
let[@def] rec edges_from (a : t option list) (i : t) (l : arrow list) : bool = match l with [] -> true | e :: r -> edge_told a i e && edges_from a (i + 8Z) r
(* The edges of an outline, and how many values it has in the answer. *)
let[@def] edges_of (fill : t) (o : outline option) : arrow list = match o with None -> [] | Some o -> repaired (Question_spec.fill_of fill) (Question_spec.shape_of o)
let[@def] how_wide (fill : t) (o : outline option) : t = 2Z + 8Z * length (edges_of fill o)
let[@def] reason_is (a : t option list) (i : t) (o : outline option) (edges : t) : bool = gives a i (match o with None -> 1Z | Some _ -> if edges = 0Z then 2Z else 0Z)
let[@def] outline_told (fill : t) (a : t option list) (i : t) (o : outline option) : bool = let l = edges_of fill o in reason_is a i o (length l) && gives a (i + 1Z) (length l) && edges_from a (i + 2Z) l
(* From place [i] on the answer has the outlines [l] and nothing behind them. *)
let[@def] rec outlines_told (fill : t) (a : t option list) (i : t) (l : outline option list) : bool =
  match l with [] -> size a = i | o :: r -> outline_told fill a i o && outlines_told fill a (i + how_wide fill o) r

let[@def] rec some_outside (l : outline option list) : bool = match l with [] -> false | o :: r -> some_outside r || (match o with None -> false | Some o -> not (land_fits o))
let[@def] rec things_in (l : outline option list) : t = match l with [] -> 0Z | o :: r -> things_in r + (match o with None -> 0Z | Some o -> land_size o)
let[@def] why_refused (q : question) : t =
  if q.fill <> 0Z && q.fill <> 1Z && q.fill <> 2Z then 11Z else if 1_000_000Z < many q.lands || 100_000_000Z < things_in q.lands then 12Z else if some_outside q.lands then 13Z else 0Z
let[@def] right_for (q : question) (a : t option list) : bool = let why = why_refused q in if why <> 0Z then alone a why else gives a 0Z 0Z && outlines_told q.fill a 1Z q.lands
let[@def] right (l : word list) (a : t option list) : bool = match Reading.question_in l with Nothing -> alone a 2Z | Question q -> right_for q a
