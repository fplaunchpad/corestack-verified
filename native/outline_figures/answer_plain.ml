(* Words for the laws about the answers: one thing of a list by its number, counted from 1, and an outline with one thing more. A thing that the list does not have, or a number
   at which nothing can be put, gives None. *)
open Bigint
open Land_spec
open Towns_spec

(* {1 Places} *)

let[@def] rec place_at (i : t) (l : Area_spec.corner option list) : Area_spec.corner option option = match l with [] -> None | p :: r -> if i = 1Z then Some p else place_at (i - 1Z) r
let[@def] with_axis (axis : t) (q : towns) : towns = { axis; region = q.region; places = q.places }
let[@def] with_region (l : outline list) (q : towns) : towns = { axis = q.axis; region = l; places = q.places }

(* {1 One part, hole or corner more} *)

(* The new part has the number [i]. *)
let[@def] rec with_part (i : t) (p : part) (o : outline) : outline option =
  if i = 1Z then Some (p :: o) else match o with [] -> None | q :: r -> (match with_part (i - 1Z) p r with None -> None | Some m -> Some (q :: m))
(* The new ring has the number [i] in its part. *)
let[@def] rec with_ring (i : t) (h : ring) (p : part) : part option =
  if i = 1Z then Some (h :: p) else match p with [] -> None | r :: s -> (match with_ring (i - 1Z) h s with None -> None | Some m -> Some (r :: m))
(* A hole more in part [j]: the first ring of a part is no hole. *)
let[@def] rec with_hole (j : t) (i : t) (h : ring) (o : outline) : outline option =
  match o with
  | [] -> None
  | p :: s ->
    if j = 1Z then (if i <= 1Z then None else match with_ring i h p with None -> None | Some q -> Some (q :: s))
    else (match with_hole (j - 1Z) i h s with None -> None | Some m -> Some (p :: m))
(* The same in watershed [w] of a region. *)
let[@def] rec region_with_part (w : t) (i : t) (p : part) (l : outline list) : outline list option =
  match l with
  | [] -> None
  | o :: r -> if w = 1Z then (match with_part i p o with None -> None | Some m -> Some (m :: r)) else (match region_with_part (w - 1Z) i p r with None -> None | Some m -> Some (o :: m))
let[@def] rec region_with_hole (w : t) (j : t) (i : t) (h : ring) (l : outline list) : outline list option =
  match l with
  | [] -> None
  | o :: r -> if w = 1Z then (match with_hole j i h o with None -> None | Some m -> Some (m :: r)) else (match region_with_hole (w - 1Z) j i h r with None -> None | Some m -> Some (o :: m))
(* The corner [c] behind the corner number [i]. *)
let[@def] rec with_corner (i : t) (c : Area_spec.corner) (r : ring) : ring option =
  match r with [] -> None | a :: s -> if i = 1Z then Some (a :: c :: s) else (match with_corner (i - 1Z) c s with None -> None | Some m -> Some (a :: m))
let[@def] rec corner_at (i : t) (r : ring) : Area_spec.corner option = match r with [] -> None | a :: s -> if i = 1Z then Some a else corner_at (i - 1Z) s
(* The one that follows the corner number [i], and [first] behind the last. *)
let[@def] rec corner_behind (first : Area_spec.corner) (i : t) (r : ring) : Area_spec.corner = match r with [] -> first | _ :: s -> if i = 1Z then (match s with [] -> first | b :: _ -> b) else corner_behind first (i - 1Z) s

(* {1 The same parts} *)

(* The outline without the first part that is [p]. *)
let[@def] rec without (p : part) (o : outline) : outline option @ ghost = ghost_ (
  match o with [] -> None | q :: r -> if q === p then Some r else (match without p r with None -> None | Some m -> Some (q :: m)))
(* Each part of the one is in the other, as often as here, in any order. *)
let[@def] rec same_parts (o : outline) (l : outline) : bool @ ghost = ghost_ (
  match o with [] -> (match l with [] -> true | _ :: _ -> false) | p :: r -> (match without p l with None -> false | Some m -> same_parts r m))

(* {1 A rectangle} *)

let[@def] rectangle (west : t) (south : t) (east : t) (north : t) : ring =
  [ { Area_spec.x = west; y = south }; { Area_spec.x = east; y = south }; { Area_spec.x = east; y = north }; { Area_spec.x = west; y = north } ]

(* {1 Section 3} *)

let[@def] with_stored (area : t) (v : t option) (q : Round_spec.basin) : Round_spec.basin = { Round_spec.area; rim = q.Round_spec.rim; stored = v }
