(* Sections 2 to 4 of the rule: the answer for a repaired shape, for a list of areas, and for the pixels of a map. Definition. *)
open Bigint
open Shape_spec
open Cell_spec

let[@def] bit (b : bool) : t = if b then 1Z else 0Z

(* {1 Section 2} *)

let[@def] rec points_in (fill : fill) (o : outline) (l : corner list) : t list = match l with [] -> [] | c :: rest -> bit (is_filled fill o c.x c.y) :: points_in fill o rest
let[@def] area_of (fill : fill) (but : fill option) (kx : t) (ky : t) (o : outline) : t = in_cm2 kx ky (area_sum fill but (cells_of o))
(* The area, what was lost and what was added, whether the three ways are the same, and then each point. *)
let[@def] repaired (fill : fill) (kx : t) (ky : t) (o : outline) (l : corner list) : t list =
  area_of fill None kx ky o :: area_of Odd (Some fill) kx ky o :: area_of fill (Some Odd) kx ky o :: bit (all_alike (cells_of o)) :: points_in fill o l

(* {1 Section 3} *)

type source = Column | Each | Drawn
type shape = { drawn : t option; stored : t option }
(* Some shape with an area has a stored one. *)
let[@def] rec some_stored (l : shape list) : bool =
  match l with [] -> false | s :: rest -> (match s.drawn, s.stored with Some v, Some _ -> v <> 0Z || some_stored rest | _ -> some_stored rest)
type verdict = { reason : t; area : t option }
let[@def] judged (source : source) (column : bool) (limit : t) (s : shape) : verdict =
  match s.drawn with
  | None -> { reason = 1Z; area = None }
  | Some v ->
    if v = 0Z then { reason = 2Z; area = None }
    else
      let area = match source with Drawn -> Some v | Each -> (match s.stored with None -> Some v | Some _ -> s.stored) | Column -> if column then s.stored else Some v in
      match area with None -> { reason = 3Z; area = area } | Some a -> { reason = (if a <= limit then 4Z else 0Z); area = area }
let[@def] rec judged_all (source : source) (column : bool) (limit : t) (l : shape list) : verdict list =
  match l with [] -> [] | s :: rest -> judged source column limit s :: judged_all source column limit rest
(* The numbers of those with the reason 0, from [i] on. *)
let[@def] rec remaining (i : t) (l : verdict list) : t list = match l with [] -> [] | v :: rest -> if v.reason = 0Z then i :: remaining (i + 1Z) rest else remaining (i + 1Z) rest

(* {1 Section 4} *)

type take = Centre | Touched
type map = { x0 : t; y0 : t; dx : t; dy : t; rows : t option list list }
type body = { kx : t; ky : t; size : t; grow : t; small : t; take : take }
let[@def] margin (b : body) : t = if b.size < b.small then b.grow else 0Z
(* Pixel ([r], [c]) is taken. Its centre is at (x / 2, y / 2). *)
let[@def] takes (b : body) (o : outline) (m : map) (r : t) (c : t) : bool =
  let x = 2Z * m.x0 + (2Z * c + 1Z) * m.dx in let y = 2Z * m.y0 - (2Z * r + 1Z) * m.dy in
  in_outline (outline_times 2Z o) x y
  || (match b.take with
      | Centre -> let g = margin b in 0Z < g && one_near b.kx b.ky g 2Z (all_edges o) x y
      | Touched -> one_enters (all_edges o) { west = m.x0 + c * m.dx; east = m.x0 + (c + 1Z) * m.dx; south = m.y0 - (r + 1Z) * m.dy; north = m.y0 - r * m.dy })
type found = { best : t option; taken : t; known : t }
let[@def] largest_of (p : t option) (q : t option) : t option = match p, q with None, _ -> q | _, None -> p | Some a, Some b -> if a < b then q else p
let[@def] with_pixel (taken : bool) (v : t option) (f : found) : found =
  if taken then { best = largest_of v f.best; taken = f.taken + 1Z; known = (match v with None -> f.known | Some _ -> f.known + 1Z) } else f
let[@def] rec row_found (b : body) (o : outline) (m : map) (r : t) (c : t) (l : t option list) (f : found) : found =
  match l with [] -> f | v :: rest -> with_pixel (takes b o m r c) v (row_found b o m r (c + 1Z) rest f)
let[@def] rec rows_found (b : body) (o : outline) (m : map) (r : t) (l : t option list list) : found =
  match l with [] -> { best = None; taken = 0Z; known = 0Z } | row :: rest -> row_found b o m r 0Z row (rows_found b o m (r + 1Z) rest)
let[@def] map_found (b : body) (o : outline) (m : map) : found = rows_found b o m 0Z m.rows
