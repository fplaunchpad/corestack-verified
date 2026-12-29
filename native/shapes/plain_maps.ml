(* The second statement, sections 2 to 4: the numbers of the answer. *)
open Bigint
open Shape_spec
open Map_spec
open Plain

let[@def] rec behind (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: behind rest b
let[@def] yes (b : bool) : t = if b then 1Z else 0Z
(* A number that can be missing: 1 and the number, or 0. *)
let[@def] perhaps (v : t option) : t list = match v with None -> [ 0Z ] | Some v -> [ 1Z; v ]
let[@def] counted (l : t list) : t list = amount l :: l

(* {1 Section 2} *)

let[@def] square_cm (kx : t) (ky : t) (fill : fill) (but : fill option) (o : outline) : t = Cell_spec.in_cm2 kx ky (Cell_spec.area_sum fill but (Cell_spec.cells_of o))
let[@def] rec points_there (fill : fill) (o : outline) (l : corner list) : t list = match l with [] -> [] | c :: rest -> yes (is_there fill o c.x c.y) :: points_there fill o rest
let[@def] repair_told (fill : fill) (kx : t) (ky : t) (o : outline) (l : corner list) : t list =
  behind [ square_cm kx ky fill None o; square_cm kx ky Odd (Some fill) o; square_cm kx ky fill (Some Odd) o; yes (Cell_spec.all_alike (Cell_spec.cells_of o)) ] (points_there fill o l)

(* {1 Section 3} *)

(* Not out for want of an outline or an area. *)
let[@def] is_measured (s : shape) : bool = match s.drawn with None -> false | Some v -> v <> 0Z
let[@def] rec has_column (l : shape list) : bool = match l with [] -> false | s :: rest -> if is_measured s && (match s.stored with None -> false | Some _ -> true) then true else has_column rest
(* The area by which a shape is judged; [all] is the whole list. *)
let[@def] measure (source : source) (all : shape list) (s : shape) : t option =
  match source with Drawn -> s.drawn | Each -> (match s.stored with Some v -> Some v | None -> s.drawn) | Column -> if has_column all then s.stored else s.drawn
let[@def] why_out (source : source) (limit : t) (all : shape list) (s : shape) : t =
  if (match s.drawn with None -> true | Some _ -> false) then 1Z else if not (is_measured s) then 2Z
  else match measure source all s with None -> 3Z | Some v -> if limit < v then 0Z else 4Z
let[@def] area_given (source : source) (all : shape list) (s : shape) : t option = if is_measured s then measure source all s else None
let[@def] rec numbers_left (source : source) (limit : t) (all : shape list) (i : t) (l : shape list) : t list =
  match l with [] -> [] | s :: rest -> let later = numbers_left source limit all (i + 1Z) rest in if why_out source limit all s = 0Z then i :: later else later
let[@def] rec each_told (source : source) (limit : t) (all : shape list) (l : shape list) : t list = match l with [] -> [] | s :: rest -> why_out source limit all s :: behind (perhaps (area_given source all s)) (each_told source limit all rest)
let[@def] remain_told (source : source) (limit : t) (l : shape list) : t list = behind (counted (numbers_left source limit l 1Z l)) (each_told source limit l l)

(* {1 Section 4} *)

(* The square of the pixel in row [r] from the north and column [c] from the west. *)
let[@def] square_of (m : map) (r : t) (c : t) : box = let west = m.x0 + c * m.dx in let north = m.y0 - r * m.dy in { west = west; east = west + m.dx; south = north - m.dy; north = north }
let[@def] rec some_near (b : body) (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> if is_near b.kx b.ky b.grow 2Z e x y then true else some_near b rest x y
let[@def] rec some_enters (l : edge list) (q : box) : bool = match l with [] -> false | e :: rest -> if enters e q then true else some_enters rest q
(* Twice the centre is the sum of the sides, so it is asked for in the outline taken twice. *)
let[@def] is_taken (b : body) (o : outline) (q : box) : bool =
  let x = q.west + q.east in let y = q.south + q.north in
  if by_odd (outline_times 2Z o) x y then true
  else match b.take with Centre -> if b.size < b.small && 0Z < b.grow then some_near b (all_edges o) x y else false | Touched -> some_enters (all_edges o) q
let[@def] rec taken_in_row (b : body) (o : outline) (m : map) (r : t) (c : t) (l : t option list) (more : t option list) : t option list =
  match l with [] -> more | v :: rest -> let later = taken_in_row b o m r (c + 1Z) rest more in if is_taken b o (square_of m r c) then v :: later else later
(* The values of all pixels that are taken, from the north and in a row from the west. *)
let[@def] rec taken_values (b : body) (o : outline) (m : map) (r : t) (l : t option list list) : t option list = match l with [] -> [] | row :: rest -> taken_in_row b o m r 0Z row (taken_values b o m (r + 1Z) rest)
let[@def] rec known_ones (l : t option list) : t list = match l with [] -> [] | v :: rest -> (match v with None -> known_ones rest | Some v -> v :: known_ones rest)
let[@def] rec no_more_than (v : t) (l : t list) : bool = match l with [] -> true | w :: rest -> if v < w then false else no_more_than v rest
(* The first value that no other one is above. *)
let[@def] rec greatest (l : t list) : t option = match l with [] -> None | v :: rest -> if no_more_than v rest then Some v else greatest rest
let[@def] map_told (b : body) (o : outline) (m : map) : t list = let l = taken_values b o m 0Z m.rows in let known = known_ones l in behind (perhaps (greatest known)) [ amount l; amount known ]
let[@def] pixels_told (b : body) (m : map) (n : map) (o : outline) : t list = behind (map_told b o m) (map_told b o n)
