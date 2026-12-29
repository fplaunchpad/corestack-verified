(* The nearest facility of each class, section 8 of the rule. Definition. *)
open Bigint
open Form_spec
open Shape_spec

(* A point of the sphere, see sphere_spec.ml. *)
type spot = { a : t; b : t; c : t }
let[@def] spot (p : corner) : spot = { a = Sphere_spec.across (big p.x) (big p.y); b = Sphere_spec.along (big p.x) (big p.y); c = Sphere_spec.up (big p.y) }
let[@def] gap (p : spot) (q : spot) : t = Sphere_spec.gap p.a p.b p.c q.a q.b q.c

(* A facility of one class with a position, and the place of its line in the list, counted from 1. *)
type facility = { line : int; on : spot }
let[@def] rec of_class (k : int) (i : int) (l : line list) : facility list =
  match l with
  | [] -> []
  | h :: later ->
    (match h.place, h.number with
     | At p, Some n when Stdlib.( = ) n k -> { line = i; on = spot p } :: of_class k (Stdlib.( + ) i 1) later
     | _ -> of_class k (Stdlib.( + ) i 1) later)

(* The smallest gap. *)
let[@def] rec least (p : spot) (l : facility list) : t option =
  match l with [] -> None | f :: later -> let g = gap p f.on in (match least p later with None -> Some g | Some s -> if s < g then Some s else Some g)
(* [m] whole metres are the rounded distance as far as the bounds tell: it is not less, and not surely more. lean/Sphere.lean says what this means. *)
let[@def] is_metres (g : t) (m : t) : bool =
  0Z <= m && m <= Sphere_spec.last_metre () && (m = 0Z || Sphere_spec.beyond g (m - 1Z)) && (m = Sphere_spec.last_metre () || not (Sphere_spec.beyond g m))
(* Such a number from [low] to [high], by halves. *)
let[@def] rec search (g : t) (low : t) (high : t) : t =
  if high <= low then low else let m = (low + high) / 2Z in if Sphere_spec.beyond g m then search g (m + 1Z) high else search g low m
[@@decreases if low < high then high - low else 0Z]
(* The guess saves time. A wrong one is not taken. *)
let[@def] metres (g : t) : t = let m = Guess_spec.metres g in if is_metres g m then m else search g 0Z (Sphere_spec.last_metre ())

(* The rounded distance can be [m], when that of no facility can be less. *)
let[@def] can_be (g : t) (m : t) : bool = m = Sphere_spec.last_metre () || not (Sphere_spec.beyond g m)
let[@def] is_sure (g : t) (m : t) : bool = m = Sphere_spec.last_metre () || Sphere_spec.short g m
(* Those that can be at [m] metres. *)
let[@def] rec at_metres (p : spot) (m : t) (l : facility list) : facility list = match l with [] -> [] | f :: later -> if can_be (gap p f.on) m then f :: at_metres p m later else at_metres p m later
let[@def] rec all_sure (p : spot) (m : t) (l : facility list) : bool = match l with [] -> true | f :: later -> is_sure (gap p f.on) m && all_sure p m later

let[@def] cells (state : t) (line : t) (metres : cell) (tie : t) : cell list = [ N state; N line; metres; N tie ]
let[@def] nearest_of (p : spot) (l : facility list) : cell list =
  match least p l with
  | None -> cells 2Z 0Z M 0Z
  | Some g ->
    let m = metres g in
    let n = at_metres p m l in
    if all_sure p m n then (match n with [] -> cells 2Z 0Z M 0Z | f :: later -> cells 1Z (big f.line) (N m) (match later with [] -> 0Z | _ -> 1Z))
    else cells 4Z 0Z M 0Z

(* The facilities of the classes from [k] up to [last]. *)
let[@def] rec classes (k : int) (last : int) (l : line list) : facility list list =
  if Stdlib.( <= ) 1 k && Stdlib.( <= ) k last then of_class k 1 l :: classes (Stdlib.( + ) k 1) last l else []
[@@decreases let k : int = k in let last : int = last in if Stdlib.( <= ) 1 k && Stdlib.( <= ) k last then Stdlib.( + ) (Stdlib.( - ) last k) 1 else 0]
let[@def] rec for_spot (p : spot) (l : facility list list) (rest : cell list list) : cell list list = match l with [] -> rest | f :: later -> nearest_of p f :: for_spot p later rest
let[@def] rec for_none (l : facility list list) (rest : cell list list) : cell list list = match l with [] -> rest | _ :: later -> cells 3Z 0Z M 0Z :: for_none later rest
let[@def] rec places (l : line list) (c : facility list list) : cell list list =
  match l with [] -> [] | h :: later -> (match h.place with At p -> for_spot (spot p) c (places later c) | _ -> for_none c (places later c))
let[@def] answer (q : question) : cell list list = places q.one (classes 1 q.a q.two)
