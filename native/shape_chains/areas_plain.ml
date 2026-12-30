(* Section 2 of rule_2.md a second time: for each watershed, from its outline and its stored area, which reason and which area its two values are, and which numbers stand in
   front of them. The area of an outline is that of native/overlaps, whose value Lean proves. Of the definition nothing is used but the types of the format. [a] are the
   values of the answer behind the 0. *)
open Bigint
open Land_spec
open Land_plain
open Plain

(* {1 One watershed} *)

let[@def] hundredth (u : unit) : t = 10_000_000_000_000Z
let[@def] sound (f : Area_spec.fraction) : Area_spec.fraction = if f.Area_spec.d <= 0Z || f.Area_spec.n < 0Z then { Area_spec.n = 0Z; d = 1Z } else f
let[@def] ground (o : outline) : Area_spec.fraction = sound (Area_spec.area Area_spec.Steps (hundredth ()) o)
let[@def] has_ground (o : outline option) : bool = match o with None -> false | Some o -> 1Z <= (ground o).Area_spec.n
let[@def] is_known (v : t option) : bool = match v with None -> false | Some _ -> true
(* A watershed with ground has a stored area. *)
let[@def] rec some_column (l : outline option list) (s : t option list) : bool =
  match l with [] -> false | o :: l -> (match s with [] -> false | v :: s -> some_column l s || (has_ground o && is_known v))
(* The stored area counts, known or not, and not the drawn one. *)
let[@def] by_stored (q : sheds) (v : t option) : bool = if q.source = 0Z then some_column q.lands q.stored else if q.source = 1Z then is_known v else false
let[@def] reason_of (q : sheds) (o : outline option) (v : t option) : t =
  match o with
  | None -> 1Z
  | Some o ->
    let f = ground o in
    if f.Area_spec.n < 1Z then 2Z
    else if by_stored q v then (match v with None -> 3Z | Some v -> if q.least < v then 0Z else 4Z)
    else if q.least * f.Area_spec.d < f.Area_spec.n then 0Z else 4Z
let[@def] area_told (q : sheds) (o : outline option) (v : t option) (a : t option) : bool =
  match a with
  | None -> let r = reason_of q o v in 1Z <= r && r <= 3Z
  | Some w ->
    let r = reason_of q o v in
    (r = 0Z || r = 4Z)
    && (match o with None -> false | Some o -> if by_stored q v then (match v with None -> false | Some v -> w = v) else let f = ground o in is_nearest f.Area_spec.n f.Area_spec.d w)

(* {1 All of them} *)

(* A reason and an area for each watershed, and nothing behind them. *)
let[@def] rec pairs_told (q : sheds) (l : outline option list) (s : t option list) (a : t option list) : bool =
  match l with
  | [] -> (match a with [] -> true | _ :: _ -> false)
  | o :: l ->
    (match s with [] -> false | v :: s ->
      (match a with [] -> false | r :: a ->
        (match a with [] -> false | w :: a -> (match r with None -> false | Some r -> r = reason_of q o v) && area_told q o v w && pairs_told q l s a)))
(* From watershed [i] on: the number of each that has the reason 0, one behind the other, and then the pairs of all. *)
let[@def] rec numbers_told (q : sheds) (i : t) (l : outline option list) (s : t option list) (a : t option list) : bool =
  match l with
  | [] -> pairs_told q q.lands q.stored a
  | o :: l ->
    (match s with [] -> false | v :: s ->
      if reason_of q o v = 0Z then (match a with [] -> false | n :: a -> (match n with None -> false | Some n -> n = i) && numbers_told q (i + 1Z) l s a) else numbers_told q (i + 1Z) l s a)
let[@def] rec number_that_remain (q : sheds) (l : outline option list) (s : t option list) : t =
  match l with [] -> 0Z | o :: l -> (match s with [] -> 0Z | v :: s -> number_that_remain q l s + (if reason_of q o v = 0Z then 1Z else 0Z))
let[@def] areas_told (q : sheds) (a : t option list) : bool =
  match a with [] -> false | k :: a -> (match k with None -> false | Some k -> k = number_that_remain q q.lands q.stored) && numbers_told q 1Z q.lands q.stored a

(* {1 Refusals} *)

let[@def] bad_words (q : sheds) : bool = outside 0Z q.source 2Z || outside 0Z q.least 100_000_000_000_000_000Z
let[@def] rec things_of_all (l : outline option list) : t = match l with [] -> 0Z | o :: r -> things_of_all r + (match o with None -> 0Z | Some o -> things_of o)
let[@def] rec same_long (l : outline option list) (s : t option list) : bool = match l with [] -> (match s with [] -> true | _ :: _ -> false) | _ :: l -> (match s with [] -> false | _ :: s -> same_long l s)
let[@def] rec lands_of_list (l : outline option list) : t = match l with [] -> 0Z | _ :: r -> lands_of_list r + 1Z
let[@def] too_many (q : sheds) : bool = 1_000_000Z < lands_of_list q.lands || not (same_long q.lands q.stored) || 100_000_000Z < things_of_all q.lands
let[@def] rec one_far (l : outline option list) : bool = match l with [] -> false | o :: r -> one_far r || (match o with None -> false | Some o -> some_far o)
let[@def] rec one_outside (s : t option list) : bool = match s with [] -> false | v :: r -> one_outside r || (match v with None -> false | Some v -> outside 0Z v 100_000_000_000_000_000Z)
let[@def] out_of_range (q : sheds) : bool = one_far q.lands || one_outside q.stored
