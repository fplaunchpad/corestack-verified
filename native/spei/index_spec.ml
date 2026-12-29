(* The index, step 5 of section 5 of rule_8.md, and the answer. Definition, and also the code. *)
open Bigint
open Asked_spec
open Curve_of_spec

(* {1 The edges}  Those of the index k from 1 to [n], in order, by the sums of curve_spec.ml or from the table when a is 100 b. *)

let[@def] rec summed_edges (s : scale) (k : t) (n : t) : t list = if n < k then [] else Curve_spec.edge_by_sums ((2Z * k - 1Z) * s.b) (2Z * s.a) :: summed_edges s (k + 1Z) n
[@@decreases if n < k then 0Z else n + 1Z - k]
(* [l] is the table from k on. Behind its end the sums are taken. *)
let[@def] rec from_table (s : scale) (k : t) (n : t) (l : t list) : t list =
  if n < k then [] else match l with [] -> summed_edges s k n | v :: r -> v * 10_000_000_000_000_000Z :: from_table s (k + 1Z) n r
let[@def] edges_above (s : scale) (n : t) : t list = if s.a = 100Z * s.b then from_table s 1Z n (Table_spec.known_edges ()) else summed_edges s 1Z n
(* The edge of k is that of 1 - k with the other sign. [turned] puts them in front of [rest], the largest first. *)
let[@def] rec turned (l : t list) (rest : t list) : t list = match l with [] -> rest | v :: r -> turned r ((0Z - v) :: rest)
(* Of k from -far to far + 1. *)
let[@def] edges_of (q : question) : t list = let l = edges_above q.scale (q.far + 1Z) in turned l l

(* {1 The index of one month}  The edges [l], of k and those above it, are gone through as long as they are reached. The last that is reached is the index, and there
   is none when the next one is not missed either. *)

let[@def] rec last_reached (e : t) (k : t) (l : t list) : t option =
  match l with [] -> Some (k - 1Z) | g :: r -> if Curve_spec.is_reached g e then last_reached e (k + 1Z) r else if Curve_spec.is_missed g e then Some (k - 1Z) else None

(* The index, the reason, whether it was cut, and the number of sums in the reference. *)
type entry = { index : t option; why : t; cut : t; known : t }
let[@def] without (why : t) (m : t) : entry = { index = None; why; cut = 0Z; known = m }
let[@def] cut_at (q : question) (k : t) (m : t) : entry =
  if k < 0Z - q.far then { index = Some (0Z - q.far); why = 0Z; cut = 1Z; known = m } else if q.far < k then { index = Some q.far; why = 0Z; cut = 1Z; known = m } else { index = Some k; why = 0Z; cut = 0Z; known = m }
let[@def] entry_of (q : question) (edges : t list) (c : curve) (s : t option) : entry =
  match s with
  | None -> without 1Z c.many_
  | Some s ->
    if c.no <> 0Z then without c.no c.many_
    else if Curve_spec.r_top c.many_ s c.all c.apart c.bent <= 0Z then cut_at q (if 0Z < c.bent then 0Z - q.far - 1Z else q.far + 1Z) c.many_
    else match last_reached (Curve_spec.exponent c.many_ s c.all c.apart c.bent c.sine) (0Z - q.far) edges with Some k -> cut_at q k c.many_ | None -> without 5Z c.many_

(* {1 The answer}  For 1, 3 and 12 months: which months have an entry, of [n] in all. *)

let[@def] is_shown (k : t) (n : t) (i : t) : bool = if k = 1Z then i < n - 6Z else if k = 3Z then i < n - 6Z && i mod 3Z = 2Z else 12Z <= i && i mod 12Z = 5Z
let[@def] is_needed (k : t) (c : t) : bool = if k = 1Z then true else if k = 3Z then c mod 3Z = 2Z else c = 5Z
let[@def] no_curve (u : unit) : curve = { many_ = 0Z; all = 0Z; apart = 0Z; bent = 0Z; no = 2Z; sine = 0Z }
(* The curves of the calendar months from [c] on, those that are needed. *)
let[@def] rec curves_of (q : question) (k : t) (sums : t option list) (c : t) : curve list =
  if 12Z <= c then [] else (if is_needed k c then curve_of q c sums else no_curve ()) :: curves_of q k sums (c + 1Z)
[@@decreases if 12Z <= c then 0Z else 12Z - c]
let[@def] rec curve_at (l : curve list) (c : t) : curve = match l with [] -> no_curve () | x :: r -> if c <= 0Z then x else curve_at r (c - 1Z)
let[@def] put_entry (e : entry) (rest : t option list) : t option list = e.index :: Some e.why :: Some e.cut :: Some e.known :: rest
let[@def] rec entries_of (q : question) (edges : t list) (curves : curve list) (k : t) (n : t) (i : t) (sums : t option list) (rest : t option list) : t option list =
  match sums with
  | [] -> rest
  | s :: r -> if is_shown k n i then put_entry (entry_of q edges (curve_at curves (i mod 12Z)) s) (entries_of q edges curves k n (i + 1Z) r rest) else entries_of q edges curves k n (i + 1Z) r rest
let[@def] list_of (q : question) (edges : t list) (k : t) (rest : t option list) : t option list =
  let sums = sums_of k [] q.balance in entries_of q edges (curves_of q k sums 0Z) k (many q.balance) 0Z sums rest
let[@def] figures (q : question) : t option list = let edges = edges_of q in list_of q edges 1Z (list_of q edges 3Z (list_of q edges 12Z []))
