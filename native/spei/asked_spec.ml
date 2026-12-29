(* The question of section 5 of rule_8.md and how a line says it. Definition, and shared by both statements: [written] is the format, and the laws say that
   [reading] finds the question of a line exactly when the line is [written] for it.

   What runs over a line is a loop: the values that are read are laid on a pile [front], and [onto] turns it round at the end. *)
open Bigint
open Word_spec

type scale = { a : t; b : t }
(* The reference are the years from [since] to [until]. [balance] are the months from January of the year [first] on, in thousandths of a mm. *)
type question = { first : t; since : t; until : t; least : t; scale : scale; far : t; balance : t option list }

let[@def] rec many_from (k : t) (l : ('a : immutable_data) list) : t = match l with [] -> k | _ :: r -> many_from (k + 1Z) r
let[@def] many (l : ('a : immutable_data) list) : t = many_from 0Z l
(* The pile [front], from its last to its first, and then [l]. *)
let[@def] rec onto (front : t option list) (l : t option list) : t option list = match front with [] -> l | v :: r -> onto r (v :: l)

let[@def] rec put_values (n : t option list) : word list = match n with [] -> [] | v :: r -> Word v :: put_values r
(* The words of a question. *)
let[@def] written (q : question) : word list =
  Word (Some q.first) :: Word (Some q.since) :: Word (Some q.until) :: Word (Some q.least) :: Word (Some q.scale.a) :: Word (Some q.scale.b) :: Word (Some q.far) :: put_values q.balance

let[@def] rec take_values (front : t option list) (l : word list) : t option list option =
  match l with [] -> Some (onto front []) | Word v :: r -> take_values (v :: front) r | Odd :: _ -> None
(* The question of a line, or none. *)
let[@def] reading (l : word list) : question option =
  match l with
  | Word (Some first) :: Word (Some since) :: Word (Some until) :: Word (Some least) :: Word (Some a) :: Word (Some b) :: Word (Some far) :: r ->
    (match take_values [] r with Some balance -> Some { first; since; until; least; scale = { a; b }; far; balance } | None -> None)
  | _ -> None
