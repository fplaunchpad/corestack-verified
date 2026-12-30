(* The questions of rule_2.md and how a line says them. Definition, and shared by both statements: [asked] is the format, and the laws of reading_laws.ml say that a
   line has a question exactly when it is written like this for it. *)
open Bigint
open Word_spec
open Land_spec
open Areas_spec
open Villages_spec

type question = Areas of sheds | Villages of village
(* What a line says: a question, or none. *)
type said = Nothing | Question of question

let[@def] rec put_lands (n : outline option list) (l : word list) : word list = match n with [] -> l | o :: r -> put_land o (put_lands r l)
let[@def] rec put_values (n : t option list) (l : word list) : word list = match n with [] -> l | v :: r -> Word v :: put_values r l
let[@def] rec put_sheds (n : shed list) (l : word list) : word list = match n with [] -> l | w :: r -> Word (Some w.number) :: put_outline w.land_ (put_sheds r l)
let[@def] rec put_places (n : Area_spec.corner option list) (l : word list) : word list = match n with [] -> l | p :: r -> put_place p (put_places r l)
(* The words of a question. The first is the section of the rule. *)
let[@def] asked (q : question) : word list =
  match q with
  | Areas s -> Word (Some 2Z) :: Word (Some s.source) :: Word (Some s.least) :: Word (Some (many s.lands)) :: put_lands s.lands (Word (Some (many s.stored)) :: put_values s.stored [])
  | Villages v ->
    Word (Some 3Z) :: Word (Some v.pick) :: Word (Some v.among) :: Word (Some (many v.sheds)) :: put_sheds v.sheds (Word (Some (many v.homes)) :: put_places v.homes (Word (Some (many v.wells)) :: put_places v.wells []))
