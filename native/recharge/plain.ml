(* The answer to a question a second time: when each reason of refusal holds, which one is given, and what stands behind it or behind the 0 of an
   answer. The figures themselves are in stream_plain.ml, raster_plain.ml, rock_plain.ml and yield_plain.ml. *)
open Bigint
open Question_spec

let[@def] choices_of (c : asked_rock) : Rock_spec.choices = { Rock_spec.how = c.how_; skip = c.skip_; once = c.once_ }
let[@def] texts_of (c : asked_rock) : Rock_plain.texts = { Rock_plain.of_group = c.group; of_name = c.name; of_age = c.age_ }

(* Reason [why] holds, whether another one does or not. *)
let[@def] is_wrong (q : question) (why : t) : bool =
  match q with
  | Too_many (reason, _) -> why = reason
  | Lengths (g, r, s) -> Stream_plain.stream_wrong g r s why
  | Map m -> Raster_plain.map_wrong m why
  | Class c ->
    if why = 41Z then Rock_plain.rock_long (texts_of c) c.list c.may
    else if why = 42Z then Rock_plain.some_out (-1_000_000Z) 1_000_000Z c.may
    else if why = 43Z then Rock_plain.some_factor c.list
    else false
  | Yields (_, l) -> if why = 71Z then Yield_plain.is_too_long l else if why = 72Z then not (Yield_plain.none_unknown l) else false
(* The reasons of a question have numbers in the order of the rule, from this one on. *)
let[@def] first_reason (q : question) : t = match q with Too_many (reason, _) -> reason | Lengths _ -> 22Z | Map _ -> 32Z | Class _ -> 41Z | Yields _ -> 71Z
(* None of the reasons in front of [why] holds, [left] of them at most. *)
let[@def] rec none_before (q : question) (why : t) (left : t) : bool = left <= 0Z || (not (is_wrong q (why - 1Z)) && none_before q (why - 1Z) (left - 1Z))
[@@decreases if left <= 0Z then 0Z else left]
let[@def] is_refused (q : question) (why : t) : bool = is_wrong q why && none_before q why (why - first_reason q)
(* There are at most six. *)
let[@def] is_accepted (q : question) : bool = let k = first_reason q in none_before q (k + 6Z) 6Z

let[@def] is_answer (q : question) (a : t list) : bool @ ghost = ghost_ (
  match q with
  | Too_many _ -> false
  | Lengths (g, r, s) -> Stream_plain.stream_right g r s a
  | Map m -> Raster_plain.map_right m a
  | Class c -> Rock_plain.rock_right (choices_of c) (texts_of c) c.may c.list a
  | Yields (take, l) -> Yield_plain.yields_right take l a)

(* A 0 and the answer, or the reason alone, or the reason 72 and the place of the text. *)
let[@def] says (q : question) (a : t list) : bool @ ghost = ghost_ (
  match a with
  | [] -> false
  | why :: rest ->
    if why = 0Z then is_accepted q && is_answer q rest
    else is_refused q why
      && (match q, rest with
        | Yields (_, l), [ place ] -> why = 72Z && 1Z <= place && Yield_plain.is_first_unknown l place
        | _, [] -> why <> 72Z
        | _ -> false))
