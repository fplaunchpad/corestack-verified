(* The whole answer a second time: what its lines have to be, and with which characters they are written. *)
open Form_spec
open Shapes_plain

let[@def] section_answers (q : question) (a : cell list list) : bool =
  let s = q.section in
  if s = 3 then Tehsil_plain.answers q a else if s = 4 then Site_plain.answers q.a q.one q.two a else if s = 5 then Within_plain.works_answers q.one q.two a
  else if s = 6 then Within_plain.facilities_answers q.one q.two a else if s = 7 then Middle_plain.answers q.one a else if s = 8 then Nearest_plain.answers q.a q.two q.one a
  else Group_plain.answers (q.a = 1) (q.b = 1) q.one q.two a
let[@def] alone (l : cell list) (v : Bigint.t) : bool = match l with [] -> false | c :: more -> says c v && (match more with [] -> true | _ -> false)
let[@def] nothing_more (a : cell list list) : bool = match a with [] -> true | _ -> false
(* The first line is 1 for numbers that are no question, the reason of the refusal, or 0. Lines for the figures follow only behind a 0. *)
let[@def] right (q : question) (a : cell list list) : bool =
  match a with
  | [] -> false
  | first :: rest ->
    if not (Refusal_plain.is_question q) then alone first 1Z && nothing_more rest
    else let r = Refusal_plain.reason q in if Bigint.equal r 0Z then alone first 0Z && section_answers q rest else alone first r && nothing_more rest

(* {1 Characters}  The digits of a number from the first on. [p] is a power of ten, and the digit is that of its place. *)

let[@def] rec from_place (p : Bigint.t) (v : Bigint.t) (rest : int list) : int list =
  if Bigint.( <= ) p 0Z then rest else (match Bigint.to_int_opt (Bigint.modulo (Bigint.div v p) 10Z) with Some d -> d + 48 | None -> 0) :: from_place (Bigint.div p 10Z) v rest
[@@decreases if Bigint.( < ) 0Z p then p else 0Z]
(* The largest of [p], 10 [p], 100 [p] ... that is not above [v]. *)
let[@def] rec first_place (v : Bigint.t) (p : Bigint.t) : Bigint.t = if Bigint.( < ) 0Z p && Bigint.( <= ) (Bigint.mul 10Z p) v then first_place v (Bigint.mul 10Z p) else p
[@@decreases if Bigint.( < ) 0Z p && Bigint.( <= ) p v then Bigint.sub v p else 0Z]
let[@def] number_text (v : Bigint.t) (rest : int list) : int list = if Bigint.( <= ) 0Z v then from_place (first_place v 1Z) v rest else 45 :: from_place (first_place (Bigint.neg v) 1Z) (Bigint.neg v) rest
let[@def] one_text (c : cell) (rest : int list) : int list = match c with Shape_spec.N v -> number_text v rest | Shape_spec.M -> 77 :: rest
(* A blank stands between two cells, and a line feed behind the last. *)
let[@def] rec line_text (l : cell list) (rest : int list) : int list = match l with [] -> 10 :: rest | c :: more -> one_text c (match more with [] -> 10 :: rest | _ :: _ -> 32 :: line_text more rest)
let[@def] rec text (a : cell list list) : int list = match a with l :: more -> line_text l (text more) | [] -> []
