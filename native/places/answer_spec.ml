(* The whole answer to a file, and how it is written. Definition. A text is a list of characters, each as its number. *)
open Bytes_spec
open Form_spec
open Shape_spec

let[@def] section_answer (q : question) : cell list list =
  match q.section with
  | 3 -> Tehsil_spec.answer q
  | 4 -> Site_spec.answer q
  | 5 -> Within_spec.works_answer q
  | 6 -> Within_spec.facilities_answer q
  | 7 -> Middle_spec.answer q
  | 8 -> Nearest_spec.answer q
  | _ -> Group_spec.answer q
(* The first line is 0, or 1 for a file that holds no question, or the reason of the refusal. *)
let[@def] answer_to (q : question) : cell list list =
  if not (fits q) then [ [ N 1Z ] ]
  else let why = Refusal_spec.reason q in if why <> 0 then [ [ N (big why) ] ] else [ N 0Z ] :: section_answer q
let[@def] answer (b : bytes) : cell list list = match Read_spec.read b with None -> [ [ N 1Z ] ] | Some q -> answer_to q

(* {1 Writing}  A whole number in the usual decimal form, before [rest]. A line has a space between two cells, and ends with a line feed. *)

let[@def] last_digit (v : Bigint.t) : int = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0)
let[@def] rec digits (v : Bigint.t) (rest : int list) : int list = if Bigint.( < ) v 10Z then last_digit v :: rest else digits (Bigint.div v 10Z) (last_digit v :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let[@def] written (v : Bigint.t) (rest : int list) : int list = if Bigint.( < ) v 0Z then 45 :: digits (Bigint.neg v) rest else digits v rest
let[@def] cell_text (c : cell) (rest : int list) : int list = match c with M -> 77 :: rest | N v -> written v rest
let[@def] rec line_text (l : cell list) (rest : int list) : int list =
  match l with [] -> 10 :: rest | c :: later -> cell_text c (match later with [] -> 10 :: rest | _ -> 32 :: line_text later rest)
let[@def] rec lines_text (l : cell list list) : int list = match l with [] -> [] | c :: later -> line_text c (lines_text later)
let[@def] output (b : bytes) : int list = lines_text (answer b)
