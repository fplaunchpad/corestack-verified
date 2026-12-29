(* The line of JSON a second time: which number of the raster is which word, and what the tokens of an answer are. The words are those that rule_plain.ml speaks
   of, by their places. Of json_spec.ml only the types and the tokens that are written for some members are used. *)
open Bigint
open Word_spec
open Token_spec
open Json_spec
open Plain
open Rule_plain

(* {1 A question}  Each of the seven kinds of member stands in it once, and all rows have as many cells as the first. *)

let[@def] kind_of (m : member) : t = match m with Kind -> 0Z | Raster _ -> 1Z | Lowest _ -> 2Z | Reaches _ -> 3Z | Ties _ -> 4Z | Up _ -> 5Z | Down _ -> 6Z
let[@def] rec times (k : t) (l : member list) : t = match l with [] -> 0Z | m :: r -> times k r + (if kind_of m = k then 1Z else 0Z)
let[@def] once_each (l : member list) : bool = times 0Z l = 1Z && times 1Z l = 1Z && times 2Z l = 1Z && times 3Z l = 1Z && times 4Z l = 1Z && times 5Z l = 1Z && times 6Z l = 1Z
let[@def] rec row_length (w : t option list) : t = match w with [] -> 0Z | _ :: r -> row_length r + 1Z
let[@def] rec rows_have (n : t) (rows : t option list list) : bool = match rows with [] -> true | w :: r -> row_length w = n && rows_have n r
let[@def] first_length (rows : t option list list) : t = match rows with [] -> 0Z | w :: _ -> row_length w
let[@def] rec number_of_rows (rows : t option list list) : t = match rows with [] -> 0Z | _ :: r -> number_of_rows r + 1Z
let[@def] rec all_even (l : member list) : bool = match l with [] -> true | m :: r -> (match m with Raster rows -> rows_have (first_length rows) rows | _ -> true) && all_even r
let[@def] is_whole (l : member list) : bool = once_each l && all_even l
(* The cell in column [x] of a row, and in column [x] and row [y], as a word. *)
let[@def] rec in_row (w : t option list) (x : t) : word = match w with [] -> Odd | v :: r -> if x <= 0Z then Word v else in_row r (x - 1Z)
let[@def] rec in_rows (rows : t option list list) (x : t) (y : t) : word = match rows with [] -> Odd | w :: r -> if y <= 0Z then in_row w x else in_rows r x (y - 1Z)

(* {1 An answer}  Place 0 of the values [a] is a 0, and the value and the mark of a cell are at two places next to each other. *)

(* The row of the values at place [o] and each second place after it, from column [x] on, and the rows from row [y] on. *)
let[@def] rec row_at (w : t) (a : t option list) (o : t) (x : t) : t option list = if w <= x then [] else out a (o + 2Z * x) :: row_at w a o (x + 1Z)
[@@decreases if w <= x then 0Z else w - x]
let[@def] rec rows_at (w : t) (h : t) (a : t option list) (o : t) (y : t) : t option list list = if h <= y then [] else row_at w a (o + 2Z * (y * w)) 0Z :: rows_at w h a o (y + 1Z)
[@@decreases if h <= y then 0Z else h - y]
(* null, or {"refused": NAME}, or {"values": rows, "marks": rows}. *)
let[@def] answer_tokens (l : word list) (a : t option list) : token list =
  if gives a 0Z 0Z then
    Brace :: Name Values :: Colon :: Bracket :: put_rows (rows_at (wide l) (high l) a 1Z 0Z) (Comma :: Name Marks :: Colon :: Bracket :: put_rows (rows_at (wide l) (high l) a 2Z 0Z) [ Brace_end ])
  else if gives a 0Z 2Z then [ Null ]
  else [ Brace; Name Refused; Colon; Name (Refusal (value a 0Z)); Brace_end ]
