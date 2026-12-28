(* The lines that are written and the bytes of NUMBERS. Definition and code are one: the functions are total and run as they stand. *)
open Decimal

(* The words at the front of a line, and then its numbers. *)
type line = { name : text list; numbers : Bigint.t list }

let[@def] rec put (word : text) (rest : text) : text = match word with [] -> rest | c :: more -> c :: put more rest

(* {1 A line}  A blank before everything but the first word, and a line feed at the end. *)
let[@def] rec words_text (l : text list) (rest : text) : text = match l with [] -> rest | w :: more -> 32 :: put w (words_text more rest)
let[@def] rec numbers_text (l : Bigint.t list) (rest : text) : text = match l with [] -> rest | v :: more -> 32 :: written v (numbers_text more rest)
let[@def] line_text (l : line) (rest : text) : text =
  let numbers = numbers_text l.numbers (10 :: rest) in match l.name with [] -> numbers | w :: more -> put w (words_text more numbers)

(* The whole page. It is only spoken of: the program writes one line after the other. *)
let[@def] rec page_text (l : line list) : text @ ghost = ghost_ (match l with [] -> [] | x :: more -> line_text x (page_text more))

(* {1 The bytes of a number}  Of the number itself, or of 2^32 more when it is below 0. The lowest byte comes first. *)
let[@def] unsigned (v : int) = if v < 0 then v + 4_294_967_296 else v
let[@def] lowest (u : int) = Int.Refined.rem u 256
let[@def] higher (u : int) = Int.Refined.div u 256
let[@def] byte_of (v : int) (j : int) =
  let u = unsigned v in
  lowest (if j = 0 then u else if j = 1 then higher u else if j = 2 then higher (higher u) else higher (higher (higher u)))
(* Byte [k] of the file. *)
let[@def] file_byte (a : int iarray) (k : int) = byte_of (Walk_spec.at a (Int.Refined.div k 4)) (Int.Refined.rem k 4)
