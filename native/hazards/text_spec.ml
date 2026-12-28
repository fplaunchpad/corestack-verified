(* A whole input as the characters of a string, its lines, and the whole output. Definition only. *)

type characters = char iarray

(* The number of a character, from 0 to 255: OCaml stores it as this number. This line is trusted. *)
external code_of : char -> {v : int | 0 <= v && v <= 255} @@ total = "%identity" [@@warning "-228"]

(* What stands for a character in a text. Which numbers are digits, blanks and the minus is in digits.ml. *)
let[@def] code (c : char) : int = code_of c

(* Character [i], and -1 where there is none. *)
let[@def] at (b : characters) (i : int) = match Vox_iarray.at b i with Some c -> code c | None -> -1

(* {1 Lines}  A line ends before a line feed or at the end of the text. After a last line feed there is no other line. *)

let[@def] rec line_end (b : characters) (i : int) = if 0 <= i && i < Iarray.length b && at b i <> 10 then line_end b (i + 1) else i
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length b then Iarray.length b - i else 0]

(* The characters from [i] up to and without [stop]. *)
let[@def] rec chars (b : characters) (i : int) (stop : int) : Digits.text = if 0 <= i && i < stop then at b i :: chars b (i + 1) stop else []
[@@decreases let i : int = i in let stop : int = stop in if 0 <= i && i < stop then stop - i else 0]

(* The lines from character [i] on. *)
let[@def] rec lines_from (b : characters) (i : int) : Digits.text list =
  if 0 <= i && i < Iarray.length b then begin
    let e : int = line_end b i in
    chars b i e :: (if i <= e && e < Iarray.length b then lines_from b (e + 1) else [])
  end else []
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length b then Iarray.length b - i else 0]

(* {1 The two commands} *)

type command = Answers | Areas

let[@def] rec answers (l : Digits.text list) : Digits.text = match l with [] -> [] | w :: later -> Questions.append (Questions.line w) (answers later)

let[@def] rec numbers (l : Digits.text list) : int list option list =
  match l with [] -> [] | w :: later -> Questions.all_numbers (Digits.numbers Digits.Between w) :: numbers later

(* All that is written for an input. *)
let[@def] output (c : command) (b : characters) : Digits.text =
  match c with Answers -> answers (lines_from b 0) | Areas -> Areas_spec.map_text (Areas_spec.map_of (numbers (lines_from b 0)))
