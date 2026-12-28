(* From the characters of the input to those of the output. Definition only. *)

type characters = char iarray
(* A text is a list of characters, each as its number. *)
type text = int list
let[@def] rec append (a : text) (b : text) : text = match a with [] -> b | c :: later -> c :: append later b

(* Character [i], and -1 where there is none. A line feed is 10. *)
let[@def] at (b : characters) (i : int) = match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1

(* {1 Lines}  A line ends before a line feed or at the end of the text. After a last line feed there is no other line. *)

let[@def] rec line_end (b : characters) (i : int) = if 0 <= i && i < Iarray.length b && at b i <> 10 then line_end b (i + 1) else i
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length b then Iarray.length b - i else 0]

(* The characters from [i] up to and without [stop]. *)
let[@def] rec chars (b : characters) (i : int) (stop : int) : text = if 0 <= i && i < stop then at b i :: chars b (i + 1) stop else []
[@@decreases let i : int = i in let stop : int = stop in if 0 <= i && i < stop then stop - i else 0]

(* The lines from character [i] on. *)
let[@def] rec lines_from (b : characters) (i : int) : text list =
  if 0 <= i && i < Iarray.length b then begin
    let e : int = line_end b i in
    chars b i e :: (if i <= e && e < Iarray.length b then lines_from b (e + 1) else [])
  end else []
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length b then Iarray.length b - i else 0]

(* {1 Words}  A blank, a tab and a return stand between words. *)

let[@def] blank (c : int) = c = 32 || c = 9 || c = 13
(* The pieces between the blanks, empty ones too. *)
let[@def] rec cut (t : text) : text list =
  match t with [] -> [ [] ] | c :: later -> (match cut later with [] -> [] | w :: more -> if blank c then [] :: w :: more else (c :: w) :: more)

(* {1 Whole numbers}  A minus or none, and then one digit or more. They are read from left to right. *)

let[@def] is_digit (c : int) = 48 <= c && c <= 57
let[@def] digit (c : int) : Bigint.t = Bigint.of_int (c - 48)
let[@def] rec digits_from (v : Bigint.t) (w : text) : Bigint.t option =
  match w with [] -> Some v | c :: later -> if is_digit c then digits_from (Bigint.add (Bigint.mul 10Z v) (digit c)) later else None
let[@def] number (w : text) : Bigint.t option =
  match w with
  | [] -> None
  | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)) else digits_from 0Z w

(* What stands for a word that is no whole number, such as 1.5 or x: 10^30, which is out of the range of every number of every question. So the word is
   refused by the reason for the number in its place. *)
let[@def] not_whole (u : unit) : Bigint.t = 1_000_000_000_000_000_000_000_000_000_000Z
(* The numbers of the pieces that are not empty. *)
let[@def] rec numbers_of (l : text list) : Bigint.t list =
  match l with
  | [] -> []
  | w :: later -> (match w with [] -> numbers_of later | _ -> (match number w with Some v -> v | None -> not_whole ()) :: numbers_of later)

(* {1 Writing} *)

let[@def] last_digit (v : Bigint.t) : int = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0)
let[@def] rec digits (v : Bigint.t) (rest : text) : text = if Bigint.( < ) v 10Z then last_digit v :: rest else digits (Bigint.div v 10Z) (last_digit v :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let[@def] written (v : Bigint.t) (rest : text) : text = if Bigint.( < ) v 0Z then 45 :: digits (Bigint.neg v) rest else digits v rest
(* With a blank between two numbers and a line feed at the end. *)
let[@def] rec line_of (l : Bigint.t list) : text =
  match l with [] -> [ 10 ] | v :: later -> (match later with [] -> written v [ 10 ] | _ -> written v (32 :: line_of later))

(* {1 All of it} *)

let[@def] answer_line (t : text) : text = line_of (Question_spec.reply (numbers_of (cut t)))
let[@def] rec answers (l : text list) : text list = match l with [] -> [] | t :: later -> answer_line t :: answers later
(* One line for each line of the input, each with its line feed. *)
let[@def] output (b : characters) : text list = answers (lines_from b 0)
(* The lines one behind the other. *)
let[@def] rec together (l : text list) : text = match l with [] -> [] | t :: later -> append t (together later)
