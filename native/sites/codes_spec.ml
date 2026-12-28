(* Classes of a profile as codes: section 7 of the rule. Definition. [b] is the file: 6, the choice of the drainage, the lengths of the variable and
   of the text, and then their characters, each as its number in Unicode. *)
open Number_spec
open Pixel_spec
open Names_spec

(* The [n] numbers from [at] on. *)
let[@def] rec chars (b : bytes) (at : int) (n : int) : int list = if 0 < n then number b at :: chars b (at + 1) (n - 1) else []
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec same (v : int list) (w : int list) : bool = match v, w with [], [] -> true | x :: v, y :: w -> x = y && same v w | _ -> false

(* {1 The names of a text}  44 is the comma and 32 the blank. *)

(* The pieces between the commas, empty ones too. *)
let[@def] rec cut (t : int list) : int list list =
  match t with [] -> [ [] ] | c :: later -> (match cut later with [] -> [] | w :: more -> if c = 44 then [] :: w :: more else (c :: w) :: more)
(* Without the blanks in front, and without those at the end. *)
let[@def] rec front (w : int list) : int list = match w with [] -> [] | c :: later -> if c = 32 then front later else w
let[@def] rec back (w : int list) : int list = match w with [] -> [] | c :: later -> (match back later with [] -> if c = 32 then [] else [ c ] | rest -> c :: rest)
let[@def] rec names (l : int list list) : int list list =
  match l with [] -> [] | w :: more -> (match back (front w) with [] -> names more | name -> name :: names more)

(* {1 The table of a variable}  0 for none. [drains] is 0 `from0`, 1 `from1` and 2 `turned`. *)

let[@def] table_of (v : int list) (drains : int) : int =
  if same v [ 116; 111; 112; 115; 111; 105; 108 ] then 1 (* topsoil *)
  else if same v [ 115; 117; 98; 115; 111; 105; 108 ] then 2 (* subsoil *)
  else if same v [ 119; 97; 116; 101; 114 ] then 3 (* water *)
  else if same v [ 100; 114; 97; 105; 110; 97; 103; 101 ] then 4 + drains (* drainage *)
  else if same v [ 97; 115; 112; 101; 99; 116 ] then 7 (* aspect *)
  else if same v [ 108; 97; 110; 100 ] then 8 (* land *)
  else 0
(* The word is name [j] of the table or one behind it. *)
let[@def] rec is_name (t : int) (j : int) (w : int list) : bool = if 0 <= j && j < labels t then same w (label t j) || is_name t (j + 1) w else false
[@@decreases let j : int = j in let n : int = labels t in if 0 <= j && j < n then n - j else 0]
(* One of these names stands for code [c]. *)
let[@def] rec means (t : int) (j : int) (w : int list) (c : int) : bool = if 0 <= j && j < labels t then (same w (label t j) && stands t j c) || means t (j + 1) w c else false
[@@decreases let j : int = j in let n : int = labels t in if 0 <= j && j < n then n - j else 0]

(* {1 The answer} *)

(* The place of the first name that is not in the table, when [n] names are before the list. 0 when there is none. *)
let[@def] rec unknown (t : int) (l : int list list) (n : Bigint.t) : Bigint.t =
  match l with [] -> 0Z | w :: later -> let k = Bigint.add n 1Z in if is_name t 0 w then unknown t later k else k
let[@def] rec marked (t : int) (l : int list list) (c : int) : bool = match l with [] -> false | w :: later -> means t 0 w c || marked t later c
(* The codes from [c] on, each with 1 or 0. No table goes beyond 13. *)
let[@def] rec marks (t : int) (l : int list list) (c : int) : field list =
  if 0 <= c && c <= last_code t && c <= 13 then Pair (Bigint.of_int c, if marked t l c then 1Z else 0Z) :: marks t l (c + 1) else []
[@@decreases let c : int = c in if 0 <= c && c <= 13 then 14 - c else 0]

(* The first number is 0 before an answer, and else the reason. *)
let[@def] codes_of (v : int list) (text : int list) (drains : int) : field list =
  let t = table_of v drains in let l = names (cut text) in
  if t = 0 then [ Number 31Z ]
  else match l with
    | [] -> [ Number 32Z ]
    | _ -> let k = unknown t l 0Z in if Bigint.equal k 0Z then Number 0Z :: marks t l (first_code t) else [ Pair (33Z, k) ]
let[@def] codes (b : bytes) : field list =
  let drains = number b 1 in let m = number b 2 in let n = number b 3 in
  if count b < 4 || drains < 0 || 2 < drains || m < 0 || n < 0 then [ Number 1Z ]
  else if 10_000 < n then [ Number 30Z ]
  else if count b < m || Iarray.length b <> 8 * (4 + m + n) then [ Number 2Z ]
  else codes_of (chars b 4 m) (chars b (4 + m) n) drains
