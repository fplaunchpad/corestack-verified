(* Section 7 of the rule a second time, by places in the text alone: where a name begins, and which name of the table stands there. The text is not cut. *)
open Number_spec
open Pixel_spec
open Plain

(* {1 The characters}  Number 1 of the file is the choice of the drainage, 2 the length of the variable and 3 that of the text. *)

let[@def] spelled (b : bytes) : int = as_int (whole b 2)
let[@def] letters (b : bytes) : int = as_int (whole b 3)
(* Character [i] of the text, the first is 0. *)
let[@def] letter (b : bytes) (i : int) : Bigint.t = whole b (4 + spelled b + i)
let[@def] is_comma (b : bytes) (i : int) : bool = Bigint.equal (letter b i) 44Z
let[@def] is_blank (b : bytes) (i : int) : bool = Bigint.equal (letter b i) 32Z

(* {1 Where a name begins and ends} *)

(* Before place [i] there are only blanks back to a comma or to the front of the text. *)
let[@def] rec fresh (b : bytes) (i : int) : bool = i <= 0 || is_comma b (i - 1) || (is_blank b (i - 1) && fresh b (i - 1))
[@@decreases let i : int = i in if 0 < i then i else 0]
(* From place [i] on there are only blanks up to a comma or to the end of the text. *)
let[@def] rec over (b : bytes) (i : int) : bool =
  if 0 <= i && i < letters b then is_comma b i || (is_blank b i && over b (i + 1)) else true
[@@decreases let i : int = i in let n : int = letters b in if 0 <= i && i < n then n - i else 0]
let[@def] a_name (b : bytes) (i : int) : bool = not (is_comma b i) && not (is_blank b i) && fresh b i
(* The word [w] stands at place [i], and the name is over behind it. *)
let[@def] rec word_at (b : bytes) (i : int) (w : int list) : bool =
  match w with [] -> over b i | c :: later -> i < letters b && Bigint.equal (letter b i) (Bigint.of_int c) && word_at b (i + 1) later

(* {1 The names of the table} *)

(* A name for the code [c] stands at place [i]. For the land cover it is one of the names from [j] on. *)
let[@def] rec land_at (b : bytes) (i : int) (c : Bigint.t) (j : int) : bool =
  1 <= j && j <= 7 && ((Names_plain.land_code (Bigint.of_int j) c && word_at b i (Names_plain.land_name (Bigint.of_int j))) || land_at b i c (j + 1))
[@@decreases let j : int = j in if 1 <= j && j <= 7 then 8 - j else 0]
let[@def] code_at (b : bytes) (t : int) (i : int) (c : Bigint.t) : bool = Names_plain.has_code t c && (if t = 8 then land_at b i c 1 else word_at b i (Names_plain.code_name t c))
(* Some name of the table stands at place [i]: of the codes from [c] to 13, and for the land cover of the names from [c] on. *)
let[@def] rec known_at (b : bytes) (t : int) (i : int) (c : int) : bool =
  0 <= c && c <= 13
  && ((if t = 8 then 1 <= c && c <= 7 && word_at b i (Names_plain.land_name (Bigint.of_int c)) else Names_plain.has_code t (Bigint.of_int c) && word_at b i (Names_plain.code_name t (Bigint.of_int c)))
      || known_at b t i (c + 1))
[@@decreases let c : int = c in if 0 <= c && c <= 13 then 14 - c else 0]

(* {1 All names of the text}  From place [i] on. *)

let[@def] rec no_name (b : bytes) (i : int) : bool = if 0 <= i && i < letters b then not (a_name b i) && no_name b (i + 1) else true
[@@decreases let i : int = i in let n : int = letters b in if 0 <= i && i < n then n - i else 0]
(* The number of the first name that is not in the table, when [k] names are before place [i], and 0 when there is none. *)
let[@def] rec stranger (b : bytes) (t : int) (i : int) (k : Bigint.t) : Bigint.t =
  if 0 <= i && i < letters b then (if not (a_name b i) then stranger b t (i + 1) k else if known_at b t i 0 then stranger b t (i + 1) (Bigint.add k 1Z) else Bigint.add k 1Z) else 0Z
[@@decreases let i : int = i in let n : int = letters b in if 0 <= i && i < n then n - i else 0]
let[@def] rec has_mark (b : bytes) (t : int) (i : int) (c : Bigint.t) : bool = if 0 <= i && i < letters b then (a_name b i && code_at b t i c) || has_mark b t (i + 1) c else false
[@@decreases let i : int = i in let n : int = letters b in if 0 <= i && i < n then n - i else 0]

(* {1 The table of the variable}  0 when it is none of the six. *)

let[@def] rec variable_from (b : bytes) (i : int) (w : int list) : bool = match w with [] -> i = spelled b | c :: later -> i < spelled b && Bigint.equal (whole b (4 + i)) (Bigint.of_int c) && variable_from b (i + 1) later
let[@def] its_table (b : bytes) : int =
  let is (w : int list) : bool = variable_from b 0 w in
  if is (Names_plain.topsoil_word ()) then 1 else if is (Names_plain.subsoil_word ()) then 2 else if is (Names_plain.water_word ()) then 3
  else if is (Names_plain.drainage_word ()) then 4 + as_int (whole b 1) else if is (Names_plain.aspect_word ()) then 7 else if is (Names_plain.land_word ()) then 8 else 0

(* {1 The answer} *)

(* One field for each code of the table from [c] on. *)
let[@def] rec flags_say (b : bytes) (t : int) (c : int) (a : field list) : bool =
  if 0 <= c && c <= 13 then begin
    let v = Bigint.of_int c in
    if not (Names_plain.has_code t v) then flags_say b t (c + 1) a
    else match a with
      | Pair (x, y) :: later -> Bigint.equal x v && Bigint.equal y (if has_mark b t 0 v then 1Z else 0Z) && flags_say b t (c + 1) later
      | _ -> false end
  else (match a with [] -> true | _ -> false)
[@@decreases let c : int = c in if 0 <= c && c <= 13 then 14 - c else 0]
let[@def] alone (a : field list) (v : Bigint.t) : bool = match a with Number x :: later -> Bigint.equal x v && (match later with [] -> true | _ -> false) | _ -> false
let[@def] codes_say (b : bytes) (a : field list) : bool =
  if count b < 4 || not (within 0Z (whole b 1) 2Z) || Bigint.( < ) (whole b 2) 0Z || Bigint.( < ) (whole b 3) 0Z then alone a 1Z
  else if Bigint.( < ) 10_000Z (whole b 3) then alone a 30Z
  else if not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.mul 8Z (Bigint.add 4Z (Bigint.add (whole b 2) (whole b 3))))) then alone a 2Z
  else begin
    let t = its_table b in
    if t = 0 then alone a 31Z
    else if no_name b 0 then alone a 32Z
    else begin
      let k = stranger b t 0 0Z in
      match a with
      | Pair (x, y) :: later -> not (Bigint.equal k 0Z) && Bigint.equal x 33Z && Bigint.equal y k && (match later with [] -> true | _ -> false)
      | Number x :: later -> Bigint.equal k 0Z && Bigint.equal x 0Z && flags_say b t 0 later
      | _ -> false end end
