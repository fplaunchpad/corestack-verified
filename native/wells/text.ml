(* The characters that stand after the name of a line, each as its code, and what they are read as.

   A blank and the number, a blank and each value, and a line end. A missing value is an M. *)
open Values

type text = int list
type column = int iarray

(* {1 Definition}  The usual decimal form of a number, and then [rest]. *)

let[@def] rec digits (v : Bigint.t) (rest : text) : text =
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then c :: rest else digits (Bigint.div v 10Z) (c :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let[@def] written (v : Bigint.t) (rest : text) = if Bigint.( < ) v 0Z then 45 :: digits (Bigint.neg v) rest else digits v rest

let[@def] value_text (v : int) (rest : text) = if v = -1_000_000_000_000 then 77 :: rest else written (Bigint.of_int v) rest

(* The first [n] values, and then [rest]. *)
let[@def] rec values_text (a : column) (n : int) (rest : text) : text = if n <= 0 then rest else values_text a (n - 1) (32 :: value_text (item a (n - 1)) rest)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] line_text (number : int) (values : column) = 32 :: written (Bigint.of_int number) (values_text values (Iarray.length values) [10])

(* {1 Code}  The same with numbers of 63 bits. *)

let rec (small_digits @ total) (v : {v : int | 0 <= v}) (rest : text) : {t : text | t === digits (Bigint.of_int v) rest} =
  ghost_ (digits_def (Bigint.of_int v) rest);
  let c = 48 + Int.Refined.rem v 10 in
  if v < 10 then c :: rest else small_digits (Int.Refined.div v 10) (c :: rest)
[@@decreases let v : int = v in v]

let (write @ total) (v : int) (rest : text) : {t : text | t === written (Bigint.of_int v) rest} =
  ghost_ (written_def (Bigint.of_int v) rest);
  if 0 <= v then small_digits v rest else if -4_611_686_018_427_387_904 < v then 45 :: small_digits (-v) rest else written (Bigint.of_int v) rest

let rec (write_values @ total) (a : column) (n : {n : int | n <= Iarray.length a}) (rest : text) : {t : text | t === values_text a n rest} =
  ghost_ (values_text_def a n rest);
  if n <= 0 then rest
  else begin
    let v = get a (n - 1) in ghost_ (value_text_def v rest);
    write_values a (n - 1) (32 :: (if v = -1_000_000_000_000 then 77 :: rest else write v rest)) end
[@@decreases let n : int = n in if 0 < n then n else 0]

let (line @ total) (number : int) (values : column) : {t : text | t === line_text number values} =
  ghost_ (line_text_def number values); 32 :: write number (write_values values (Iarray.length values) [10])

(* {1 What a reader finds}  From left to right, with a definition that knows nothing of the one above.

   A number has one spelling: no 0 stands before another digit, and none after a minus. *)

type seen = Wrong | End | Missing of seen | Value of int * seen
[@@inductive]

(* Where the text is cut: before a blank or the line end, after a blank, after a minus, or after digits. *)
type at = Between | Begins | Minus | Digits of bool * Bigint.t

module Size = struct
  open Bigint
  let[@def] longer (size : t) (c : int) = of_int 10 * size + (of_int c - 48Z)
  let[@def] signed (negative : bool) (size : t) : int = match to_int_opt (if negative then ~- size else size) with Some v -> v | None -> 0
end

let[@def] is_digit (c : int) = 48 <= c && c <= 57

let[@def] rec seen (at : at) (text : text) : seen =
  match text with
  | [] -> Wrong
  | c :: rest ->
    (match at with
     | Between -> if c = 32 then seen Begins rest else if c = 10 then (match rest with [] -> End | _ -> Wrong) else Wrong
     | Begins ->
       if c = 77 then Missing (seen Between rest) else if c = 45 then seen Minus rest
       else if c = 48 && (match rest with d :: _ -> is_digit d | [] -> false) then Wrong
       else if is_digit c then seen (Digits (false, Size.longer 0Z c)) rest else Wrong
     | Minus -> if is_digit c && c <> 48 then seen (Digits (true, Size.longer 0Z c)) rest else Wrong
     | Digits (negative, size) ->
       if is_digit c then seen (Digits (negative, Size.longer size c)) rest
       else if c = 32 then Value (Size.signed negative size, seen Begins rest)
       else if c = 10 then (match rest with [] -> Value (Size.signed negative size, End) | _ -> Wrong)
       else Wrong)

(* The values from place [j] on. *)
let[@def] rec all_of (a : column) (j : int) : seen =
  if 0 <= j && j < Iarray.length a then (if item a j = -1_000_000_000_000 then Missing (all_of a (j + 1)) else Value (item a j, all_of a (j + 1))) else End
[@@decreases let j : int = j in let n : int = Iarray.length a in if 0 <= j && j < n then n - j else 0]

(* {2 What is written is found} *)

let rec (digits_seen @ total) (negative : bool) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : text) :
    {u : unit | seen (Digits (negative, 0Z)) (digits v rest) === seen (Digits (negative, v)) rest && (match digits v rest with c :: later -> is_digit c && (c <> 48 || (v = 0Z && later === rest)) | [] -> false)} =
  digits_def v rest;
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in
  is_digit_def c;
  if Bigint.( < ) v 10Z then begin seen_def (Digits (negative, 0Z)) (c :: rest); Size.longer_def 0Z c end
  else begin
    let u = Bigint.div v 10Z in
    digits_seen negative u (c :: rest); seen_def (Digits (negative, u)) (c :: rest); Size.longer_def u c end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

(* What follows a value: a blank or the line end that ends the text. *)
let[@def] ends (rest : text) = match rest with c :: later -> c = 32 || (c = 10 && (match later with [] -> true | _ -> false)) | [] -> false

let (written_seen @ total) (v : int) (rest : {r : text | ends r}) : {u : unit | seen Begins (written (Bigint.of_int v) rest) === Value (v, seen Between rest)} =
  let b = Bigint.of_int v in let negative = v < 0 in let size = if negative then Bigint.neg b else b in
  let l = digits size rest in
  digits_seen negative size rest; written_def b rest; ends_def rest; Size.signed_def negative size; seen_def (Digits (negative, 0Z)) l; seen_def (Digits (negative, size)) rest; seen_def Between rest;
  seen_def Begins (45 :: l); seen_def Minus l; seen_def Begins l; is_digit_def 32; is_digit_def 10; is_digit_def 45;
  (match rest with d :: _ -> is_digit_def d | [] -> ());
  match l with c :: later -> is_digit_def c; (match later with d :: _ -> is_digit_def d | [] -> ()) | [] -> ()

let rec (values_seen @ total) (a : column) (n : {n : int | 0 <= n && n <= Iarray.length a}) (rest : {r : text | ends r && seen Between r === all_of a n}) :
    {u : unit | ends (values_text a n rest) && seen Between (values_text a n rest) === all_of a 0} =
  values_text_def a n rest;
  if n = 0 then ()
  else begin
    let v = item a (n - 1) in let l = value_text v rest in let r = 32 :: l in
    value_text_def v rest; all_of_def a (n - 1); ends_def r; seen_def Between r; (if v = -1_000_000_000_000 then seen_def Begins l else written_seen v rest);
    values_seen a (n - 1) r end
[@@decreases let n : int = n in n]

(* A line is read as its number and its values, and each missing value as missing. *)
let (line_seen @ total) (number : int) (values : column) : {u : unit | seen Between (line_text number values) === Value (number, all_of values 0)} =
  let n = Iarray.length values in let l = values_text values n [10] in
  line_text_def number values; ends_def [10]; seen_def Between [10]; all_of_def values n; values_seen values n [10];
  seen_def Between (32 :: written (Bigint.of_int number) l); written_seen number l
