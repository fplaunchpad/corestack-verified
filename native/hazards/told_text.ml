(* The characters a second time: which text is a list of numbers and which numbers, how an answer is written, and which
   piece of the input is which line. *)
open Questions
open Plain
open Text_spec

(* {1 The input}  A line is cut at its blanks, and each piece is judged alone (characters.ml). *)

let rec (pieces_say @ total) (l : Digits.text list) : {u : unit | all_numbers (Characters.said l) === (if Characters.some_bad l then None else Some (Characters.values l))} =
  Characters.said_def l; Characters.some_bad_def l; Characters.values_def l; all_numbers_def Digits.End; all_numbers_def Digits.Wrong;
  match l with
  | [] -> ()
  | w :: later -> pieces_say later; Characters.number_def w;
    (match w with [] -> () | _ -> match Characters.number w with None -> () | Some v -> all_numbers_def (Digits.Number (v, Characters.said later)))

let (numbers_told @ total) (text : Digits.text) :
    {u : unit | let l = Characters.cut text in all_numbers (Digits.numbers Digits.Between text) === (if Characters.some_bad l then None else Some (Characters.values l))} =
  Characters.said_is Digits.Between text; pieces_say (Characters.cut text)

(* Each code alone. A blank (32), a tab (9), a return (13) and a line feed (10) are no word, 48 to 57 are the numbers 0 to 9, and
   every other code is a word that is no number, the minus (45) too. Behind a minus each digit counts below 0, and no other code can stand in front of a digit. *)
let[@def] digit_of (c : int) : int option =
  match c with 48 -> Some 0 | 49 -> Some 1 | 50 -> Some 2 | 51 -> Some 3 | 52 -> Some 4 | 53 -> Some 5 | 54 -> Some 6 | 55 -> Some 7 | 56 -> Some 8 | 57 -> Some 9 | _ -> None

let[@def] is_gap (c : int) = match c with 32 | 9 | 13 | 10 -> true | _ -> false

let (codes_told @ total) (c : int) :
    {u : unit | all_numbers (Digits.numbers Digits.Between [c]) === (if is_gap c then Some [] else match digit_of c with Some d -> Some [d] | None -> None)
      && all_numbers (Digits.numbers Digits.Between [c; 55]) === (if is_gap c then Some [7] else if c = 45 then Some [-7] else match digit_of c with Some d -> Some [10 * d + 7] | None -> None)} =
  let n = Digits.numbers Digits.Between in
  is_gap_def c; digit_of_def c; Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c; Digits.blank_def 55; Digits.is_digit_def 55;
  let size = Digits.Size.longer 0Z c in let more = Digits.Size.longer size 55 in let seven = Digits.Size.longer 0Z 55 in
  Digits.Size.longer_def 0Z c; Digits.Size.longer_def size 55; Digits.Size.longer_def 0Z 55;
  Digits.Size.nearest_def false size; Digits.Size.nearest_def false more; Digits.Size.nearest_def false seven; Digits.Size.nearest_def true seven;
  Digits.numbers_def Digits.Between [c]; Digits.numbers_def Digits.Between [c; 55]; Digits.numbers_def Digits.Between [55]; Digits.numbers_def Digits.Minus [55]; Digits.numbers_def Digits.Between []; Digits.numbers_def Digits.Minus [];
  Digits.numbers_def (Digits.Digits (false, size)) []; Digits.numbers_def (Digits.Digits (false, size)) [55]; Digits.numbers_def (Digits.Digits (false, more)) [];
  Digits.numbers_def (Digits.Digits (false, seven)) []; Digits.numbers_def (Digits.Digits (true, seven)) [];
  all_numbers_def (n [c]); all_numbers_def (n [c; 55]); all_numbers_def Digits.End; all_numbers_def Digits.Wrong

(* {1 How an answer is written} *)

(* What stands before the next character: 0 a blank or nothing, 1 a minus, 2 a digit, 3 a digit 0 that begins its number.
   One space stands between two numbers, none before the first and after the last, a minus only in front of a digit from 1
   to 9, and a number of two digits or more does not begin with 0. The only line feed is the last character. *)
let[@def] rec neat (place : int) (text : Digits.text) =
  match text with
  | [10] -> 2 <= place
  | 32 :: rest -> 2 <= place && neat 0 rest
  | 45 :: rest -> place = 0 && neat 1 rest
  | 48 :: rest -> place <> 1 && place <> 3 && neat (if place = 0 then 3 else 2) rest
  | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && neat 2 rest
  | _ -> false

let rec (neat_digits @ total) (place : {p : int | 0 <= p && p <= 1}) (v : {v : Bigint.t | Bigint.( <= ) (if place = 1 then 1Z else 0Z) v}) (rest : Digits.text) :
    {u : unit | neat place (Digits.digits v rest) = neat (if Bigint.equal v 0Z then 3 else 2) rest} =
  Digits.digits_def v rest;
  let last = Bigint.modulo v 10Z in
  let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  neat_def place (c :: rest); neat_def 2 (c :: rest);
  if Bigint.( < ) v 10Z then () else neat_digits place (Bigint.div v 10Z) (c :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let (neat_number @ total) (v : int) (rest : Digits.text) : {u : unit | neat 0 (Digits.written (Bigint.of_int v) rest) = neat (if v = 0 then 3 else 2) rest} =
  let b = Bigint.of_int v in
  Digits.written_def b rest;
  if v < 0 then begin let l = Digits.digits (Bigint.neg b) rest in neat_def 0 (45 :: l); neat_digits 1 (Bigint.neg b) rest end else neat_digits 0 b rest

(* The numbers of an answer are read back from its characters. *)
let rec (joined_told @ total) (l : int list) :
    {u : unit | all_numbers (Digits.numbers Digits.Between (joined l)) === Some l && (match l with [] -> joined l === [10] | _ -> neat 0 (joined l))} =
  joined_def l; Digits.blank_def 10; Digits.blank_def 32; all_numbers_def Digits.End;
  match l with
  | [] -> Digits.numbers_def Digits.Between [10]; Digits.numbers_def Digits.Between []
  | v :: later ->
    neat_def 2 [10]; neat_def 3 [10]; neat_number v [10]; neat_number v (32 :: joined later); neat_def 2 (32 :: joined later); neat_def 3 (32 :: joined later);
    joined_told later; Digits.read_back v 10 []; Digits.read_back v 32 (joined later); Digits.numbers_def Digits.Between [];
    all_numbers_def (Digits.Number (v, Digits.End)); all_numbers_def (Digits.Number (v, Digits.numbers Digits.Between (joined later)))

(* {1 The lines of the input}  Put behind one another with a line feed (10) between two of them they are the input, and no line
   has a line feed. A line feed that ends the input begins no line. *)

let[@def] rec glued (l : Digits.text list) : Digits.text = match l with [] -> [] | [w] -> w | w :: later -> append w (10 :: glued later)
let[@def] rec no_feed (w : Digits.text) = match w with [] -> true | c :: later -> c <> 10 && no_feed later
let[@def] rec no_feeds (l : Digits.text list) = match l with [] -> true | w :: later -> no_feed w && no_feeds later

(* The characters from [i] on without a line feed that ends them. *)
let[@def] stop_of (b : characters) = let n : int = Iarray.length b in if 0 < n && at b (n - 1) = 10 then n - 1 else n

let rec (end_is @ total) (b : characters) (i : {i : int | 0 <= i && i <= Iarray.length b}) : {u : unit | let e = line_end b i in i <= e && e <= Iarray.length b && (e = Iarray.length b || at b e = 10) && no_feed (chars b i e)} =
  line_end_def b i; chars_def b i (line_end b i); no_feed_def (chars b i (line_end b i)); chars_def b i i; no_feed_def [];
  if i < Iarray.length b && at b i <> 10 then end_is b (i + 1) else ()
[@@decreases let i : int = i in Iarray.length b - i]

let rec (no_feed_at @ total) (b : characters) (i : {i : int | 0 <= i && i <= Iarray.length b}) (k : {k : int | i <= k && k < line_end b i}) : {u : unit | at b k <> 10} =
  line_end_def b i; if i < Iarray.length b && at b i <> 10 then begin if k = i then () else no_feed_at b (i + 1) k end else ()
[@@decreases let i : int = i in let k : int = k in k - i]

let rec (chars_join @ total) (b : characters) (i : {i : int | 0 <= i}) (m : {m : int | i <= m}) (e : {e : int | m <= e}) : {u : unit | append (chars b i m) (chars b m e) === chars b i e} =
  chars_def b i m; chars_def b i e; append_def (chars b i m) (chars b m e); if i < m then chars_join b (i + 1) m e else ()
[@@decreases let i : int = i in let m : int = m in m - i]

let rec (lines_told @ total) (b : characters) (i : {i : int | 0 <= i && i <= Iarray.length b}) :
    {u : unit | no_feeds (lines_from b i) && (i > stop_of b || glued (lines_from b i) === chars b i (stop_of b)) && (match lines_from b i with [] -> i = Iarray.length b | _ -> i < Iarray.length b)} =
  let n = Iarray.length b in let e = line_end b i in let l = lines_from b i in
  lines_from_def b i; no_feeds_def l; glued_def l; stop_of_def b; chars_def b i (stop_of b);
  if i < n then begin
    end_is b i; glued_def []; no_feeds_def [];
    if e < n then begin
      lines_told b (e + 1);
      chars_def b e (stop_of b); (if e <= stop_of b then chars_join b i e (stop_of b) else ()); chars_def b (e + 1) (stop_of b); append_def [] []; chars_def b e e
    end else no_feed_at b i (n - 1)
  end else ()
[@@decreases let i : int = i in Iarray.length b - i]

(* {1 The characters}  By their numbers alone: 32, 9 and 13 are blanks, 10 is the line feed, 45 the minus, 48 to 57 are the digits, and all others are none of these. *)
type sort = Blank | Feed | Minus_sign | Digit of int | Other
let[@def] sort_of (n : int) : sort =
  match n with
  | 32 | 9 | 13 -> Blank | 10 -> Feed | 45 -> Minus_sign
  | 48 -> Digit 0 | 49 -> Digit 1 | 50 -> Digit 2 | 51 -> Digit 3 | 52 -> Digit 4 | 53 -> Digit 5 | 54 -> Digit 6 | 55 -> Digit 7 | 56 -> Digit 8 | 57 -> Digit 9
  | _ -> Other

(* A character alone, and in front of a 7. *)
let (character_told @ total) (c : char) :
    {u : unit | let read (l : int list) = all_numbers (Digits.numbers Digits.Between l) in
      match sort_of (code_of c) with
      | Blank | Feed -> read [code c] === Some [] && read [code c; 55] === Some [7]
      | Minus_sign -> read [code c] === None && read [code c; 55] === Some [-7]
      | Digit d -> read [code c] === Some [d] && read [code c; 55] === Some [10 * d + 7]
      | Other -> read [code c] === None && read [code c; 55] === None} =
  code_def c; let n = code_of c in sort_of_def n; is_gap_def n; digit_of_def n; codes_told n

(* The numbers of the characters of the input from [i] up to and without [stop]. *)
let[@def] rec bytes (b : characters) (i : int) (stop : int) : Digits.text = if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> code_of c | None -> -1) :: bytes b (i + 1) stop
[@@decreases let i : int = i in let stop : int = stop in if i < 0 || i >= stop then 0 else stop - i]
let rec (bytes_are @ total) (b : characters) (i : int) (stop : int) : {u : unit | chars b i stop === bytes b i stop} =
  chars_def b i stop; bytes_def b i stop; at_def b i; (match Vox_iarray.at b i with Some c -> code_def c | None -> ()); if 0 <= i && i < stop then bytes_are b (i + 1) stop else ()
[@@decreases let i : int = i in let stop : int = stop in if 0 <= i && i < stop then stop - i else 0]

(* The input without a line feed that ends it. *)
let[@def] without_end (b : characters) = let n : int = Iarray.length b in match Vox_iarray.at b (n - 1) with Some c -> (match sort_of (code_of c) with Feed -> n - 1 | _ -> n) | None -> n
let (end_told @ total) (b : characters) : {u : unit | stop_of b = without_end b} =
  let n : int = Iarray.length b in stop_of_def b; without_end_def b; at_def b (n - 1); Vox_iarray.at_outside b (n - 1); if 0 < n then Vox_iarray.at_get b (n - 1) else ();
  match Vox_iarray.at b (n - 1) with Some c -> code_def c; sort_of_def (code_of c) | None -> ()

(* The input is cut into these lines: nothing is lost and none is cut once more. *)
let[@def] cut_into (b : characters) (l : Digits.text list) : bool @ ghost = ghost_ (no_feeds l && glued l === bytes b 0 (without_end b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))
let (cut_told @ total) (b : characters) : {u : unit | cut_into b (lines_from b 0)} =
  let l = lines_from b 0 in cut_into_def b l; stop_of_def b; lines_told b 0; end_told b; bytes_are b 0 (stop_of b)
