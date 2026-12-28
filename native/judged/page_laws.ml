(* The characters of the page, read back in other words than they are written. 48 to 57 are the digits, 45 is the minus, 32 the blank and 10 the end of
   the line. *)
open Input_spec
open Output_spec

let[@def] rec figures (l : int list) = match l with [] -> true | c :: later -> 48 <= c && c <= 57 && figures later
(* The number that is written, from its first digit on, when [v] stands before. *)
let[@def] rec amount (v : Bigint.t) (l : int list) : Bigint.t = match l with [] -> v | c :: later -> amount (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (c - 48))) later
let[@def] rec end_with (l : int list) (c : int) : int list = match l with [] -> [c] | v :: later -> v :: end_with later c
let rec (at_the_end @ total) (v : Bigint.t) (l : int list) (c : {c : int | 48 <= c && c <= 57}) (rest : int list) :
    {u : unit | let w = end_with l c in Words.append w rest === Words.append l (c :: rest) && figures w = figures l && amount v w = Bigint.add (Bigint.mul 10Z (amount v l)) (Bigint.of_int (c - 48))} =
  end_with_def l c; Words.append_def l (c :: rest); Words.append_def (end_with l c) rest; Words.append_def [] rest; figures_def l; figures_def (end_with l c); figures_def []; amount_def v l; amount_def v (end_with l c);
  match l with [] -> amount_def (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (c - 48))) [] | x :: later -> at_the_end (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (x - 48))) later c rest

(* The first digit is no 0, unless it is the only one. *)
let[@def] is_plain (l : int list) = match l with [] -> false | c :: later -> c <> 48 || (match later with [] -> true | _ -> false)
(* Before [rest] stand the digits of [v] and nothing else. *)
let rec (digits_are @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : int list) :
    {l : int list | Digits.digits v rest === Words.append l rest && figures l && amount 0Z l = v && is_plain l && (v = 0Z || not (l === [48]))} =
  Digits.digits_def v rest;
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then begin
    let l = [c] in Words.append_def l rest; Words.append_def [] rest; figures_def l; figures_def []; amount_def 0Z l; amount_def (Bigint.of_int (c - 48)) []; is_plain_def l; l end
  else begin
    let l = digits_are (Bigint.div v 10Z) (c :: rest) in at_the_end 0Z l c rest; end_with_def l c; let w = end_with l c in is_plain_def l; is_plain_def w; w end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

(* The characters [l] are the number [v]: a minus and the digits of what is above 0, or digits alone. *)
let[@def] is_numeral (l : int list) (v : Bigint.t) =
  match l with
  | 45 :: d -> figures d && is_plain d && Bigint.( < ) 0Z (amount 0Z d) && v = Bigint.neg (amount 0Z d)
  | _ -> figures l && is_plain l && v = amount 0Z l
let (numeral_of @ total) (v : Bigint.t) (rest : int list) : {l : int list | Digits.written v rest === Words.append l rest && is_numeral l v} =
  Digits.written_def v rest;
  if Bigint.( < ) v 0Z then begin let d = digits_are (Bigint.neg v) rest in let l = 45 :: d in Words.append_def l rest; is_numeral_def l v; l end
  else begin let l = digits_are v rest in is_numeral_def l v; figures_def l; l end

(* A blank before each numeral, and the end of the line. *)
let[@def] rec joined (l : int list list) : int list = match l with [] -> [10] | d :: later -> 32 :: Words.append d (joined later)
let[@def] rec are_numerals (l : int list list) (v : Bigint.t list) = match l, v with [], [] -> true | d :: later, x :: more -> is_numeral d x && are_numerals later more | _ -> false
let rec (numerals_of @ total) (v : Bigint.t list) : {l : int list list | numbers_text v [] === joined l && are_numerals l v} =
  numbers_text_def v [];
  match v with
  | [] -> joined_def []; are_numerals_def [] []; []
  | x :: more -> let later = numerals_of more in let d = numeral_of x (numbers_text more []) in let l = d :: later in joined_def l; are_numerals_def l v; l

(* {1 Words}  A letter by its place in the alphabet, from 1 to 26; 0 is the low line between two words. *)

let[@def] letter (k : int) = if k = 0 then 95 else 96 + k
let[@def] rec letters (l : int list) : int list = match l with [] -> [] | k :: later -> letter k :: letters later
let[@def] word_letters (w : word) : int list = match w with
  | Side -> [19; 9; 4; 5] | Found -> [6; 15; 21; 14; 4] | Kept -> [11; 5; 16; 20] | Cell -> [3; 5; 12; 12] | Residual -> [18; 5; 19; 9; 4; 21; 1; 12] | Unjudged -> [21; 14; 10; 21; 4; 7; 5; 4]
  | Eligible -> [5; 12; 9; 7; 9; 2; 12; 5] | Observed -> [15; 2; 19; 5; 18; 22; 5; 4] | Predicted -> [16; 18; 5; 4; 9; 3; 20; 5; 4] | Difference -> [4; 9; 6; 6; 5; 18; 5; 14; 3; 5] | Error -> [5; 18; 18; 15; 18]
  | Observed_share -> [15; 2; 19; 5; 18; 22; 5; 4; 0; 19; 8; 1; 18; 5] | Predicted_share -> [16; 18; 5; 4; 9; 3; 20; 5; 4; 0; 19; 8; 1; 18; 5]
let[@def] map_letters (m : int) : int list = match m with
  | 0 -> [9; 14; 19; 9; 4; 5] | 1 -> [6; 9; 18; 19; 20] | 2 -> [19; 20; 1; 18; 20] | 3 -> [5; 1; 18; 12; 25] | 4 -> [12; 1; 20; 5] | _ -> [4; 5; 14; 19; 9; 20; 25]

(* Up to sixteen letters, written out. *)
let (letters_are @ total) (l : int list) : {u : unit | match l with
      | [] -> letters l === []
      | [a1] -> letters l === [letter a1]
      | [a1; a2] -> letters l === [letter a1; letter a2]
      | [a1; a2; a3] -> letters l === [letter a1; letter a2; letter a3]
      | [a1; a2; a3; a4] -> letters l === [letter a1; letter a2; letter a3; letter a4]
      | [a1; a2; a3; a4; a5] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5]
      | [a1; a2; a3; a4; a5; a6] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6]
      | [a1; a2; a3; a4; a5; a6; a7] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7]
      | [a1; a2; a3; a4; a5; a6; a7; a8] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9; letter a10]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9; letter a10; letter a11]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9; letter a10; letter a11; letter a12]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9; letter a10; letter a11; letter a12; letter a13]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9; letter a10; letter a11; letter a12; letter a13; letter a14]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; a15] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9; letter a10; letter a11; letter a12; letter a13; letter a14; letter a15]
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; a15; a16] -> letters l === [letter a1; letter a2; letter a3; letter a4; letter a5; letter a6; letter a7; letter a8; letter a9; letter a10; letter a11; letter a12; letter a13; letter a14; letter a15; letter a16]
      | _ -> true} =
  letters_def l; match l with [] -> () | _ :: l1 ->
  letters_def l1; match l1 with [] -> () | _ :: l2 ->
  letters_def l2; match l2 with [] -> () | _ :: l3 ->
  letters_def l3; match l3 with [] -> () | _ :: l4 ->
  letters_def l4; match l4 with [] -> () | _ :: l5 ->
  letters_def l5; match l5 with [] -> () | _ :: l6 ->
  letters_def l6; match l6 with [] -> () | _ :: l7 ->
  letters_def l7; match l7 with [] -> () | _ :: l8 ->
  letters_def l8; match l8 with [] -> () | _ :: l9 ->
  letters_def l9; match l9 with [] -> () | _ :: l10 ->
  letters_def l10; match l10 with [] -> () | _ :: l11 ->
  letters_def l11; match l11 with [] -> () | _ :: l12 ->
  letters_def l12; match l12 with [] -> () | _ :: l13 ->
  letters_def l13; match l13 with [] -> () | _ :: l14 ->
  letters_def l14; match l14 with [] -> () | _ :: l15 ->
  letters_def l15; match l15 with [] -> () | _ :: l16 ->
  letters_def l16; ()
let (alphabet @ total) () : {u : unit | letter 0 = 95 && letter 1 = 97 && letter 2 = 98 && letter 3 = 99 && letter 4 = 100 && letter 5 = 101 && letter 6 = 102 && letter 7 = 103 && letter 8 = 104 && letter 9 = 105 && letter 10 = 106 && letter 11 = 107 && letter 12 = 108 && letter 13 = 109 && letter 14 = 110 && letter 15 = 111 && letter 16 = 112 && letter 17 = 113 && letter 18 = 114 && letter 19 = 115 && letter 20 = 116 && letter 21 = 117 && letter 22 = 118 && letter 23 = 119 && letter 24 = 120 && letter 25 = 121 && letter 26 = 122} =
  letter_def 0; letter_def 1; letter_def 2; letter_def 3; letter_def 4; letter_def 5; letter_def 6; letter_def 7; letter_def 8; letter_def 9; letter_def 10; letter_def 11; letter_def 12; letter_def 13; letter_def 14; letter_def 15; letter_def 16; letter_def 17; letter_def 18; letter_def 19; letter_def 20; letter_def 21; letter_def 22; letter_def 23; letter_def 24; letter_def 25; letter_def 26

let (word_told @ total) (w : word) : {u : unit | name w === letters (word_letters w)} = name_def w; word_letters_def w; letters_are (word_letters w); alphabet ()

(* A line is its word, and then its numbers in their order. *)
let (line_told @ total) (l : line) : {t : int list list | line_text l [] === Words.append (letters (word_letters l.word)) (joined t) && are_numerals t l.numbers} =
  line_text_def l []; word_told l.word; numerals_of l.numbers

(* The page of an accepted file is its lines, one behind the other. *)
let[@def] rec one_by_one (l : line list) : int list = match l with [] -> [] | x :: later -> Words.append (line_text x []) (one_by_one later)
let rec (lines_told @ total) (l : line list) : {u : unit | text l === one_by_one l} = text_def l; one_by_one_def l; match l with [] -> () | x :: later -> lines_told later; Texts.line_after x (text later)
let (page_told @ total) (b : Input.accepted) : {u : unit | page b === one_by_one (Line_laws.all_lines b)} = page_def b; Line_laws.all_lines_def b; lines_told (head_from b 0)

(* The page of a refused file is one line: the word "refused", the reason, and for a map its name. *)
let[@def] reason_letters (why : reason) : int list = match why with
  | Length -> [12; 5; 14; 7; 20; 8] | Rows -> [18; 15; 23; 19] | Columns -> [3; 15; 12; 21; 13; 14; 19] | Pixels -> [16; 9; 24; 5; 12; 19] | Period -> [16; 5; 18; 9; 15; 4] | Hectares -> [8; 5; 3; 20; 1; 18; 5; 19]
  | Whole -> [23; 8; 15; 12; 5] | Size _ -> [19; 9; 26; 5] | Value _ -> [22; 1; 12; 21; 5]
let[@def] rest_of_line (why : reason) : int list = match why with Size m | Value m -> 32 :: Words.append (letters (map_letters m)) [10] | _ -> [10]
let (refusal_told @ total) (why : {w : reason | Refusal_laws.names_map w}) :
    {u : unit | refusal why === Words.append (letters [18; 5; 6; 21; 19; 5; 4]) (32 :: Words.append (letters (reason_letters why)) (rest_of_line why))} =
  Refusal_laws.names_map_def why; refusal_def why; reason_name_def why; reason_letters_def why; rest_of_line_def why; alphabet (); letters_are [18; 5; 6; 21; 19; 5; 4]; letters_are (reason_letters why);
  let t = Words.append (reason_name why) [10] in Texts.flat [114; 101; 102; 117; 115; 101; 100; 32] t; Texts.flat [114; 101; 102; 117; 115; 101; 100] (32 :: t);
  Texts.flat (reason_name why) [10]; Texts.flat (letters (reason_letters why)) (rest_of_line why);
  match why with
  | Size m | Value m ->
    map_name_def m; map_letters_def m; letters_are (map_letters m); let n = map_name m in Texts.flat n [10];
    Texts.together (match why with Size _ -> [115; 105; 122; 101; 32] | _ -> [118; 97; 108; 117; 101; 32]) n [10]; Texts.flat [115; 105; 122; 101; 32] (Words.append n [10]); Texts.flat [118; 97; 108; 117; 101; 32] (Words.append n [10])
  | _ -> ()
