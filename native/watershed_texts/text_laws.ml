(* The characters a second time: which piece of the input is which line, which words a line has, and how an answer is written. *)
open Word_spec
open Text_spec
module View = Vox_string_view

(* {1 The characters}  By their numbers alone: 32, 9 and 13 stand between words, 10 ends a line, 45 is the minus, 48 to 57 are the
   digits, 77 alone is the mark, and any other makes a word that is neither. *)

type sort = Between | Feed | Minus | Digit of Bigint.t | Other
let[@def] sort_of (c : int) : sort =
  match c with
  | 32 | 9 | 13 -> Between | 10 -> Feed | 45 -> Minus
  | 48 -> Digit 0Z | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z | 57 -> Digit 9Z
  | _ -> Other
let (sorts @ total) (c : int) :
    {u : unit | match sort_of c with Between -> blank c && not (is_digit c) | Digit d -> is_digit c && Bigint.equal (digit c) d && not (blank c) | Feed | Other | Minus -> not (blank c) && not (is_digit c)} =
  sort_of_def c; blank_def c; is_digit_def c; digit_def c

(* The numbers of the characters of the input from [i] up to and without [stop]. *)
let[@def] rec bytes (b : characters) (i : int) (stop : int) : text = if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: bytes b (i + 1) stop
[@@decreases let i : int = i in let stop : int = stop in if i < 0 || i >= stop then 0 else stop - i]
let rec (bytes_are @ total) (b : characters) (i : int) (stop : int) : {u : unit | chars b i stop === bytes b i stop} =
  chars_def b i stop; bytes_def b i stop; at_def b i; if 0 <= i && i < stop then bytes_are b (i + 1) stop else ()
[@@decreases let i : int = i in let stop : int = stop in if 0 <= i && i < stop then stop - i else 0]

(* {1 The lines of the input}  Put behind one another with a line feed between two of them they are the input, and no line has a line
   feed. A line feed that ends the input begins no line. *)

let[@def] rec append (a : text) (b : text) : text = match a with [] -> b | c :: later -> c :: append later b
let[@def] rec glued (l : text list) : text = match l with [] -> [] | [ w ] -> w | w :: later -> append w (10 :: glued later)
let[@def] rec no_feed (w : text) = match w with [] -> true | c :: later -> c <> 10 && no_feed later
let[@def] rec no_feeds (l : text list) = match l with [] -> true | w :: later -> no_feed w && no_feeds later
(* The end of the input without a line feed that ends it. *)
let[@def] stop_of (b : characters) = let n : int = Iarray.length b in if 0 < n && at b (n - 1) = 10 then n - 1 else n

let rec (end_is @ total) (b : characters) (i : {i : int | 0 <= i && i <= Iarray.length b}) :
    {u : unit | let e = line_end b i in i <= e && e <= Iarray.length b && (e = Iarray.length b || at b e = 10) && no_feed (chars b i e)} =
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

(* The input is cut into these lines: nothing is lost and none is cut once more. An input of one line feed is one empty line. *)
let[@def] cut_into (b : characters) (l : text list) : bool @ ghost = ghost_ (no_feeds l && glued l === bytes b 0 (stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))
let (cut_told @ total) (b : characters) : {u : unit | cut_into b (lines_from b 0)} =
  let l = lines_from b 0 in cut_into_def b l; stop_of_def b; lines_told b 0; bytes_are b 0 (stop_of b)

(* {1 The words of a line}  Put behind one another with one blank, tab or return between two of them, the pieces are the line, and no
   piece has one of these in it. *)

let[@def] rec solid (w : text) = match w with [] -> true | c :: later -> (match sort_of c with Between -> false | _ -> true) && solid later
(* What comes after [w] in [t]. *)
let[@def] rec after (t : text) (w : text) : text option =
  match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then after later more else None)
let[@def] rec is_cut (t : text) (l : text list) =
  match l with
  | [] -> false
  | w :: more ->
    solid w
    && (match after t w with
        | None -> false
        | Some [] -> (match more with [] -> true | _ -> false)
        | Some (c :: later) -> (match sort_of c with Between -> true | _ -> false) && is_cut later more)
let rec (cut_is @ total) (t : text) : {u : unit | is_cut t (cut t)} =
  cut_def t; is_cut_def t (cut t);
  match t with
  | [] -> solid_def []; after_def [] []
  | c :: later ->
    cut_is later; sorts c; solid_def []; after_def t []; is_cut_def later (cut later);
    (match cut later with [] -> () | w :: _ -> solid_def (c :: w); after_def t (c :: w))

let (cut_some @ total) (t : text) : {u : unit | match cut t with [] -> false | _ -> true} = cut_is t; is_cut_def t (cut t)

(* {1 The numbers}  The digits of a word count by their places: the last one once, and each one before it ten times the next. *)

let[@def] rec places (w : text) : Bigint.t = match w with [] -> 1Z | _ :: later -> Bigint.mul (places later) 10Z
let[@def] rec value (w : text) : Bigint.t option =
  match w with
  | [] -> Some 0Z
  | c :: later -> (match sort_of c, value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (places later) d)) | _ -> None)
(* What a word stands for, when it is a number. *)
let[@def] stands_for (w : text) : Bigint.t option =
  match w with
  | [] -> None
  | [ _ ] -> value w
  | c :: later -> (match sort_of c, value later with Minus, Some v -> Some (Bigint.neg v) | _ -> value w)
let rec (value_is @ total) (w : text) : {u : unit | places w = Scan.scale w && value w === (if Scan.all_digits w then Some (Scan.worth w) else None)} =
  places_def w; value_def w; Scan.scale_def w; Scan.all_digits_def w; Scan.worth_def w;
  match w with [] -> () | c :: later -> value_is later; sorts c
let (number_told @ total) (w : text) : {u : unit | number_in w === stands_for w} =
  stands_for_def w; Scan.number_is w; value_is w; number_in_def w;
  match w with [] -> () | c :: later -> value_is later; sorts c; sort_of_def c; Scan.all_digits_def w; value_def w

(* What a piece says: the letter M alone is the mark. *)
let[@def] is_letter (w : text) : bool = match w with c :: later -> c = 77 && (match later with [] -> true | _ -> false) | [] -> false
let[@def] meaning (w : text) : word = if is_letter w then Word None else match stands_for w with Some v -> Word (Some v) | None -> Odd
let (meaning_told @ total) (w : text) : {u : unit | word_in w === meaning w} = word_in_def w; meaning_def w; is_letter_def w; number_told w
(* The words of a line: what each piece says that is not empty. *)
let[@def] rec said (l : text list) : word list = match l with [] -> [] | w :: later -> (match w with [] -> said later | _ -> meaning w :: said later)
let rec (said_is @ total) (l : text list) : {u : unit | words_of l === said l} =
  words_of_def l; said_def l; match l with [] -> () | w :: later -> said_is later; meaning_told w

(* {1 How an answer is written} *)

(* The values with one blank between two of them. *)
let[@def] rec spoken (l : Bigint.t option list) : text = match l with [] -> [] | v :: later -> (match later with [] -> value_text v [] | _ -> value_text v (32 :: spoken later))

let (last_is @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) : {u : unit | let c = last_digit v in is_digit c && not (blank c) && c <> 45 && c <> 10 && Bigint.equal (digit c) (Bigint.modulo v 10Z)} =
  let c = last_digit v in last_digit_def v; is_digit_def c; blank_def c; digit_def c

let rec (digits_end @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (r : text) (e : text) : {u : unit | digits v (append r e) === append (digits v r) e} =
  digits_def v r; digits_def v (append r e); let c = last_digit v in append_def (c :: r) e; if Bigint.( < ) v 10Z then () else digits_end (Bigint.div v 10Z) (c :: r) e
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (written_end @ total) (v : Bigint.t) (r : text) (e : text) : {u : unit | written v (append r e) === append (written v r) e} =
  written_def v r; written_def v (append r e); if Bigint.( < ) v 0Z then begin digits_end (Bigint.neg v) r e; append_def (45 :: digits (Bigint.neg v) r) e end else digits_end v r e
let (value_end @ total) (v : Bigint.t option) (r : text) (e : text) : {u : unit | value_text v (append r e) === append (value_text v r) e} =
  value_text_def v r; value_text_def v (append r e); match v with None -> append_def (77 :: r) e | Some v -> written_end v r e
let rec (line_is @ total) (l : Bigint.t option list) : {u : unit | line_text l === append (spoken l) [ 10 ]} =
  line_text_def l; spoken_def l; append_def [] [ 10 ];
  match l with [] -> () | v :: later -> line_is later; value_end v [] [ 10 ]; let r = 32 :: spoken later in append_def r [ 10 ]; value_end v r [ 10 ]

(* The digits of [v] in front of a text belong to its first word, and are read as [v]. *)
let rec (digits_cut @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (r : text) :
    {u : unit | match cut r with [] -> false | w :: more -> cut (digits v r) === digits v w :: more && digits_from 0Z (digits v w) === digits_from v w && (match digits v w with c :: _ -> is_digit c && c <> 45 | [] -> false)} =
  let c = last_digit v in
  last_is v; cut_some r; cut_def (c :: r); digits_def v r;
  match cut r with
  | [] -> ()
  | w :: _ ->
    digits_def v w; digits_from_def 0Z (c :: w);
    if Bigint.( < ) v 10Z then () else begin let u = Bigint.div v 10Z in digits_cut u (c :: r); digits_from_def u (c :: w) end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
(* A number is read back up to the blank after it, and what follows is read as if it stood alone. *)
let (written_cut @ total) (v : Bigint.t) (r : {r : text | match r with [] -> true | c :: _ -> blank c}) :
    {u : unit | match cut r with [] -> false | w :: more -> cut (written v r) === written v [] :: more && w === [] && number_in (written v []) === Some v && (match written v [] with [] -> false | _ -> true)} =
  cut_def r; written_def v r; written_def v []; digits_from_def v []; digits_from_def (Bigint.neg v) [];
  (match r with [] -> () | _ :: later -> cut_some later);
  let w = written v [] in number_in_def w; blank_def 45;
  if Bigint.( < ) v 0Z then begin digits_cut (Bigint.neg v) r; cut_def (45 :: digits (Bigint.neg v) r) end else digits_cut v r
(* A number is no M. *)
let (no_letter @ total) (v : Bigint.t) : {u : unit | word_in (written v []) === Word (Some v)} =
  written_cut v []; let w = written v [] in word_in_def w; number_in_def w; digits_from_def 0Z w; is_digit_def 77
let (value_cut @ total) (v : Bigint.t option) (r : {r : text | match r with [] -> true | c :: _ -> blank c}) :
    {u : unit | match cut r with [] -> false | w :: more -> cut (value_text v r) === value_text v [] :: more && w === [] && word_in (value_text v []) === Word v && (match value_text v [] with [] -> false | _ -> true)} =
  value_text_def v r; value_text_def v [];
  match v with
  | None -> cut_def (77 :: r); blank_def 77; cut_def r; word_in_def [ 77 ]; (match r with [] -> () | _ :: later -> cut_some later)
  | Some v -> written_cut v r; no_letter v
let[@def] rec whole (l : Bigint.t option list) : word list = match l with [] -> [] | v :: later -> Word v :: whole later
let rec (read_back @ total) (l : Bigint.t option list) : {u : unit | words_of (cut (spoken l)) === whole l} =
  spoken_def l; whole_def l; cut_def []; words_of_def [ [] ]; words_of_def []; whole_def [];
  match l with
  | [] -> ()
  | v :: later ->
    blank_def 32; value_cut v []; words_of_def (value_text v [] :: []);
    (match later with [] -> () | _ -> read_back later; let r = 32 :: spoken later in value_cut v r; cut_def r; cut_some (spoken later);
      words_of_def (value_text v [] :: cut (spoken later)))

(* What stands before the next character: 0 a blank or nothing, 1 a minus, 2 a digit, 3 a digit 0 that begins its number, 4 the letter M. One blank
   stands between two values, none before the first and after the last, a minus only in front of 1 to 9, a number of two digits or more does not
   begin with 0, and the letter M stands alone. The only line feed is the last character. *)
let[@def] rec neat (place : int) (t : text) =
  match t with
  | [ 10 ] -> 2 <= place
  | 32 :: rest -> 2 <= place && neat 0 rest
  | 45 :: rest -> place = 0 && neat 1 rest
  | 77 :: rest -> place = 0 && neat 4 rest
  | 48 :: rest -> place <> 1 && place <> 3 && place <> 4 && neat (if place = 0 then 3 else 2) rest
  | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && place <> 4 && neat 2 rest
  | _ -> false
let rec (neat_digits @ total) (place : {p : int | 0 <= p && p <= 1}) (v : {v : Bigint.t | Bigint.( <= ) (if place = 1 then 1Z else 0Z) v}) (r : text) :
    {u : unit | neat place (digits v r) = neat (if Bigint.equal v 0Z then 3 else 2) r} =
  let c = last_digit v in digits_def v r; last_digit_def v; neat_def place (c :: r); neat_def 2 (c :: r);
  if Bigint.( < ) v 10Z then () else neat_digits place (Bigint.div v 10Z) (c :: r)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (neat_number @ total) (v : Bigint.t) (r : text) : {u : unit | neat 0 (written v r) = neat (if Bigint.equal v 0Z then 3 else 2) r} =
  written_def v r; if Bigint.( < ) v 0Z then begin let l = digits (Bigint.neg v) r in neat_def 0 (45 :: l); neat_digits 1 (Bigint.neg v) r end else neat_digits 0 v r
let (neat_value @ total) (v : Bigint.t option) (r : text) : {u : unit | neat 0 (value_text v r) = neat (match v with None -> 4 | Some v -> if Bigint.equal v 0Z then 3 else 2) r} =
  value_text_def v r; match v with None -> neat_def 0 (77 :: r) | Some v -> neat_number v r
let rec (neat_line @ total) (l : {l : Bigint.t option list | match l with [] -> false | _ -> true}) : {u : unit | neat 0 (line_text l)} =
  line_text_def l; match l with [] -> () | v :: later ->
    neat_value v [ 10 ]; neat_def 2 [ 10 ]; neat_def 3 [ 10 ]; neat_def 4 [ 10 ];
    (match later with [] -> () | _ -> neat_line later; let r = 32 :: line_text later in neat_value v r; neat_def 2 r; neat_def 3 r; neat_def 4 r)

(* A line without its last character. *)
let[@def] rec bare (t : text) : text = match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: bare later)
let rec (bare_is @ total) (w : text) (c : int) : {u : unit | bare (append w [ c ]) === w} =
  append_def w [ c ]; append_def [] [ c ]; bare_def (append w [ c ]); match w with [] -> bare_def [] | _ :: later -> bare_is later c; append_def later [ c ]

(* One line feed, and that at the end. *)
let[@def] rec one_line (t : text) : bool = match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && one_line later)
let rec (neat_one @ total) (place : int) (t : {t : text | neat place t}) : {u : unit | one_line t} =
  neat_def place t; one_line_def t;
  match t with [] -> () | c :: rest -> if c = 10 then () else begin let next = if c = 32 then 0 else if c = 45 then 1 else if c = 77 then 4 else if c = 48 then (if place = 0 then 3 else 2) else 2 in neat_def next rest; neat_one next rest end
(* [out] is written for the values [l]: it is neat, and a reader who cuts it as an input finds these values. *)
let[@def] is_line_of (l : Bigint.t option list) (out : text) : bool @ ghost = ghost_ (neat 0 out && one_line out && said (cut (bare out)) === whole l)
let (written_told @ total) (l : {l : Bigint.t option list | match l with [] -> false | _ -> true}) : {u : unit | is_line_of l (line_text l)} =
  is_line_of_def l (line_text l); neat_line l; neat_one 0 (line_text l); line_is l; bare_is (spoken l) 10; read_back l; said_is (cut (spoken l))
