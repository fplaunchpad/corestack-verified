(* Laws of the numbers in texts, in other words. *)
open Bigint
open Decimal

(* {1 The form of a number}  Its parts, and the text that they make. *)

let[@def] rec all_digits (l : text) = match l with [] -> true | c :: rest -> Stdlib.( < ) 47 c && Stdlib.( < ) c 58 && all_digits rest
let[@def] rec join (l : text) (rest : text) : text = match l with [] -> rest | c :: more -> c :: join more rest
let[@def] rec long (l : text) : t = match l with [] -> 0Z | _ :: rest -> 1Z + long rest
(* Each digit times its place value. *)
let[@def] rec number (l : text) : t = match l with [] -> 0Z | c :: rest -> (of_int c - 48Z) * ten (long rest) + number rest

type sign = Nothing | Plus | Minus
let[@def] put_sign (s : sign) (rest : text) : text = match s with Nothing -> rest | Plus -> 43 :: rest | Minus -> 45 :: rest
let[@def] signs (s : sign) (v : t) = match s with Minus -> ~-v | _ -> v
type power = No_power | Power of int * sign * text
type parts = { sign : sign; front : text; point : bool; back : text; power_ : power }

let[@def] power_text (p : power) : text = match p with No_power -> [] | Power (e, s, k) -> e :: put_sign s k
let[@def] text_of (p : parts) : text = put_sign p.sign (join p.front (if p.point then 46 :: join p.back (power_text p.power_) else power_text p.power_))
let[@def] power_well (p : power) = match p with No_power -> true | Power (e, _, k) -> (Stdlib.( = ) e 101 || Stdlib.( = ) e 69) && all_digits k && 0Z < long k
let[@def] well (p : parts) = all_digits p.front && all_digits p.back && (p.point || (match p.back with [] -> true | _ -> false)) && 0Z < long p.front + long p.back && power_well p.power_
let[@def] power_of (p : power) = match p with No_power -> 0Z | Power (_, s, k) -> signs s (number k)

(* {1 A text of this form has the value of its digits} *)

let rec (long_above @ total) (l : text) : {u : unit | 0Z <= long l && Stdlib.( = ) (long l = 0Z) (l === [])} = ghost_ (long_def l; match l with [] -> () | _ :: rest -> long_above rest)

(* What does not begin with a digit. *)
let[@def] stops (l : text) = match l with [] -> true | c :: _ -> not (is_digit c)
let rec (digits_are @ total) (v : t) (n : t) (l : {l : text | all_digits l}) (rest : {r : text | stops r}) :
    {u : unit | digits v n (join l rest) === { value = v * ten (long l) + number l; count = n + long l; after = rest }} =
  ghost_ (digits_def v n (join l rest); join_def l rest; all_digits_def l; long_def l; number_def l; stops_def rest; ten_def (long l); long_above l;
  match l with
  | [] -> ()
  | c :: more -> is_digit_def c; figure_def c; long_above more; digits_are (10Z * v + figure c) (n + 1Z) more rest;
    let _ : {u : unit | (10Z * v + figure c) * ten (long more) = v * (10Z * ten (long more)) + figure c * ten (long more)} = () in ())
let (sign_read @ total) (s : sign) (l : text) (rest : {r : text | all_digits l && stops r && (0Z < long l || (match r with c :: _ -> Stdlib.( = ) c 46 | [] -> false))}) :
    {u : unit | signed (put_sign s (join l rest)) === { minus = (match s with Minus -> true | _ -> false); body = join l rest }} =
  ghost_ (put_sign_def s (join l rest); signed_def (put_sign s (join l rest)); join_def l rest; all_digits_def l; long_def l)
let rec (join_nothing @ total) (l : text) : {u : unit | join l [] === l} = ghost_ (join_def l []; match l with [] -> () | _ :: rest -> join_nothing rest)
let (power_read @ total) (p : {p : power | power_well p}) : {u : unit | exponent (power_text p) === Some (power_of p) && stops (power_text p)} =
  ghost_ (power_well_def p; power_text_def p; power_of_def p; exponent_def (power_text p); stops_def (power_text p);
  match p with
  | No_power -> ()
  | Power (e, s, k) -> join_nothing k; stops_def []; sign_read s k []; digits_are 0Z 0Z k []; signs_def s (number k); with_sign_def (match s with Minus -> true | _ -> false) (number k); is_digit_def e)
let (value_is @ total) (p : {p : parts | well p}) :
    {u : unit | decimal (text_of p) === Some { size = signs p.sign (number p.front * ten (long p.back) + number p.back); power = power_of p.power_ - long p.back }} =
  ghost_ (well_def p; text_of_def p; power_read p.power_; let tail = power_text p.power_ in
    let rest = if p.point then 46 :: join p.back tail else tail in
    decimal_def (text_of p); stops_def rest; is_digit_def 46; long_above p.back; sign_read p.sign p.front rest; digits_are 0Z 0Z p.front rest; long_above p.front; long_above p.back; long_def p.back; number_def p.back; ten_def 0Z;
    let v = number p.front * ten (long p.back) + number p.back in with_sign_def (match p.sign with Minus -> true | _ -> false) v; signs_def p.sign v;
    power_text_def p.power_; power_well_def p.power_;
    if p.point then digits_are (number p.front) 0Z p.back tail else ())

(* {1 Every text that has a value is of this form} *)

(* The digits at the front of a text. *)
let rec (taken @ total) (v : t) (n : t) (l : text) : {d : text | all_digits d && l === join d (digits v n l).after && stops (digits v n l).after} @ ghost =
  ghost_ (digits_def v n l;
  match l with
  | c :: rest when is_digit c -> let d = taken (10Z * v + figure c) (n + 1Z) rest in is_digit_def c; all_digits_def (c :: d); join_def (c :: d) (digits v n l).after; c :: d
  | _ -> all_digits_def []; join_def [] l; stops_def l; [])
let (sign_taken @ total) (l : text) : {s : sign | l === put_sign s (signed l).body} @ ghost =
  ghost_ (signed_def l; match l with 45 :: rest -> put_sign_def Minus rest; Minus | 43 :: rest -> put_sign_def Plus rest; Plus | _ -> put_sign_def Nothing l; Nothing)
let (form @ total) (l : {l : text | match decimal l with Some _ -> true | None -> false}) : {p : parts | well p && text_of p === l} @ ghost =
  ghost_ (decimal_def l;
    let s = signed l in let sign = sign_taken l in
    let a = digits 0Z 0Z s.body in let front = taken 0Z 0Z s.body in digits_are 0Z 0Z front a.after; long_above front;
    let point = (match a.after with 46 :: _ -> true | _ -> false) in
    let tail = (match a.after with 46 :: rest -> (digits a.value 0Z rest).after | _ -> a.after) in
    let back = (match a.after with 46 :: rest -> let d = taken a.value 0Z rest in digits_are a.value 0Z d tail; d | _ -> []) in
    all_digits_def []; long_def []; exponent_def tail; long_above back;
    let power_ = (match tail with
      | [] -> No_power
      | c :: rest -> let s = signed rest in let k = sign_taken rest in let d = taken 0Z 0Z s.body in digits_are 0Z 0Z d (digits 0Z 0Z s.body).after; join_nothing d; Power (c, k, d)) in
    power_well_def power_; power_text_def power_;
    let p = { sign; front; point; back; power_ } in well_def p; text_of_def p; p)

(* {1 A whole number that is written is read as itself} *)

(* As many digits as [v] has. *)
let[@def] rec many (v : t) : t = if v < 10Z then 1Z else many (v / 10Z) + 1Z
[@@decreases if v < 0Z then 0Z else v]
let (letter_is @ total) (v : t) : {u : unit | is_digit (letter v) && figure (letter v) = modulo v 10Z} = ghost_ (letter_def v; is_digit_def (letter v); figure_def (letter v))
let rec (after_read @ total) (v : {v : t | 0Z <= v}) (rest : text) : {u : unit | digits 0Z 0Z (written_after v rest) === digits v (many v) rest && 0Z < many v && (match written_after v rest with c :: _ -> is_digit c | [] -> false)} =
  ghost_ (written_after_def v rest; many_def v; letter_is v;
  if v < 10Z then digits_def 0Z 0Z (letter v :: rest)
  else begin let u = v / 10Z in after_read u (letter v :: rest); digits_def u (many u) (letter v :: rest) end)
[@@decreases if v < 0Z then 0Z else v]
let (read_back @ total) (v : t) : {u : unit | whole (written v []) === Some v} =
  ghost_ (written_def v []; whole_def (written v []); signed_def (written v []); let a = if v < 0Z then ~-v else v in after_read a []; digits_def a (many a) [];
    with_sign_def (v < 0Z) a; (match written_after a [] with c :: _ -> is_digit_def c | [] -> ()))

(* {1 Powers that are not worked out} *)

let rec (ten_grows @ total) (k : t) (l : {l : t | k <= l}) : {u : unit | 1Z <= ten k && ten k <= ten l} =
  ghost_ (ten_def k; ten_def l; if l <= 0Z then () else begin ten_grows (if k <= 0Z then 0Z else k - 1Z) (l - 1Z); ten_def 0Z end)
[@@decreases if l < 0Z then 0Z else l]
(* The true value is [size] times 10^[power]. Beyond the 60th power of 10 a number from 1 on is above 10^60, and a number below
   10^40 has nearest number 0. *)
let (far_above @ total) (size : {s : t | 1Z <= s}) (power : {p : t | 60Z < p}) : {u : unit | ten 60Z <= size * ten power && ten 60Z <= scaled size power} =
  ghost_ (scaled_def size power; ten_grows 60Z power; ten_grows 0Z 60Z)
let (far_below @ total) (size : {s : t | ~-(ten 40Z) < s && s < ten 40Z}) (power : {p : t | p < -60Z}) : {u : unit | scaled size power = 0Z && Real_spec.nearest size (ten (~-power)) = 0Z} =
  ghost_ (scaled_def size power; ten_grows 40Z 59Z; ten_grows 59Z 60Z; ten_def 60Z; ten_grows 60Z (~-power); Real_spec.nearest_def size (ten 60Z); Real_spec.nearest_def size (ten (~-power)))
(* A text of at most 40 characters has a size below 10^40. *)
let rec (number_below @ total) (l : {l : text | all_digits l}) : {u : unit | 0Z <= number l && number l < ten (long l)} =
  ghost_ (number_def l; long_def l; all_digits_def l; ten_def (long l); long_above l; match l with [] -> () | c :: rest -> number_below rest; long_above rest;
    let _ : {u : unit | (of_int c - 48Z) * ten (long rest) <= 9Z * ten (long rest)} = () in let _ : {u : unit | 0Z <= (of_int c - 48Z) * ten (long rest)} = () in ())
let (ten_8 @ total) () : {u : unit | ten 1Z = 10Z && ten 8Z = 100_000_000Z} =
  ghost_ (ten_def 1Z; ten_def 0Z; ten_def 2Z; ten_def 3Z; ten_def 4Z; ten_def 5Z; ten_def 6Z; ten_def 7Z; ten_def 8Z)

(* A stored area with more than 40 characters is no number. *)
let (too_long @ total) (l : {l : text | 41Z <= letters l}) : {u : unit | stored_area l === None} = ghost_ (stored_area_def l)

(* {1 A number between spaces}  [a] spaces, the text of the number, and [b] spaces. A space is the character 32. *)

let[@def] rec blanks (n : t) (rest : text) : text = if n <= 0Z then rest else 32 :: blanks (n - 1Z) rest
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec spaceless (l : text) = match l with [] -> true | c :: rest -> not (Stdlib.( = ) c 32) && spaceless rest
let[@def] between (a : t) (p : parts) (b : t) : text = blanks a (join (text_of p) (blanks b []))

let rec (blanks_gone @ total) (n : t) (rest : text) : {u : unit | without_spaces (blanks n rest) === without_spaces rest && Stdlib.( = ) (only_spaces (blanks n rest)) (only_spaces rest)} =
  ghost_ (blanks_def n rest; if n <= 0Z then () else begin blanks_gone (n - 1Z) rest; let l = blanks n rest in without_spaces_def l; only_spaces_def l end)
[@@decreases if n < 0Z then 0Z else n]
let rec (word_stays @ total) (l : {l : text | spaceless l}) (b : t) :
    {u : unit | before_spaces (join l (blanks b [])) === l && (match l with [] -> true | _ -> not (only_spaces (join l (blanks b []))) && without_spaces (join l (blanks b [])) === join l (blanks b []))} =
  ghost_ (let m = blanks b [] in join_def l m; spaceless_def l; blanks_gone b []; only_spaces_def []; before_spaces_def (join l m); before_spaces_def []; only_spaces_def (join l m); without_spaces_def (join l m);
    match l with [] -> () | _ :: rest -> word_stays rest b)
let rec (digits_spaceless @ total) (l : {l : text | all_digits l}) (rest : text) : {u : unit | Stdlib.( = ) (spaceless (join l rest)) (spaceless rest)} =
  ghost_ (all_digits_def l; join_def l rest; spaceless_def (join l rest); match l with [] -> () | _ :: more -> digits_spaceless more rest)
let (sign_spaceless @ total) (s : sign) (l : text) : {u : unit | Stdlib.( = ) (spaceless (put_sign s l)) (spaceless l)} = ghost_ (put_sign_def s l; spaceless_def (45 :: l); spaceless_def (43 :: l))
let (number_spaceless @ total) (p : {p : parts | well p}) : {u : unit | spaceless (text_of p) && not (text_of p === [])} =
  ghost_ (well_def p; text_of_def p; power_well_def p.power_; power_text_def p.power_; spaceless_def [];
    (match p.power_ with No_power -> () | Power (e, s, k) -> join_nothing k; digits_spaceless k []; sign_spaceless s k; spaceless_def (e :: put_sign s k));
    let tail = power_text p.power_ in digits_spaceless p.back tail; let rest = if p.point then 46 :: join p.back tail else tail in spaceless_def (46 :: join p.back tail); digits_spaceless p.front rest;
    let l = join p.front rest in sign_spaceless p.sign l; put_sign_def p.sign l; join_def p.front rest; long_def p.front; long_def p.back)
(* The spaces are taken away, all of them, and nothing of the number. *)
let (number_stays @ total) (a : t) (p : {p : parts | well p}) (b : t) : {u : unit | trimmed (between a p b) === text_of p && trimmed (text_of p) === text_of p} =
  ghost_ (number_spaceless p; let l = text_of p in between_def a p b; let m = join l (blanks b []) in trimmed_def (between a p b); blanks_gone a m; word_stays l b;
    trimmed_def l; word_stays l 0Z; blanks_def 0Z []; join_nothing l)
let rec (letters_above @ total) (l : text) : {u : unit | 0Z <= letters l} = ghost_ (letters_def l; match l with [] -> () | _ :: rest -> letters_above rest)
let rec (letters_behind @ total) (l : text) (m : text) : {u : unit | letters l <= letters (join l m)} =
  ghost_ (letters_def l; join_def l m; letters_def (join l m); letters_above m; match l with [] -> () | _ :: rest -> letters_behind rest m)
let rec (letters_before @ total) (a : t) (l : text) : {u : unit | letters l <= letters (blanks a l)} =
  ghost_ (blanks_def a l; letters_def (blanks a l); if a <= 0Z then () else letters_before (a - 1Z) l)
[@@decreases if a < 0Z then 0Z else a]
(* A number between spaces has the stored area of the number, as long as there are at most 40 characters. *)
let (stored_between @ total) (a : t) (p : {p : parts | well p}) (b : {b : t | letters (between a p b) <= 40Z}) :
    {u : unit | letters (text_of p) <= 40Z && stored_area (between a p b) === stored_area (text_of p)} =
  ghost_ (number_stays a p b; let l = text_of p in
    between_def a p b; letters_behind l (blanks b []); letters_before a (join l (blanks b [])); stored_area_def (between a p b); stored_area_def l)
(* And no other text has one: it is a number between spaces, and has at most 40 characters. *)
let rec (front_spaces @ total) (l : text) : {n : t | l === blanks n (without_spaces l) && 0Z <= n} @ ghost =
  ghost_ (without_spaces_def l; match l with 32 :: rest -> let n = front_spaces rest in blanks_def (n + 1Z) (without_spaces l); n + 1Z | _ -> blanks_def 0Z l; 0Z)
let rec (all_spaces @ total) (l : {l : text | only_spaces l}) : {n : t | l === blanks n [] && 0Z <= n} @ ghost =
  ghost_ (only_spaces_def l; match l with [] -> blanks_def 0Z []; 0Z | _ :: rest -> let n = all_spaces rest in blanks_def (n + 1Z) []; n + 1Z)
let rec (back_spaces @ total) (l : text) : {n : t | l === join (before_spaces l) (blanks n []) && 0Z <= n} @ ghost =
  ghost_ (before_spaces_def l; only_spaces_def l; join_def (before_spaces l) []; blanks_def 0Z [];
    if only_spaces l then begin let n = all_spaces l in join_def [] (blanks n []); n end
    else match l with [] -> 0Z | _ :: rest -> let n = back_spaces rest in join_def (before_spaces l) (blanks n []); n)
type spaced = { spaces_before : t; inner : parts; spaces_behind : t }
let (stored_form @ total) (l : {l : text | match stored_area l with Some _ -> true | None -> false}) :
    {s : spaced | l === between s.spaces_before s.inner s.spaces_behind && well s.inner && letters l <= 40Z} @ ghost =
  ghost_ (stored_area_def l; trimmed_def l; let p = form (trimmed l) in let m = without_spaces l in let a = front_spaces l in let b = back_spaces m in between_def a p b; { spaces_before = a; inner = p; spaces_behind = b })

(* What the stored area of a number is. In square centimetres it is [size] times 10^[e], rounded when [e] is below 0. *)
let (stored_is @ total) (p : {p : parts | well p && 0Z <= 40Z - letters (text_of p)}) :
    {u : unit | match stored_area (text_of p) with
      | None -> false
      | Some v ->
        let size = signs p.sign (number p.front * ten (long p.back) + number p.back) in let e = power_of p.power_ - long p.back + 8Z in
        if e < 0Z then (if -61Z < e then Figure_laws.Fact.is_nearest size (ten (~-e)) v else v = Real_spec.nearest size (ten 60Z)) else (if 61Z <= e then v = size * ten 60Z else v = size * ten e)} =
  ghost_ (value_is p; number_stays 0Z p 0Z; stored_area_def (text_of p); let size = signs p.sign (number p.front * ten (long p.back) + number p.back) in let e = power_of p.power_ - long p.back + 8Z in
    scaled_def size e; if e < 0Z then begin ten_grows 0Z (~-e); Figure_laws.Fact.nearest_is size (ten (~-e)) end else ())

(* {1 Whole numbers: every text that is one, and how one is written} *)

(* A sign or none and at least one digit. *)
type numeral = { mark : sign; figures : text }
let[@def] numeral_well (n : numeral) = all_digits n.figures && 0Z < long n.figures
let[@def] numeral_text (n : numeral) : text = put_sign n.mark n.figures
let[@def] numeral (n : numeral) : t = signs n.mark (number n.figures)
let (numeral_read @ total) (n : {n : numeral | numeral_well n}) : {u : unit | whole (numeral_text n) === Some (numeral n)} =
  ghost_ (numeral_well_def n; numeral_text_def n; numeral_def n; let l = n.figures in join_nothing l; stops_def []; sign_read n.mark l []; digits_are 0Z 0Z l []; whole_def (numeral_text n);
    signs_def n.mark (number l); with_sign_def (match n.mark with Minus -> true | _ -> false) (number l))
let (whole_form @ total) (l : {l : text | match whole l with Some _ -> true | None -> false}) : {n : numeral | numeral_well n && numeral_text n === l && whole l === Some (numeral n)} @ ghost =
  ghost_ (whole_def l; let s = signed l in let mark = sign_taken l in let d = taken 0Z 0Z s.body in digits_are 0Z 0Z d (digits 0Z 0Z s.body).after; join_nothing d;
    let n = { mark; figures = d } in numeral_well_def n; numeral_text_def n; numeral_read n; n)

(* The one way in which a number is written: digits without a 0 in front, except for 0 itself, and a minus before them when it is
   below 0. There is never a plus. *)
let[@def] one_way (l : text) = match l with 43 :: _ -> false | 48 :: _ :: _ -> false | 45 :: 48 :: _ -> false | _ -> true
let rec (after_plain @ total) (v : {v : t | 0Z <= v}) (rest : text) :
    {u : unit | (match written_after v rest with c :: more -> Stdlib.( <= ) 48 c && Stdlib.( < ) c 58 && (0Z < v && not (Stdlib.( = ) c 48) || v = 0Z && more === rest) | [] -> false)} =
  ghost_ (written_after_def v rest; letter_is v; is_digit_def (letter v); figure_def (letter v); if v < 10Z then () else after_plain (v / 10Z) (letter v :: rest))
[@@decreases if v < 0Z then 0Z else v]
let (written_one_way @ total) (v : t) : {u : unit | one_way (written v []) && whole (written v []) === Some v} =
  ghost_ (read_back v; written_def v []; after_plain (if v < 0Z then ~-v else v) []; one_way_def (written v []))
