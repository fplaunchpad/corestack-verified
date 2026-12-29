(* The words of a line, read from its end to its beginning without a list of its characters. *)
open Question_spec
open Text_spec
module View = Vox_string_view

(* {1 Digits by their places} *)

let[@def] rec all_digits (w : text) = match w with [] -> true | c :: later -> is_digit c && all_digits later
(* 10 to the power of the number of digits, and what the digits are worth. *)
let[@def] rec scale (w : text) : Bigint.t = match w with [] -> 1Z | _ :: later -> Bigint.mul 10Z (scale later)
let[@def] rec worth (w : text) : Bigint.t = match w with [] -> 0Z | c :: later -> Bigint.add (Bigint.mul (digit c) (scale later)) (worth later)

let (step @ total) (v : Bigint.t) (d : Bigint.t) (s : Bigint.t) (r : Bigint.t) :
    {u : unit | Bigint.add (Bigint.mul (Bigint.add (Bigint.mul 10Z v) d) s) r = Bigint.add (Bigint.mul v (Bigint.mul 10Z s)) (Bigint.add (Bigint.mul d s) r)} = ()

let rec (by_places @ total) (v : Bigint.t) (w : text) :
    {u : unit | digits_from v w === (if all_digits w then Some (Bigint.add (Bigint.mul v (scale w)) (worth w)) else None)} =
  digits_from_def v w; all_digits_def w; scale_def w; worth_def w;
  match w with [] -> () | c :: later -> let next = Bigint.add (Bigint.mul 10Z v) (digit c) in by_places next later; step v (digit c) (scale later) (worth later)

let (number_is @ total) (w : text) :
    {u : unit | match w with
      | [] -> true
      | c :: later -> number_in w === (if c = 45 then (if all_digits later && (match later with [] -> false | _ -> true) then Some (Bigint.sub 0Z (worth later)) else None) else if all_digits w then Some (worth w) else None)} =
  number_in_def w; match w with [] -> () | _ :: later -> by_places 0Z later; by_places 0Z w

(* {1 The scan} *)

(* A word that is no whole number is none with more in front of it either. *)
let[@def] wrong (w : text) = match w with [] -> false | _ -> (match number_in w with None -> true | Some _ -> false)
let (longer_wrong @ total) (c : int) (w : {w : text | wrong w}) : {u : unit | wrong (c :: w)} =
  wrong_def w; wrong_def (c :: w); number_is w; number_is (c :: w); all_digits_def (c :: w); all_digits_def w; is_digit_def 45

(* Up to 15 digits are kept in two numbers of the machine: [a], what they are worth, and [p], 10 to the power of how many they are. The digits behind them are
   worth [v] and have the scale [s]. So a large number is multiplied once for 15 digits. *)
type digits_ = { a : int; p : int; v : Bigint.t; s : Bigint.t }
let[@def] is_small (d : digits_) = 0 <= d.a && d.a < 1_000_000_000_000_000 && 1 <= d.p && d.p <= 1_000_000_000_000_000
let[@def] sum_of (d : digits_) : Bigint.t = Bigint.add (Bigint.mul (Bigint.of_int d.a) d.s) d.v
let[@def] scale_of (d : digits_) : Bigint.t = Bigint.mul (Bigint.of_int d.p) d.s
(* The piece at the front so far: nothing, digits with what they are worth and their scale, a minus and digits, or what is no whole number. *)
type front = Nothing | Digits of digits_ | Minus of Bigint.t | Wrong
let[@def] is_front (f : front) (w : text) =
  match f, w with
  | Nothing, [] -> true
  | Digits d, _ :: _ -> is_small d && all_digits w && Bigint.equal (sum_of d) (worth w) && Bigint.equal (scale_of d) (scale w)
  | Minus v, c :: later -> c = 45 && all_digits later && (match later with [] -> false | _ -> true) && Bigint.equal v (Bigint.sub 0Z (worth later))
  | Wrong, _ -> wrong w
  | _ -> false
let[@def] put (f : front) (l : word list) : word list = match f with Nothing -> l | Digits d -> Some (sum_of d) :: l | Minus v -> Some v :: l | Wrong -> None :: l

let (front_number @ total) (f : front) (w : {w : text | is_front f w}) (more : text list) : {u : unit | words_of (w :: more) === put f (words_of more)} =
  is_front_def f w; put_def f (words_of more); words_of_def (w :: more); number_is w; is_digit_def 45; all_digits_def w; wrong_def w

(* One digit more in front of the others. *)
let (ahead @ total) (n : Bigint.t) (a : Bigint.t) (p : Bigint.t) (v : Bigint.t) (s : Bigint.t) :
    {u : unit | Bigint.add (Bigint.mul (Bigint.add (Bigint.mul n p) a) s) v = Bigint.add (Bigint.mul n (Bigint.mul p s)) (Bigint.add (Bigint.mul a s) v) && Bigint.mul (Bigint.mul 10Z p) s = Bigint.mul 10Z (Bigint.mul p s)} = ()
(* [p], taken [n] times, for a digit [n]. The numbers of the machine do not wrap round here. *)
let (once_more @ total) (n : Bigint.t) (p : Bigint.t) : {u : unit | Bigint.mul n p = Bigint.add (Bigint.mul (Bigint.sub n 1Z) p) p && (not (Bigint.equal n 0Z) || Bigint.mul n p = 0Z)} = ()
let rec (times @ total) (n : {n : int | 0 <= n && n <= 9}) (p : {p : int | 1 <= p && p <= 10_000_000_000_000}) :
    {r : int | 0 <= r && r <= 90_000_000_000_000 && Bigint.of_int r = Bigint.mul (Bigint.of_int n) (Bigint.of_int p)} =
  ghost_ (once_more (Bigint.of_int n) (Bigint.of_int p));
  if n = 0 then 0 else times (n - 1) p + p
[@@decreases let n : int = n in if n < 0 then 0 else n]
let (one_more @ total) (n : {n : int | 0 <= n && n <= 9}) (d : {d : digits_ | is_small d}) :
    {e : digits_ | is_small e && sum_of e = Bigint.add (Bigint.mul (Bigint.of_int n) (scale_of d)) (sum_of d) && scale_of e = Bigint.mul 10Z (scale_of d)} =
  ghost_ (is_small_def d; sum_of_def d; scale_of_def d);
  if d.p <= 10_000_000_000_000 && d.a < d.p then begin
    let e = { a = times n d.p + d.a; p = 10 * d.p; v = d.v; s = d.s } in ghost_ (ahead (Bigint.of_int n) (Bigint.of_int d.a) (Bigint.of_int d.p) d.v d.s; is_small_def e; sum_of_def e; scale_of_def e); e end
  else begin
    let e = { a = n; p = 10; v = sum_of d; s = scale_of d } in ghost_ (is_small_def e; sum_of_def e; scale_of_def e); e end

(* The front with one character more. *)
let (longer @ total) (f : front) (c : {c : int | not (blank c)}) (w : {w : text | is_front f w} @ ghost) : {g : front | is_front g (c :: w)} =
  ghost_ (is_front_def f w; is_digit_def c; is_digit_def 45; wrong_def (c :: w); number_is (c :: w); all_digits_def (c :: w); all_digits_def w; scale_def (c :: w); worth_def (c :: w);
    scale_def []; worth_def []; digit_def c; (if wrong w then longer_wrong c w else ()); is_front_def Wrong (c :: w));
  if 48 <= c && c <= 57 then
    (match f with
     | Nothing -> let d = { a = c - 48; p = 10; v = 0Z; s = 1Z } in let g = Digits d in ghost_ (is_small_def d; sum_of_def d; scale_of_def d; is_front_def g (c :: w)); g
     | Digits d -> let g = Digits (one_more (c - 48) d) in ghost_ (is_front_def g (c :: w)); g
     | Minus _ | Wrong -> Wrong)
  else if c = 45 then (match f with Digits d -> let g = Minus (Bigint.sub 0Z (sum_of d)) in ghost_ (is_front_def g (c :: w)); g | _ -> Wrong)
  else Wrong

let rec (scan @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e && e <= Iarray.length (View.contents s)} @ ghost)
    (here : {h : int | i <= h && h <= stop}) (f : front) (l : {l : word list | match cut (chars (View.contents s) here stop) with [] -> false | w :: more -> is_front f w && words_of more === l}) :
    {o : word list | o === words_of (cut (chars (View.contents s) i stop))} =
  let b = ghost_ (View.contents s) in
  let front = ghost_ (match cut (chars b here stop) with [] -> [] | w :: _ -> w) in
  let more = ghost_ (match cut (chars b here stop) with [] -> [] | _ :: more -> more) in
  if here = i then begin ghost_ (front_number f front more); put f l end
  else begin
    let p = here - 1 in
    let c = Maps_spec.code_of (View.get s p) in
    ghost_ (at_def b p; chars_def b p stop; cut_def (chars b p stop); blank_def c);
    if c = 32 || c = 9 || c = 13 then begin ghost_ (front_number f front more; is_front_def Nothing []); scan s i stop p Nothing (put f l) end
    else scan s i stop p (longer f c (ghost_ front)) l
  end
[@@decreases let i : int = i in let here : int = here in here - i]

(* The words of the characters from [i] up to [stop]. *)
let (line_words @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e && e <= Iarray.length (View.contents s)}) :
    {o : word list | o === words_of (cut (chars (View.contents s) i stop))} =
  ghost_ (chars_def (View.contents s) stop stop; cut_def []; is_front_def Nothing []; words_of_def []);
  scan s i (ghost_ stop) stop Nothing []
