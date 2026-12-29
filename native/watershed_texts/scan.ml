(* The words of a line, read from its end to its beginning without a list of its characters. *)
open Word_spec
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
let[@def] no_number (w : text) = wrong w && (match w with [ 77 ] -> false | _ -> true)
let (longer_wrong @ total) (c : int) (w : {w : text | wrong w}) : {u : unit | wrong (c :: w)} =
  wrong_def w; wrong_def (c :: w); number_is w; number_is (c :: w); all_digits_def (c :: w); all_digits_def w; is_digit_def 45

(* The piece at the front so far: nothing, digits with what they are worth and their scale, a minus and digits, the letter M alone, or what is no word of these. *)
type front = Nothing | Digits of Bigint.t * Bigint.t | Minus of Bigint.t | Letter | Neither
let[@def] is_front (f : front) (w : text) =
  match f, w with
  | Nothing, [] -> true
  | Digits (v, s), _ :: _ -> all_digits w && Bigint.equal v (worth w) && Bigint.equal s (scale w)
  | Minus v, c :: later -> c = 45 && all_digits later && (match later with [] -> false | _ -> true) && Bigint.equal v (Bigint.sub 0Z (worth later))
  | Letter, [ 77 ] -> true
  | Neither, _ -> no_number w
  | _ -> false
let[@def] put (f : front) (l : word list) : word list = match f with Nothing -> l | Digits (v, _) -> Word (Some v) :: l | Minus v -> Word (Some v) :: l | Letter -> Word None :: l | Neither -> Odd :: l

let (front_number @ total) (f : front) (w : {w : text | is_front f w}) (more : text list) : {u : unit | words_of (w :: more) === put f (words_of more)} =
  is_front_def f w; put_def f (words_of more); words_of_def (w :: more); word_in_def w; number_is w; is_digit_def 45; is_digit_def 77; all_digits_def w; wrong_def w; no_number_def w

(* The front with one character more. *)
let (longer @ total) (f : front) (c : {c : int | not (blank c)}) (w : {w : text | is_front f w} @ ghost) : {g : front | is_front g (c :: w)} =
  ghost_ (is_front_def f w; no_number_def w; no_number_def (c :: w); is_digit_def 77; wrong_def w; number_is w; is_digit_def c; is_digit_def 45; wrong_def (c :: w); number_is (c :: w); all_digits_def (c :: w); all_digits_def w; scale_def (c :: w); worth_def (c :: w);
    scale_def []; worth_def []; digit_def c; (if wrong w then longer_wrong c w else ()); is_front_def Letter (c :: w); is_front_def Neither (c :: w));
  if 48 <= c && c <= 57 then
    (match f with
     | Nothing -> let g = Digits (Bigint.of_int (c - 48), 10Z) in ghost_ (is_front_def g (c :: w)); g
     | Digits (v, n) -> let g = Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n) in ghost_ (is_front_def g (c :: w)); g
     | Minus _ | Letter | Neither -> Neither)
  else if c = 45 then (match f with Digits (v, _) -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: w)); g | _ -> Neither)
  else if c = 77 then (match f with Nothing -> Letter | _ -> Neither)
  else Neither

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
