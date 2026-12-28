(* The numbers of a line, read from its end to its beginning without a list of its characters. *)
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
      | c :: later -> number w === (if c = 45 then (if all_digits later && (match later with [] -> false | _ -> true) then Some (Bigint.sub 0Z (worth later)) else None) else if all_digits w then Some (worth w) else None)} =
  number_def w; match w with [] -> () | _ :: later -> by_places 0Z later; by_places 0Z w

(* {1 The scan} *)

(* A word that is no number, and it is none with another character in front of it. *)
let[@def] wrong (w : text) = match w with [] -> false | _ -> (match number w with None -> true | Some _ -> false)
let (longer_wrong @ total) (c : int) (w : {w : text | wrong w}) : {u : unit | wrong (c :: w)} =
  wrong_def w; wrong_def (c :: w); number_is w; number_is (c :: w); all_digits_def (c :: w); all_digits_def w; is_digit_def 45

(* The piece at the front so far: nothing; digits with what they are worth and their scale, up to 18 of them in numbers of the machine; a minus and
   digits; or a word that is no number. *)
type front = Nothing | Few of int * int | Digits of Bigint.t * Bigint.t | Minus of Bigint.t | Wrong
let[@def] is_front (f : front) (w : text) =
  match f, w with
  | Nothing, [] -> true
  | Few (v, s), _ :: _ -> all_digits w && Bigint.equal (Bigint.of_int v) (worth w) && Bigint.equal (Bigint.of_int s) (scale w) && 0 <= v && v < s && s <= 1_000_000_000_000_000_000
  | Digits (v, s), _ :: _ -> all_digits w && Bigint.equal v (worth w) && Bigint.equal s (scale w)
  | Minus v, c :: later -> c = 45 && all_digits later && (match later with [] -> false | _ -> true) && Bigint.equal v (Bigint.sub 0Z (worth later))
  | Wrong, _ -> wrong w
  | _ -> false
let[@def] put (f : front) (l : Bigint.t list) = match f with Nothing -> l | Few (v, _) -> Bigint.of_int v :: l | Digits (v, _) -> v :: l | Minus v -> v :: l | Wrong -> not_whole () :: l

(* A digit times [s]. *)
let[@inline] (times @ total) (d : {d : int | 0 <= d && d <= 9}) (s : {s : int | 0 <= s && s <= 100_000_000_000_000_000}) : {r : int | 0 <= r && r <= 9 * s && Bigint.of_int r = Bigint.mul (Bigint.of_int d) (Bigint.of_int s)} =
  if d < 5 then (if d < 2 then (if d = 0 then 0 else s) else if d = 2 then 2 * s else if d = 3 then 3 * s else 4 * s)
  else if d < 7 then (if d = 5 then 5 * s else 6 * s) else if d = 7 then 7 * s else if d = 8 then 8 * s else 9 * s

let (front_number @ total) (f : front) (w : {w : text | is_front f w}) (more : text list) (l : {l : Bigint.t list | numbers_of more === l}) :
    {u : unit | numbers_of (w :: more) === put f l} =
  is_front_def f w; put_def f l; numbers_of_def (w :: more); number_is w; is_digit_def 45; all_digits_def w; wrong_def w

let rec (scan @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e && e <= Iarray.length (View.contents s)} @ ghost)
    (here : {h : int | i <= h && h <= stop}) (f : front) (l : {l : Bigint.t list | match cut (chars (View.contents s) here stop) with [] -> false | w :: more -> is_front f w && numbers_of more === l}) :
    {o : Bigint.t list | o === numbers_of (cut (chars (View.contents s) i stop))} =
  let b = ghost_ (View.contents s) in
  let front = ghost_ (match cut (chars b here stop) with [] -> [] | w :: _ -> w) in
  let more = ghost_ (match cut (chars b here stop) with [] -> [] | _ :: more -> more) in
  if here = i then begin ghost_ (front_number f front more l); put f l end
  else begin
    let p = here - 1 in
    let c = Maps_spec.code_of (View.get s p) in
    ghost_ (at_def b p; chars_def b p stop; cut_def (chars b p stop); blank_def c; is_digit_def c; is_digit_def 45; is_front_def f front);
    if c = 32 || c = 9 || c = 13 then begin
      ghost_ (front_number f front more l; is_front_def Nothing []);
      scan s i stop p Nothing (put f l)
    end
    else begin
      ghost_ (wrong_def (c :: front); number_is (c :: front); all_digits_def (c :: front); all_digits_def front; scale_def (c :: front); worth_def (c :: front); scale_def []; worth_def []; digit_def c;
        is_front_def Wrong (c :: front));
      if 48 <= c && c <= 57 then
        (match f with
         | Nothing -> let g = Few (c - 48, 10) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Few (v, n) when n <= 100_000_000_000_000_000 -> let g = Few (times (c - 48) n + v, 10 * n) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Few (v, n) -> let g = Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) (Bigint.of_int n)) (Bigint.of_int v), Bigint.mul 10Z (Bigint.of_int n)) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Digits (v, n) -> let g = Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Minus _ -> scan s i stop p Wrong l
         | Wrong -> ghost_ (longer_wrong c front); scan s i stop p Wrong l)
      else if c = 45 then
        (match f with
         | Few (v, _) -> let g = Minus (Bigint.of_int (- v)) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Digits (v, _) -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Wrong -> ghost_ (longer_wrong c front); scan s i stop p Wrong l
         | _ -> scan s i stop p Wrong l)
      else begin ghost_ (match f with Wrong -> longer_wrong c front | _ -> ()); scan s i stop p Wrong l end
    end
  end
[@@decreases let i : int = i in let here : int = here in here - i]

(* The numbers of the characters from [i] up to [stop]. *)
let (line_numbers @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e && e <= Iarray.length (View.contents s)}) :
    {o : Bigint.t list | o === numbers_of (cut (chars (View.contents s) i stop))} =
  ghost_ (chars_def (View.contents s) stop stop; cut_def []; is_front_def Nothing []; numbers_of_def []);
  scan s i (ghost_ stop) stop Nothing []
