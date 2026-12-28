(* The numbers of a line, read from its end to its beginning without a list of its characters. *)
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
      | c :: later -> number w === (if c = 45 then (if all_digits later && (match later with [] -> false | _ -> true) then Some (Bigint.sub 0Z (worth later)) else None) else if all_digits w then Some (worth w) else None)} =
  number_def w; match w with [] -> () | _ :: later -> by_places 0Z later; by_places 0Z w

(* {1 What is wrong stays wrong} *)

let[@def] wrong (w : text) = match w with [] -> false | _ -> (match number w with None -> true | Some _ -> false)
let (longer_wrong @ total) (c : int) (w : {w : text | wrong w}) : {u : unit | wrong (c :: w)} =
  wrong_def w; wrong_def (c :: w); number_is w; number_is (c :: w); all_digits_def (c :: w); all_digits_def w; is_digit_def 45

let[@def] first_wrong (l : text list) = match l with [] -> false | w :: _ -> wrong w
let[@def] hopeless (l : text list) = match numbers_of l with None -> true | Some _ -> false
let rec (stays @ total) (b : characters) (i : {i : int | 0 <= i}) (here : {h : int | i <= h}) (stop : {e : int | here <= e}) (t : {u : unit | first_wrong (cut (chars b here stop)) || (hopeless (cut (chars b here stop)))}) :
    {u : unit | hopeless (cut (chars b i stop))} =
  let l = cut (chars b here stop) in
  first_wrong_def l; hopeless_def l; numbers_of_def l; (match l with [] -> () | w :: _ -> wrong_def w);
  if i < here then begin
    let p = here - 1 in let c = at b p in
    let l' = cut (chars b p stop) in
    chars_def b p stop; cut_def (chars b p stop); first_wrong_def l'; hopeless_def l'; numbers_of_def l';
    (match l with
     | [] -> ()
     | w :: more -> numbers_of_def ([] :: w :: more); numbers_of_def ((c :: w) :: more); hopeless_def ([] :: w :: more); hopeless_def ((c :: w) :: more);
       if blank c then () else if wrong w then longer_wrong c w else wrong_def (c :: w));
    stays b i p stop ()
  end else ()
[@@decreases let i : int = i in let here : int = here in here - i]

(* {1 The scan} *)

(* The piece at the front so far: nothing; digits with what they are worth and their scale, up to 18 of them in numbers of the machine; or a
   minus and digits. *)
type front = Nothing | Few of int * int | Digits of Bigint.t * Bigint.t | Minus of Bigint.t
let[@def] is_front (f : front) (w : text) =
  match f, w with
  | Nothing, [] -> true
  | Few (v, s), _ :: _ -> all_digits w && Bigint.equal (Bigint.of_int v) (worth w) && Bigint.equal (Bigint.of_int s) (scale w) && 0 <= v && v < s && s <= 1_000_000_000_000_000_000
  | Digits (v, s), _ :: _ -> all_digits w && Bigint.equal v (worth w) && Bigint.equal s (scale w)
  | Minus v, c :: later -> c = 45 && all_digits later && (match later with [] -> false | _ -> true) && Bigint.equal v (Bigint.sub 0Z (worth later))
  | _ -> false
let[@def] put (f : front) (l : Bigint.t list) = match f with Nothing -> l | Few (v, _) -> Bigint.of_int v :: l | Digits (v, _) -> v :: l | Minus v -> v :: l

(* A digit times [s]. *)
let[@inline] (times @ total) (d : {d : int | 0 <= d && d <= 9}) (s : {s : int | 0 <= s && s <= 100_000_000_000_000_000}) : {r : int | 0 <= r && r <= 9 * s && Bigint.of_int r = Bigint.mul (Bigint.of_int d) (Bigint.of_int s)} =
  if d < 5 then (if d < 2 then (if d = 0 then 0 else s) else if d = 2 then 2 * s else if d = 3 then 3 * s else 4 * s)
  else if d < 7 then (if d = 5 then 5 * s else 6 * s) else if d = 7 then 7 * s else if d = 8 then 8 * s else 9 * s

let (front_number @ total) (f : front) (w : {w : text | is_front f w}) (more : text list) (l : {l : Bigint.t list | numbers_of more === Some l}) :
    {u : unit | numbers_of (w :: more) === Some (put f l)} =
  is_front_def f w; put_def f l; numbers_of_def (w :: more); number_is w; is_digit_def 45; all_digits_def w

let rec (scan @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e && e <= Iarray.length (View.contents s)} @ ghost)
    (here : {h : int | i <= h && h <= stop}) (f : front) (l : {l : Bigint.t list | match cut (chars (View.contents s) here stop) with [] -> false | w :: more -> is_front f w && numbers_of more === Some l}) :
    {o : Bigint.t list option | o === numbers_of (cut (chars (View.contents s) i stop))} =
  let b = ghost_ (View.contents s) in
  let front = ghost_ (match cut (chars b here stop) with [] -> [] | w :: _ -> w) in
  let more = ghost_ (match cut (chars b here stop) with [] -> [] | _ :: more -> more) in
  if here = i then begin ghost_ (front_number f front more l); Some (put f l) end
  else begin
    let p = here - 1 in
    let c = Maps_spec.code_of (View.get s p) in
    ghost_ (at_def b p; chars_def b p stop; cut_def (chars b p stop); blank_def c; is_digit_def c; is_digit_def 45; is_front_def f front);
    if c = 32 || c = 9 || c = 13 then begin
      ghost_ (front_number f front more l; is_front_def Nothing []);
      scan s i stop p Nothing (put f l)
    end
    else begin
      let bad (u : {u : unit | wrong (c :: front)} @ ghost) : {o : Bigint.t list option | o === numbers_of (cut (chars b i stop))} =
        ghost_ (first_wrong_def (cut (chars b p stop)); stays b i p stop (); hopeless_def (cut (chars b i stop))); None in
      ghost_ (wrong_def (c :: front); number_is (c :: front); all_digits_def (c :: front); all_digits_def front; scale_def (c :: front); worth_def (c :: front); scale_def []; worth_def []; digit_def c);
      if 48 <= c && c <= 57 then
        (match f with
         | Nothing -> let g = Few (c - 48, 10) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Few (v, n) when n <= 100_000_000_000_000_000 -> let g = Few (times (c - 48) n + v, 10 * n) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Few (v, n) -> let g = Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) (Bigint.of_int n)) (Bigint.of_int v), Bigint.mul 10Z (Bigint.of_int n)) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Digits (v, n) -> let g = Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Minus _ -> bad (ghost_ ()))
      else if c = 45 then
        (match f with
         | Few (v, _) -> let g = Minus (Bigint.of_int (- v)) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | Digits (v, _) -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l
         | _ -> bad (ghost_ ()))
      else bad (ghost_ ())
    end
  end
[@@decreases let i : int = i in let here : int = here in here - i]

(* The numbers of the characters from [i] up to [stop]. *)
let (line_numbers @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e && e <= Iarray.length (View.contents s)}) :
    {o : Bigint.t list option | o === numbers_of (cut (chars (View.contents s) i stop))} =
  ghost_ (chars_def (View.contents s) stop stop; cut_def []; is_front_def Nothing []; numbers_of_def []);
  scan s i (ghost_ stop) stop Nothing []
