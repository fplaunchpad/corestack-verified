(* The numbers of a text a second time: the text is cut at its blanks, and each piece is judged alone. *)
open Digits

(* {1 The words}  A tab, a line feed, a return and a blank cut a text, and nothing else does. *)

let[@def] cuts_words (c : int) = c = 9 || c = 10 || c = 13 || c = 32

(* The pieces between the cuts, empty ones too: one more than there are cuts. *)
let[@def] rec cut (t : text) : text list =
  match t with
  | [] -> [[]]
  | c :: later -> (match cut later with [] -> [] | w :: more -> if cuts_words c then [] :: w :: more else (c :: w) :: more)

(* {1 One word}  A minus (45) or nothing, and then one digit (48 to 57) or more. *)

let[@def] rec all_digits (w : text) = match w with [] -> true | c :: later -> not (c < 48 || 57 < c) && all_digits later

let[@def] some_digits (w : text) = all_digits w && (match w with [] -> false | _ -> true)

(* The last digit counts once, and each one before it ten times as much as the next. *)
let[@def] rec scale (w : text) : Bigint.t = match w with [] -> 1Z | _ :: later -> Bigint.mul 10Z (scale later)
let[@def] rec worth (w : text) : Bigint.t = match w with [] -> 0Z | c :: later -> Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) (scale later)) (worth later)

(* The number of the machine for digits that are worth [size], with a minus or not. From 2^62 on it is 2^62 - 1, from -2^62 down it is -2^62,
   and between these it is the number itself. *)
let[@def] machine (minus : bool) (size : Bigint.t) : int =
  let exact = if minus then Bigint.sub 0Z size else size in
  if Bigint.( >= ) exact 4_611_686_018_427_387_904Z then 4_611_686_018_427_387_903 else if Bigint.( <= ) exact (-4_611_686_018_427_387_904Z) then -4_611_686_018_427_387_904
  else match Bigint.to_int_opt exact with Some v -> v | None -> 0

(* The same as a relation: [v] is what the digits [w] stand for, with a minus or not. *)
let[@def] stands_for (minus : bool) (w : text) (v : int) =
  let size = worth w in
  if minus then (if Bigint.( < ) size 4_611_686_018_427_387_904Z then Bigint.add (Bigint.of_int v) size = 0Z else v = -4_611_686_018_427_387_904)
  else if Bigint.( < ) size 4_611_686_018_427_387_904Z then Bigint.of_int v = size else v = 4_611_686_018_427_387_903

let (machine_is @ total) (minus : bool) (size : Bigint.t) : {u : unit | machine minus size = Size.nearest minus size} = machine_def minus size; Size.nearest_def minus size

(* The number that a word stands for. *)
let[@def] number (w : text) : int option =
  match w with
  | [] -> None
  | c :: later -> if c = 45 then (if some_digits later then Some (machine true (worth later)) else None) else if all_digits w then Some (machine false (worth w)) else None

(* {1 A whole text} *)

let[@def] rec some_bad (l : text list) = match l with [] -> false | w :: later -> (match w with [] -> false | _ -> (match number w with None -> true | Some _ -> false)) || some_bad later

let[@def] rec values (l : text list) : int list = match l with [] -> [] | w :: later -> (match number w with Some v -> v :: values later | None -> values later)

(* What [numbers] gives for the words. *)
let[@def] rec said (l : text list) : numbers =
  match l with
  | [] -> End
  | w :: later -> (match w with [] -> said later | _ -> (match number w with Some v -> Number (v, said later) | None -> Wrong))

(* {1 Both are the same} *)

let rec (scale_up @ total) (w : text) : {u : unit | Bigint.( <= ) 1Z (scale w)} = scale_def w; match w with [] -> () | _ :: later -> scale_up later

let rec (worth_up @ total) (w : text) : {u : unit | Bigint.( <= ) 1Z (scale w) && (not (all_digits w) || Bigint.( <= ) 0Z (worth w))} =
  scale_def w; worth_def w; all_digits_def w;
  match w with
  | [] -> ()
  | c :: later ->
    worth_up later;
    if 48 <= c then begin let d = Bigint.of_int (c - 48) in let _ : {u : unit | Bigint.( <= ) 0Z d} = () in Zscore.larger d 0Z (scale later) end else ()

let (number_told @ total) (w : text) : {u : unit | match number w, w with
    | Some v, c :: later -> if c = 45 then some_digits later && stands_for true later v else all_digits w && stands_for false w v
    | None, c :: later -> if c = 45 then not (some_digits later) else not (all_digits w)
    | Some _, [] -> false | None, [] -> true} =
  number_def w; worth_up w; machine_def false (worth w); stands_for_def false w (machine false (worth w));
  match w with [] -> () | _ :: later -> worth_up later; some_digits_def later; machine_def true (worth later); stands_for_def true later (machine true (worth later))

let rec (said_is @ total) (at : at) (t : text) :
    {u : unit | match cut t with
      | [] -> false
      | w :: more -> (match at with
        | Between -> numbers at t === said (w :: more)
        | Minus -> numbers at t === (if some_digits w then Number (Size.nearest true (worth w), said more) else Wrong)
        | Digits (negative, size) -> numbers at t === (if all_digits w then Number (Size.nearest negative (Bigint.add (Bigint.mul size (scale w)) (worth w)), said more) else Wrong))} =
  numbers_def at t; cut_def t;
  match t with
  | [] -> said_def [[]]; said_def []; some_digits_def []; all_digits_def []; scale_def []; worth_def []
  | c :: later ->
    cuts_words_def c; blank_def c; is_digit_def c; is_minus_def c;
    said_is Between later;
    (match cut later with
     | [] -> ()
     | w :: more ->
       let whole = c :: w in
       said_def ([] :: w :: more); said_def (whole :: more); some_digits_def []; all_digits_def []; scale_def []; worth_def [];
       number_def whole; machine_is false (worth whole); machine_is true (worth w); some_digits_def whole; some_digits_def w; all_digits_def whole; scale_def whole; worth_def whole;
       said_is Minus later;
       match at with
       | Between -> Size.longer_def 0Z c; said_is (Digits (false, Size.longer 0Z c)) later
       | Minus -> Size.longer_def 0Z c; said_is (Digits (true, Size.longer 0Z c)) later
       | Digits (negative, size) -> Size.longer_def size c; said_is (Digits (negative, Size.longer size c)) later)
