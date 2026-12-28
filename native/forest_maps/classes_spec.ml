(* Program B, the classes of a given risk. Definition, section 7 of the rule.

   The file has four numbers of eight bytes: how many risks there are, how many uses, the number of classes and the top. Then come the risks
   and then the uses, with four bytes each. *)
open Bytes_spec

let[@def] number (b : bytes) (k : int) = large b (8 * k)
let[@def] risks (b : bytes) = number b 0
let[@def] uses (b : bytes) = number b 1
let[@def] classes (b : bytes) = number b 2
let[@def] top (b : bytes) = number b 3
let[@def] risk (b : bytes) (i : int) = small b (32 + 4 * i)
let[@def] use (b : bytes) (i : int) = small b (32 + 4 * risks b + 4 * i)

(* {1 The risks that count} *)

(* The risk of pixel [i] is known, and the pixel is used. *)
let[@def] counts (b : bytes) (i : int) = use b i = 1 && 0 <= risk b i
(* The largest one of the first [n] pixels, and -1 without one. *)
let[@def] rec largest (b : bytes) (n : int) : int =
  if 0 < n then (let before = largest b (n - 1) in if counts b (n - 1) && before < risk b (n - 1) then risk b (n - 1) else before) else -1
[@@decreases let n : int = n in if 0 < n then n else 0]
(* [V] of the rule. *)
let[@def] upper (b : bytes) = let m = largest b (risks b) in if m = -1 then 0 else if top b = 0 then m else top b

(* {1 The class} *)

let[@def] rec power (x : Bigint.t) (k : int) : Bigint.t = if 0 < k then Bigint.mul x (power x (k - 1)) else 1Z
[@@decreases let k : int = k in if 0 < k then k else 0]
(* The end of the scale and the number of classes. *)
type scale = { v : int; n : int }
(* 2^j V^n is at least (2 V - x)^n. *)
let[@def] reaches (s : scale) (x : int) (j : int) = Bigint.( <= ) (power (Bigint.of_int (2 * s.v - x)) s.n) (Bigint.mul (power 2Z j) (power (Bigint.of_int s.v) s.n))
(* The smallest number from [j] to n that does. n stands for itself. *)
let[@def] rec first_reached (s : scale) (x : int) (j : int) : int = if 0 < j && j < s.n && not (reaches s x j) then first_reached s x (j + 1) else j
[@@decreases let j : int = j in let n : int = s.n in if 0 < j && j < n then n - j else 0]
let[@def] class_of (s : scale) (x : int) = if x = s.v then s.n else s.n + 1 - first_reached s x 1
(* The result for pixel [i]. *)
let[@def] result (b : bytes) (i : int) = if use b i = 0 then 0 else if risk b i = -1 then -1 else class_of { v = upper b; n = classes b } (risk b i)

(* {1 What is refused, section 9} *)

let[@def] rec risks_right (b : bytes) (n : int) : bool = if 0 < n then -1 <= risk b (n - 1) && risk b (n - 1) <= 1_000_000_000 && risks_right b (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec uses_right (b : bytes) (n : int) : bool = if 0 < n then (use b (n - 1) = 0 || use b (n - 1) = 1) && uses_right b (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
type reason = Short | Pixels | Lengths | Classes | Top | Length | Risk | Use | Above | Zero
let[@def] refused (b : bytes) : reason option =
  if Iarray.length b < 32 then Some Short
  else if risks b < 1 || 1_000_000_000 < risks b then Some Pixels
  else if uses b <> risks b then Some Lengths
  else if classes b < 1 || 60 < classes b then Some Classes
  else if top b < 0 || 1_000_000_000 < top b then Some Top
  else if Iarray.length b <> 32 + 8 * risks b then Some Length
  else if not (risks_right b (risks b)) then Some Risk
  else if not (uses_right b (risks b)) then Some Use
  else if top b <> 0 && top b < largest b (risks b) then Some Above
  else if top b = 0 && largest b (risks b) = 0 then Some Zero
  else None

(* {1 The answer} *)

(* [limits] has, at place c, the smallest risk of class c or a higher one. It is a help to the program, and Classes_laws does not speak of it. *)
type made = { pixels : int; upper_ : int; limits : int iarray }
type answer = Refused of reason | Made of made

(* {1 What is written} *)

(* The page, as the codes of its characters. *)
let[@def] name (why : reason) : int list =
  match why with
  | Short -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Pixels -> [112; 105; 120; 101; 108; 115]  (* pixels *)
  | Lengths -> [108; 101; 110; 103; 116; 104; 115]  (* lengths *)
  | Classes -> [99; 108; 97; 115; 115; 101; 115]  (* classes *)
  | Top -> [116; 111; 112]  (* top *)
  | Length -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Risk -> [114; 105; 115; 107]  (* risk *)
  | Use -> [117; 115; 101]  (* use *)
  | Above -> [97; 98; 111; 118; 101]  (* above *)
  | Zero -> [122; 101; 114; 111]  (* zero *)
let[@def] page (a : answer) : int list =
  match a with
  | Refused why -> Words.append [114; 101; 102; 117; 115; 101; 100; 32] (Words.append (name why) [10])
  | Made m -> Words.append [109; 97; 100; 101; 32] (Digits.written (Bigint.of_int m.pixels) (32 :: Digits.written (Bigint.of_int m.upper_) [10]))  (* made PIXELS TOP *)
(* OUT has one byte for each pixel. This is that of pixel [i]. *)
let[@def] part (b : bytes) (i : int) : int list = one (result b i) []

let[@def] made_right (b : bytes) (m : made) = m.pixels = risks b && m.upper_ = upper b
let[@def] right (b : bytes) (a : answer) : bool @ ghost = ghost_ (
  match refused b, a with
  | Some why, Refused said -> why === said
  | None, Made m -> made_right b m
  | _ -> false)
