(* The characters of a line a second time: the numbers are read back from them, and every other word is spelt out. The reader is that of
   [Digits] for numbers of the machine, and the one below for numbers of any length. *)
open Common_spec
open Text_spec

(* {1 A reader}  It goes over the characters once. [Number (v, l)]: the number v stands in front of the numbers l. *)

type words = Stop | Bad | Number of Bigint.t * words
[@@inductive]
(* What stands before the next character: nothing of a word, a minus alone, or digits with their value. *)
type at = Fresh | Dash | Value of bool * Bigint.t

let[@def] signed (minus : bool) (v : Bigint.t) = if minus then Bigint.sub 0Z v else v
let[@def] rec read (at : at) (t : Digits.text) : words =
  match t with
  | [] -> Bad   (* a line ends with a line feed *)
  | [10] -> (match at with Value (minus, v) -> Number (signed minus v, Stop) | _ -> Bad)
  | 32 :: rest -> (match at with Value (minus, v) -> Number (signed minus v, read Fresh rest) | _ -> Bad)
  | 45 :: rest -> (match at with Fresh -> read Dash rest | _ -> Bad)
  | c :: rest ->
    if 48 <= c && c <= 57 then
      (let d = Bigint.of_int (c - 48) in
       match at with
       | Fresh -> read (Value (false, d)) rest
       | Dash -> read (Value (true, d)) rest
       | Value (minus, v) -> if v = 0Z then Bad else read (Value (minus, Bigint.add (Bigint.mul 10Z v) d)) rest)
    else Bad

(* After the digits of [v] the reader has the value [v]. *)
let rec (digits_told @ total) (minus : bool) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : Digits.text) :
    {u : unit | read (if minus then Dash else Fresh) (Digits.digits v rest) === read (Value (minus, v)) rest} =
  Digits.digits_def v rest;
  let last = Bigint.modulo v 10Z in
  let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  let at = if minus then Dash else Fresh in
  if Bigint.( < ) v 10Z then read_def at (c :: rest)
  else begin let u = Bigint.div v 10Z in digits_told minus u (c :: rest); read_def (Value (minus, u)) (c :: rest) end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let (number_told @ total) (v : Bigint.t) (rest : Digits.text) : {u : unit | read Fresh (Digits.written v rest) === read (Value (Bigint.( < ) v 0Z, if Bigint.( < ) v 0Z then Bigint.neg v else v)) rest} =
  Digits.written_def v rest;
  if Bigint.( < ) v 0Z then begin read_def Fresh (45 :: Digits.digits (Bigint.neg v) rest); digits_told true (Bigint.neg v) rest end else digits_told false v rest

let rec (zero_told @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : Digits.text) : {u : unit | read (Value (false, 0Z)) (Digits.digits v rest) === read (Value (false, v)) rest} =
  Digits.digits_def v rest; let last = Bigint.modulo v 10Z in let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then read_def (Value (false, 0Z)) (c :: rest) else begin let u = Bigint.div v 10Z in zero_told u (c :: rest); read_def (Value (false, u)) (c :: rest) end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (front_told @ total) (v : Bigint.t) (rest : Digits.text) : {u : unit | read Fresh (front v (Digits.written v rest)) === read Fresh (Digits.written v rest)} =
  let t = Digits.written v rest in front_def v t; Digits.written_def v rest;
  if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then begin read_def Fresh (48 :: t); zero_told v rest; digits_told false v rest end else ()

let[@def] rec listed (l : Bigint.t list) : words = match l with [] -> Stop | v :: later -> Number (v, listed later)

(* The numbers of a line are read back from its characters, each one, in their order and no other. There is one blank between two of them, and a line feed only at the end. *)
let rec (joined_told @ total) (l : {l : Bigint.t list | match l with [] -> false | _ -> true}) : {u : unit | read Fresh (joined l) === listed l} =
  joined_def l; listed_def l; listed_def [];
  match l with
  | [] -> ()
  | v :: later ->
    let minus = Bigint.( < ) v 0Z in let size = if minus then Bigint.neg v else v in
    signed_def minus size;
    (match later with
     | [] -> front_told v [10]; number_told v [10]; read_def (Value (minus, size)) [10]
     | _ -> front_told v (32 :: joined later); joined_told later; number_told v (32 :: joined later); read_def (Value (minus, size)) (32 :: joined later))

let[@def] rec starts (w : Digits.text) (t : Digits.text) : Digits.text option =
  match w, t with [], _ -> Some t | a :: w, b :: t -> if a = b then starts w t else None | _ -> None

(* Which characters a line has, by its kind: r e f u s e d, a blank and the reason; a minus and a line feed; or the numbers. *)
let[@def] is_text (l : line) (t : Digits.text) : bool @ ghost = ghost_ (
  match l with
  | Refused why -> (match starts [114; 101; 102; 117; 115; 101; 100; 32] t with Some rest -> read Fresh rest === Number (Bigint.of_int why, Stop) | None -> false)
  | Nothing -> t === [45; 10]
  | Numbers l -> (match l with [] -> t === [10] | _ -> read Fresh t === listed l))
let (text_told @ total) (l : line) : {u : unit | is_text l (text l)} =
  text_def l; is_text_def l (text l);
  match l with
  | Nothing -> ()
  | Numbers l -> (match l with [] -> joined_def l | _ -> joined_told l)
  | Refused why ->
    let r = joined [Bigint.of_int why] in joined_told [Bigint.of_int why]; listed_def [Bigint.of_int why]; listed_def [];
    starts_def [114; 101; 102; 117; 115; 101; 100; 32] (text l); starts_def [101; 102; 117; 115; 101; 100; 32] (101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 32 :: r);
    starts_def [102; 117; 115; 101; 100; 32] (102 :: 117 :: 115 :: 101 :: 100 :: 32 :: r); starts_def [117; 115; 101; 100; 32] (117 :: 115 :: 101 :: 100 :: 32 :: r);
    starts_def [115; 101; 100; 32] (115 :: 101 :: 100 :: 32 :: r); starts_def [101; 100; 32] (101 :: 100 :: 32 :: r); starts_def [100; 32] (100 :: 32 :: r); starts_def [32] (32 :: r); starts_def [] r
