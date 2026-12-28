(* The characters of a line a second time: the numbers are read back from them, and every other word is spelt out. The reader is that of
   [Digits] for numbers of the machine, and the one below for numbers of any length. *)
open Common_spec
open Text_spec

(* {1 A reader}  It goes over the characters once. [Number (v, l)]: the number v stands in front of the numbers l. A number has no zero in front, and 0 has no minus. *)

type words = Stop | Bad | Number of Bigint.t * words
[@@inductive]
(* What stands before the next character: nothing of a word, a minus alone, or digits with their value. *)
type at = Fresh | Dash | Value of bool * Bigint.t

let[@def] signed (minus : bool) (v : Bigint.t) = if minus then Bigint.sub 0Z v else v
let[@def] rec read (at : at) (t : Digits.text) : words =
  match t with
  | [] -> Bad   (* a line ends with a line feed *)
  | [10] -> (match at with Value (minus, v) -> if minus && v = 0Z then Bad else Number (signed minus v, Stop) | _ -> Bad)
  | 32 :: rest -> (match at with Value (minus, v) -> if minus && v = 0Z then Bad else Number (signed minus v, read Fresh rest) | _ -> Bad)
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
     | [] -> number_told v [10]; read_def (Value (minus, size)) [10]
     | _ -> joined_told later; number_told v (32 :: joined later); read_def (Value (minus, size)) (32 :: joined later))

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

(* {1 Only these characters}  Any characters that are read back as the numbers of a line are the ones that are written. *)

let[@def] rec sound (w : words) = match w with Stop -> true | Bad -> false | Number (_, later) -> sound later
let rec (listed_sound @ total) (l : Bigint.t list) : {u : unit | sound (listed l)} = listed_def l; sound_def (listed l); match l with [] -> () | _ :: later -> listed_sound later

(* What stands in front of [t] when the reader is at [at], and [t] itself. *)
let[@def] whole (at : at) (t : Digits.text) : Digits.text = match at with Fresh -> t | Dash -> 45 :: t | Value (minus, v) -> if minus then 45 :: Digits.digits v t else Digits.digits v t
let[@def] fine (at : at) = match at with Fresh -> true | Dash -> true | Value (_, v) -> Bigint.( <= ) 0Z v
let (one_digit @ total) (d : {d : int | 0 <= d && d <= 9}) (t : Digits.text) : {u : unit | Digits.digits (Bigint.of_int d) t === (48 + d) :: t} = Digits.digits_def (Bigint.of_int d) t
let (one_more @ total) (v : {v : Bigint.t | Bigint.( < ) 0Z v}) (d : {d : int | 0 <= d && d <= 9}) (t : Digits.text) :
    {u : unit | Digits.digits (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int d)) t === Digits.digits v ((48 + d) :: t)} =
  let n = Bigint.add (Bigint.mul 10Z v) (Bigint.of_int d) in Digits.digits_def n t
(* A text always ends in a line feed, so there is never nothing left to read. *)
let rec (not_over @ total) (at : at) (t : Digits.text) : {u : unit | match read at t with Stop -> false | _ -> true} =
  read_def at t;
  match t with
  | [] -> ()
  | c :: rest ->
    let d = Bigint.of_int (c - 48) in not_over Fresh rest; not_over Dash rest; not_over (Value (false, d)) rest; not_over (Value (true, d)) rest;
    match at with Value (minus, v) -> not_over (Value (minus, Bigint.add (Bigint.mul 10Z v) d)) rest | _ -> ()
let rec (only_told @ total) (at : {a : at | fine a}) (t : Digits.text) (v : Bigint.t) (later : {l : Bigint.t list | read at t === listed (v :: l)}) : {u : unit | whole at t === joined (v :: later)} =
  read_def at t; whole_def at t; fine_def at; listed_def (v :: later); listed_def later; joined_def (v :: later); listed_sound (v :: later); sound_def Bad; Digits.written_def v [10];
  match t with
  | [] -> ()
  | [10] -> (match at with Value (minus, x) -> signed_def minus x; (match later with [] -> () | y :: more -> listed_def later) | _ -> ())
  | 32 :: rest ->
    (match at with
     | Value (minus, x) -> signed_def minus x; read_def Fresh rest;
       (match later with [] -> not_over Fresh rest | y :: more -> fine_def Fresh; only_told Fresh rest y more; whole_def Fresh rest; Digits.written_def v (32 :: joined later))
     | _ -> ())
  | 45 :: rest -> (match at with Fresh -> fine_def Dash; only_told Dash rest v later; whole_def Dash rest | _ -> ())
  | c :: rest ->
    if 48 <= c && c <= 57 then begin
      let d = c - 48 in one_digit d rest;
      match at with
      | Fresh -> let a = Value (false, Bigint.of_int d) in fine_def a; whole_def a rest; only_told a rest v later
      | Dash -> let a = Value (true, Bigint.of_int d) in fine_def a; whole_def a rest; only_told a rest v later
      | Value (minus, x) -> if x = 0Z then () else begin one_more x d rest; let a = Value (minus, Bigint.add (Bigint.mul 10Z x) (Bigint.of_int d)) in fine_def a; whole_def a rest; only_told a rest v later end end
    else ()

let[@def] rec joined_to (w : Digits.text) (t : Digits.text) : Digits.text = match w with [] -> t | a :: w -> a :: joined_to w t
let rec (starts_back @ total) (w : Digits.text) (t : Digits.text) (rest : {r : Digits.text | match starts w t with Some s -> s === r | None -> false}) : {u : unit | t === joined_to w rest} =
  starts_def w t; joined_to_def w rest; match w, t with _ :: w, _ :: t -> starts_back w t rest | _ -> ()

(* The characters of a line are the only ones that [is_text] allows. *)
let (text_once @ total) (l : line) (t : {t : Digits.text | is_text l t}) : {u : unit | t === text l} = ghost_ (
  is_text_def l t; text_def l;
  match l with
  | Nothing -> ()
  | Numbers l -> (match l with [] -> joined_def l | v :: later -> fine_def Fresh; whole_def Fresh t; only_told Fresh t v later)
  | Refused why ->
    let word = [114; 101; 102; 117; 115; 101; 100; 32] in
    match starts word t with
    | None -> ()
    | Some rest ->
      let n = Bigint.of_int why in listed_def [n]; listed_def []; fine_def Fresh; whole_def Fresh rest; only_told Fresh rest n []; starts_back word t rest;
      joined_to_def word rest; joined_to_def [101; 102; 117; 115; 101; 100; 32] rest; joined_to_def [102; 117; 115; 101; 100; 32] rest; joined_to_def [117; 115; 101; 100; 32] rest;
      joined_to_def [115; 101; 100; 32] rest; joined_to_def [101; 100; 32] rest; joined_to_def [100; 32] rest; joined_to_def [32] rest; joined_to_def [] rest)
