(* Lists of bytes: how long they are, what is left after some of them, and the numbers that are read from them. *)
open Bytes_spec
open Bytes_laws

let[@def] rec size (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (size later)
(* What is left after the first [n]. *)
let[@def] rec drop (l : int list) (n : Bigint.t) : int list = if Bigint.( <= ) n 0Z then l else match l with [] -> [] | _ :: later -> drop later (Bigint.sub n 1Z)

let rec (size_above @ total) (l : int list) : {u : unit | Bigint.( <= ) 0Z (size l)} = size_def l; match l with [] -> () | _ :: later -> size_above later
let rec (sizes @ total) (a : int list) (b : int list) : {u : unit | size (Words.append a b) = Bigint.add (size a) (size b)} =
  size_def a; Words.append_def a b; match a with [] -> () | v :: later -> size_def (v :: Words.append later b); sizes later b
(* What is left of two lists after the first one and [n] more. *)
let rec (past @ total) (a : int list) (b : int list) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {u : unit | drop (Words.append a b) (Bigint.add (size a) n) === drop b n} =
  size_def a; Words.append_def a b; match a with [] -> () | v :: later -> size_above later; drop_def (v :: Words.append later b) (Bigint.add (size a) n); past later b n

(* {1 Reading} *)

(* The numbers of a list, when each has 1 or 4 bytes as [widths] says, the lowest byte first and the sign in the last. [None]: it is too short,
   or something in it is no byte. *)
let[@def] rec read (widths : int list) (l : int list) : int list option =
  match widths with
  | [] -> Some []
  | w :: more ->
    if w = 1 then (match l with
      | a :: later -> if is_byte a then (match read more later with Some r -> Some (Says.top a :: r) | None -> None) else None
      | _ -> None)
    else (match l with
      | a :: b :: c :: d :: later ->
        if is_byte a && is_byte b && is_byte c && is_byte d then (match read more later with Some r -> Some (((Says.top d * 256 + c) * 256 + b) * 256 + a :: r) | None -> None) else None
      | _ -> None)
(* How many bytes that are. *)
let[@def] rec width (widths : int list) : Bigint.t = match widths with [] -> 0Z | w :: more -> Bigint.add (if w = 1 then 1Z else 4Z) (width more)

let (read_one @ total) (v : {v : int | -128 <= v && v <= 127}) (after : int list) (more : int list) :
    {u : unit | read (1 :: more) (one v after) === (match read more after with Some r -> Some (v :: r) | None -> None)} =
  read_def (1 :: more) (one v after); one_told v after
let (read_four @ total) (v : {v : int | -2_147_483_648 <= v && v <= 2_147_483_647}) (after : int list) (more : int list) :
    {u : unit | read (4 :: more) (four v after) === (match read more after with Some r -> Some (v :: r) | None -> None)} =
  read_def (4 :: more) (four v after); four_told v after
(* What comes after the numbers does not matter. *)
let rec (read_first @ total) (widths : int list) (l : {l : int list | match read widths l with Some _ -> true | None -> false}) (rest : int list) : {u : unit | read widths (Words.append l rest) === read widths l} =
  read_def widths l; read_def widths (Words.append l rest);
  match widths with
  | [] -> ()
  | w :: more ->
    Words.append_def l rest;
    if w = 1 then (match l with _ :: later -> read_first more later rest | _ -> ())
    else (match l with
      | a :: b :: c :: d :: later ->
        Words.append_def (b :: c :: d :: later) rest; Words.append_def (c :: d :: later) rest; Words.append_def (d :: later) rest; read_first more later rest
      | _ -> ())

(* {1 Numbers as characters}  48 to 57 are the digits. *)

let[@def] rec figures (l : int list) = match l with [] -> true | c :: later -> 48 <= c && c <= 57 && figures later
(* The number that is written, from its first digit on, when [v] stands before. *)
let[@def] rec amount (v : Bigint.t) (l : int list) : Bigint.t = match l with [] -> v | c :: later -> amount (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (c - 48))) later
(* [l] is how [v] is written: digits, no 0 before others. *)
let[@def] writes (v : Bigint.t) (l : int list) = figures l && Bigint.equal (amount 0Z l) v && (match l with [] -> false | c :: later -> c <> 48 || (match later with [] -> true | _ -> false))

let[@def] rec end_with (l : int list) (c : int) : int list = match l with [] -> [c] | v :: later -> v :: end_with later c
let rec (at_the_end @ total) (v : Bigint.t) (l : int list) (c : {c : int | 48 <= c && c <= 57}) (rest : int list) :
    {u : unit | let w = end_with l c in Words.append w rest === Words.append l (c :: rest) && figures w = figures l && amount v w = Bigint.add (Bigint.mul 10Z (amount v l)) (Bigint.of_int (c - 48))} =
  end_with_def l c; Words.append_def l (c :: rest); Words.append_def (end_with l c) rest; Words.append_def [] rest; figures_def l; figures_def (end_with l c); figures_def []; amount_def v l; amount_def v (end_with l c);
  match l with [] -> amount_def (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (c - 48))) [] | x :: later -> at_the_end (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (x - 48))) later c rest
let rec (digits_are @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : int list) : {l : int list | Digits.digits v rest === Words.append l rest && writes v l && (match l with [] -> false | c :: _ -> c <> 48 || Bigint.equal v 0Z)} =
  Digits.digits_def v rest;
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then begin
    let l = [c] in Words.append_def l rest; Words.append_def [] rest; figures_def l; figures_def []; amount_def 0Z l; amount_def (Bigint.of_int (c - 48)) []; writes_def v l; l end
  else begin
    let u = Bigint.div v 10Z in let l = digits_are u (c :: rest) in writes_def u l; at_the_end 0Z l c rest; end_with_def l c; let w = end_with l c in writes_def v w; w end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (written_are @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : int list) : {l : int list | Digits.written v rest === Words.append l rest && writes v l} = Digits.written_def v rest; digits_are v rest
