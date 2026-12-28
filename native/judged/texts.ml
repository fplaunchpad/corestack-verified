(* The characters of a line and what follows it. *)
open Output_spec

let rec (digits_after @ total) (v : Bigint.t) (t : int list) (after : int list) : {u : unit | Digits.digits v (Words.append t after) === Words.append (Digits.digits v t) after} =
  Digits.digits_def v (Words.append t after); Digits.digits_def v t;
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in Words.append_def (c :: t) after;
  if Bigint.( < ) v 10Z then () else digits_after (Bigint.div v 10Z) (c :: t) after
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (written_after @ total) (v : Bigint.t) (t : int list) (after : int list) : {u : unit | Digits.written v (Words.append t after) === Words.append (Digits.written v t) after} =
  Digits.written_def v (Words.append t after); Digits.written_def v t;
  if Bigint.( < ) v 0Z then begin digits_after (Bigint.neg v) t after; Words.append_def (45 :: Digits.digits (Bigint.neg v) t) after end else digits_after v t after
let rec (numbers_after @ total) (l : Bigint.t list) (after : int list) : {u : unit | numbers_text l after === Words.append (numbers_text l []) after} =
  numbers_text_def l after; numbers_text_def l []; Words.append_def [] after;
  match l with
  | [] -> Words.append_def [10] after
  | v :: later -> numbers_after later after; let t = numbers_text later [] in written_after v t after; Words.append_def (32 :: Digits.written v t) after

let rec (together @ total) (a : int list) (b : int list) (c : int list) : {u : unit | Words.append a (Words.append b c) === Words.append (Words.append a b) c} =
  Words.append_def a (Words.append b c); Words.append_def a b; Words.append_def (Words.append a b) c; match a with [] -> () | _ :: later -> together later b c
let (line_after @ total) (l : line) (after : int list) : {u : unit | line_text l after === Words.append (line_text l []) after} =
  line_text_def l after; line_text_def l []; numbers_after l.numbers after; together (name l.word) (numbers_text l.numbers []) after

(* A short list and what follows it, written out. *)
let (flat @ total) (a : int list) (b : int list) : {u : unit | Words.append a b === (match a with
      | [] -> b
      | [a1] -> a1 :: b
      | [a1; a2] -> a1 :: a2 :: b
      | [a1; a2; a3] -> a1 :: a2 :: a3 :: b
      | [a1; a2; a3; a4] -> a1 :: a2 :: a3 :: a4 :: b
      | [a1; a2; a3; a4; a5] -> a1 :: a2 :: a3 :: a4 :: a5 :: b
      | [a1; a2; a3; a4; a5; a6] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: b
      | [a1; a2; a3; a4; a5; a6; a7] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; a15] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: b
      | [a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; a15; a16] -> a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: b
      | _ -> Words.append a b)} =
  Words.append_def a b; match a with [] -> () | _ :: l1 ->
  Words.append_def l1 b; match l1 with [] -> () | _ :: l2 ->
  Words.append_def l2 b; match l2 with [] -> () | _ :: l3 ->
  Words.append_def l3 b; match l3 with [] -> () | _ :: l4 ->
  Words.append_def l4 b; match l4 with [] -> () | _ :: l5 ->
  Words.append_def l5 b; match l5 with [] -> () | _ :: l6 ->
  Words.append_def l6 b; match l6 with [] -> () | _ :: l7 ->
  Words.append_def l7 b; match l7 with [] -> () | _ :: l8 ->
  Words.append_def l8 b; match l8 with [] -> () | _ :: l9 ->
  Words.append_def l9 b; match l9 with [] -> () | _ :: l10 ->
  Words.append_def l10 b; match l10 with [] -> () | _ :: l11 ->
  Words.append_def l11 b; match l11 with [] -> () | _ :: l12 ->
  Words.append_def l12 b; match l12 with [] -> () | _ :: l13 ->
  Words.append_def l13 b; match l13 with [] -> () | _ :: l14 ->
  Words.append_def l14 b; match l14 with [] -> () | _ :: l15 ->
  Words.append_def l15 b; match l15 with [] -> () | _ :: l16 ->
  Words.append_def l16 b; ()
