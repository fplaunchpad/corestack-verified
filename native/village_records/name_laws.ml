(* Two texts that are the same when cleaned are the same by plain.ml, which compares them sign by sign without a cleaned text. *)
open Bigint
open Cell_spec
open Column_spec
open Question_spec
open Plain
open Place_laws

(* {1 What cleaning leaves}  From a place of a text on, when [state] is what stood before, as in [reads]. *)

let[@def] rec left (state : t) (t : t list) : t list =
  match t with
  | [] -> []
  | c :: r -> if is_gap c then left (if state = 0Z then 0Z else 2Z) r else if state = 2Z then 32Z :: plain_sign c :: left 1Z r else plain_sign c :: left 1Z r
let (sign_is @ total) (c : t) (d : t) :
    {u : unit | is_gap c === (plain_sign c = 32Z) && (is_gap c || is_small c d === (plain_sign c = d)) && (is_gap c || is_gap d || is_sign c d === (plain_sign c = plain_sign d))} =
  is_gap_def c; is_gap_def d; is_small_def c d; is_sign_def c d; plain_sign_def c; plain_sign_def d
let (head_stays @ total) (c : t) (l : t list) : {u : unit | match one_space (c :: l) with [] -> false | d :: _ -> d = c} = one_space_def (c :: l)
let rec (left_is @ total) (t : t list) : {u : unit | let p = plain_signs t in end_off (one_space p) === left 1Z t && end_off (one_space (32Z :: p)) === left 2Z t && end_off (front_off (one_space p)) === left 0Z t} =
  let p = plain_signs t in
  plain_signs_def t; left_def 0Z t; left_def 1Z t; left_def 2Z t; one_space_def p; one_space_def (32Z :: p); end_off_def (one_space p); end_off_def (one_space (32Z :: p)); front_off_def (one_space p); end_off_def (front_off (one_space p)); end_off_def [];
  match t with
  | [] -> ()
  | c :: r ->
    left_is r; sign_is c 0Z; let q = plain_signs r in head_stays c q; head_stays 32Z q; one_space_def q; one_space_def (32Z :: q); plain_signs_def r; front_off_def (one_space q); end_off_def (one_space q); end_off_def (plain_sign c :: one_space q)
let (tidy_is @ total) (t : t list) : {u : unit | tidy t === left 0Z t} = tidy_def t; left_is t
let rec (same_is @ total) (a : t list) (b : t list) : {u : unit | same_text a b === (a === b)} = same_text_def a b; match a, b with _ :: a, _ :: b -> same_is a b | _ -> ()

let rec (reads_is @ total) (l : word list) (i : t) (t : {t : t list | nums l i t}) (name : t list) (state : {s : t | s = 0Z || s = 1Z || s = 2Z}) : {u : unit | reads l i (i + length t) name state === (left state t === name)} =
  nums_def l i t; length_def t; length_up t; reads_def l i (i + length t) name state; left_def state t;
  match t with
  | [] -> ()
  | c :: r ->
    length_up r; sign_is c 0Z;
    if is_gap c then reads_is l (i + 1Z) r name (if state = 0Z then 0Z else 2Z)
    else (match name with [] -> () | d :: rest -> sign_is c d; if state = 2Z then (match rest with [] -> () | e :: rest -> sign_is c e; reads_is l (i + 1Z) r rest 1Z) else reads_is l (i + 1Z) r rest 1Z)

(* {1 Two texts} *)

(* The text from its first sign on that is no gap. *)
let[@def] rec skip (t : t list) : t list = match t with [] -> [] | c :: r -> if is_gap c then skip r else t
let[@def] go_on (t : t list) : t list = match t with [] -> [] | c :: r -> plain_sign c :: left 1Z r
let rec (skip_is @ total) (l : word list) (i : t) (t : {t : t list | nums l i t}) :
    {u : unit | let s = skip t in let stop = i + length t in
      past_gaps l i stop = stop - length s && nums l (stop - length s) s && 0Z <= length s && length s <= length t && left 0Z t === go_on s && left 2Z t === (match s with [] -> [] | _ -> 32Z :: go_on s)
      && left 1Z t === (if length s < length t then left 2Z t else go_on s) && (match s with [] -> length s = 0Z | c :: r -> not (is_gap c) && 1Z <= length s && length s = 1Z + length r && nums l (stop - length r) r)} =
  let s = skip t in skip_def t; nums_def l i t; length_def t; length_up t; past_gaps_def l i (i + length t); left_def 0Z t; left_def 1Z t; left_def 2Z t; go_on_def s; length_def s; nums_def l (i + length t - length s) s;
  match t with [] -> () | c :: r -> length_up r; if is_gap c then begin skip_is l (i + 1Z) r end else ()
let rec (alike_is @ total) (l : word list) (i : t) (a : {a : t list | nums l i a}) (k : t) (b : {b : t list | nums l k b}) (inside : bool) :
    {u : unit | let state = if inside then 1Z else 0Z in alike l i (i + length a) k (k + length b) inside === (left state a === left state b)} =
  alike_def l i (i + length a) k (k + length b) inside; skip_is l i a; skip_is l k b; let s = skip a in let r = skip b in go_on_def s; go_on_def r; length_up a; length_up b;
  match s, r with
  | c :: s, d :: r ->
    nums_def l (i + length a - length (c :: s)) (c :: s); nums_def l (k + length b - length (d :: r)) (d :: r); sign_is c d; sign_is d c; length_up s; length_up r;
    let x = i + length a - length s in let y = k + length b - length r in alike_is l x s y r true
  | _ -> ()
[@@decreases length a]
