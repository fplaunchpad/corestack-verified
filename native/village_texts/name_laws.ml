(* Two texts that are the same when cleaned are the same by plain_texts.ml, which reads them sign by sign without a cleaned text; and so for their order. *)
open Bigint
open Cell_spec
open Words_spec
open Question_spec
open Plain
open Plain_texts
open Place_laws
open Sort

(* {1 What cleaning leaves}  From a place of a text on, when [state] is what stood before, as in [reads]. *)

let[@def] rec left (state : t) (t : t list) : t list =
  match t with
  | [] -> []
  | c :: r -> if is_gap c then left (if state = 0Z then 0Z else 2Z) r else if state = 2Z then 32Z :: plain_sign c :: left 1Z r else plain_sign c :: left 1Z r
let (sign_is @ total) (c : t) : {u : unit | is_gap c === (plain_sign c = 32Z) && (is_gap c || small_of c = plain_sign c)} = is_gap_def c; small_of_def c; plain_sign_def c
let (head_stays @ total) (c : t) (l : t list) : {u : unit | match one_space (c :: l) with [] -> false | d :: _ -> d = c} = one_space_def (c :: l)
let rec (left_is @ total) (t : t list) : {u : unit | let p = plain_signs t in end_off (one_space p) === left 1Z t && end_off (one_space (32Z :: p)) === left 2Z t && end_off (front_off (one_space p)) === left 0Z t} =
  let p = plain_signs t in
  plain_signs_def t; left_def 0Z t; left_def 1Z t; left_def 2Z t; one_space_def p; one_space_def (32Z :: p); end_off_def (one_space p); end_off_def (one_space (32Z :: p)); front_off_def (one_space p); end_off_def (front_off (one_space p)); end_off_def [];
  match t with
  | [] -> ()
  | c :: r ->
    left_is r; sign_is c; let q = plain_signs r in head_stays c q; head_stays 32Z q; one_space_def q; one_space_def (32Z :: q); plain_signs_def r; front_off_def (one_space q); end_off_def (one_space q); end_off_def (plain_sign c :: one_space q)
let (tidy_is @ total) (t : t list) : {u : unit | tidy t === left 0Z t} = tidy_def t; left_is t
let rec (same_is @ total) (a : t list) (b : t list) : {u : unit | same_list a b === (a === b)} = same_list_def a b; match a, b with _ :: a, _ :: b -> same_is a b | _ -> ()

let rec (reads_is @ total) (l : word list) (i : t) (t : {t : t list | nums_at l i t}) (name : t list) (state : {s : t | s = 0Z || s = 1Z || s = 2Z}) : {u : unit | reads l i (i + length t) name state === (left state t === name)} =
  nums_at_def l i t; length_def t; length_up t; reads_def l i (i + length t) name state; left_def state t;
  match t with
  | [] -> ()
  | c :: r ->
    length_up r; sign_is c;
    if is_gap c then reads_is l (i + 1Z) r name (if state = 0Z then 0Z else 2Z)
    else (match name with [] -> () | _ :: rest -> if state = 2Z then (match rest with [] -> () | _ :: rest -> reads_is l (i + 1Z) r rest 1Z) else reads_is l (i + 1Z) r rest 1Z)

(* What a bag says. M says nothing. *)
let[@def] said_of (b : bag) : t list = match b with Blank -> [] | Full t -> tidy t
let (says_is @ total) (l : word list) (p : t) (b : {b : bag | bag_stands l p b}) (name : t list) : {u : unit | says l p name === (said_of b === name)} =
  bag_stands_def l p b; says_def l p name; said_of_def b; reads_def l (p + 1Z) (p + 1Z) name 0Z; match b with Blank -> () | Full t -> tidy_is t; reads_is l (p + 1Z) t name 0Z

(* {1 The order of two texts} *)

(* The text from its first sign on that is no gap. *)
let[@def] rec skip (t : t list) : t list = match t with [] -> [] | c :: r -> if is_gap c then skip r else t
let[@def] go_on (t : t list) : t list = match t with [] -> [] | c :: r -> plain_sign c :: left 1Z r
let rec (skip_is @ total) (l : word list) (i : t) (t : {t : t list | nums_at l i t}) :
    {u : unit | let s = skip t in let stop = i + length t in
      past_gaps l i stop = stop - length s && nums_at l (stop - length s) s && 0Z <= length s && length s <= length t && left 0Z t === go_on s && left 2Z t === (match s with [] -> [] | _ -> 32Z :: go_on s)
      && left 1Z t === (if length s < length t then left 2Z t else go_on s) && (match s with [] -> length s = 0Z | c :: r -> not (is_gap c) && 1Z <= length s && length s = 1Z + length r && nums_at l (stop - length r) r)} =
  let s = skip t in skip_def t; nums_at_def l i t; length_def t; length_up t; past_gaps_def l i (i + length t); left_def 0Z t; left_def 1Z t; left_def 2Z t; go_on_def s; length_def s; nums_at_def l (i + length t - length s) s;
  match t with [] -> () | c :: r -> length_up r; if is_gap c then skip_is l (i + 1Z) r else ()
let rec (compared_is @ total) (l : word list) (i : t) (a : {a : t list | nums_at l i a}) (k : t) (b : {b : t list | nums_at l k b}) (inside : bool) :
    {u : unit | let state = if inside then 1Z else 0Z in compared l i (i + length a) k (k + length b) inside = order (left state a) (left state b)} =
  let state = if inside then 1Z else 0Z in
  compared_def l i (i + length a) k (k + length b) inside; skip_is l i a; skip_is l k b; let s = skip a in let r = skip b in go_on_def s; go_on_def r; length_up a; length_up b;
  order_def (left state a) (left state b); order_def (go_on s) (go_on r);
  match s, r with
  | c :: s, d :: r ->
    nums_at_def l (i + length a - length (c :: s)) (c :: s); nums_at_def l (k + length b - length (d :: r)) (d :: r); sign_is c; sign_is d; length_up s; length_up r;
    let x = i + length a - length s in let y = k + length b - length r in compared_is l x s y r true
  | _ -> ()
[@@decreases length a]

(* {1 The key of a record} *)

let[@def] no_name (u : unit) : t list = [ 1_114_112Z ]
let (nameless_is @ total) (l : word list) (p : t) (b : {b : bag | bag_stands l p b}) : {u : unit | if is_unnamed l p then name_key b === no_name () else name_key b === said_of b && (match b with Blank -> false | Full _ -> true)} =
  let na = [ 110Z; 97Z ] in let nsa = [ 110Z; 47Z; 97Z ] in is_unnamed_def l p; no_data_def (); no_data__def (); no_name_def (); says_is l p b []; says_is l p b na; says_is l p b nsa; says_is l p b (no_data ()); name_key_def b; said_of_def b; is_nameless_def (said_of b);
  same_is [] (said_of b); same_is na (said_of b); same_is nsa (said_of b); same_is (no_data ()) (said_of b)

(* The numbers of a text of characters are from 0 to 1,114,111, also when it is cleaned. *)
let[@def] rec is_low (t : t list) : bool = match t with [] -> true | c :: r -> 0Z <= c && c <= 1_114_111Z && is_low r
let rec (left_low @ total) (state : t) (t : {t : t list | all_characters t}) : {u : unit | is_low (left state t)} =
  all_characters_def t; left_def state t; is_low_def (left state t); match t with [] -> () | c :: r -> is_character_def c; plain_sign_def c; left_low (if is_gap c then (if state = 0Z then 0Z else 2Z) else 1Z) r; is_low_def (plain_sign c :: left 1Z r)
(* The key of a name: low numbers, or the one of no name. *)
let[@def] is_name_key (t : t list) : bool @ ghost = ghost_ (is_low t || t === no_name ())
let (said_low @ total) (b : {b : bag | is_text b}) : {u : unit | is_low (said_of b)} = said_of_def b; is_text_def b; is_low_def []; match b with Blank -> () | Full t -> tidy_is t; left_low 0Z t
let (key_low @ total) (b : {b : bag | is_text b}) : {u : unit | is_name_key (name_key b)} =
  name_key_def b; is_text_def b; is_name_key_def (name_key b); no_name_def (); match b with Blank -> () | Full t -> tidy_is t; left_low 0Z t

let (no_name_last @ total) (a : {a : t list | is_low a}) : {u : unit | order a (no_name ()) = -1Z && order (no_name ()) a = 1Z} =
  is_low_def a; no_name_def (); order_def a (no_name ()); order_back a (no_name ())
let (names_are @ total) (l : word list) (p : t) (a : {a : bag | bag_stands l p a && is_text a}) (q : t) (b : {b : bag | bag_stands l q b && is_text b}) :
    {u : unit | names_compared l p q = order (name_key a) (name_key b)} =
  names_compared_def l p q; nameless_is l p a; nameless_is l q b; key_low a; key_low b; said_low a; said_low b; let x = name_key a in let y = name_key b in is_name_key_def x; is_name_key_def y; order_back x y;
  (if is_unnamed l p && not (is_unnamed l q) then no_name_last y else if is_unnamed l q && not (is_unnamed l p) then no_name_last x else ());
  if is_unnamed l p || is_unnamed l q then () else begin
    bag_stands_def l p a; bag_stands_def l q b; said_of_def a; said_of_def b; match a, b with Full s, Full t -> tidy_is s; tidy_is t; compared_is l (p + 1Z) s (q + 1Z) t false | _ -> () end

(* The key of a settlement in front of that of a type: -1 is smaller than all numbers of a name. *)
let rec (joined_order @ total) (a : {a : t list | is_name_key a}) (b : {b : t list | is_name_key b}) (s : t list) (r : t list) :
    {u : unit | order (joined a (-1Z :: s)) (joined b (-1Z :: r)) = (if order a b <> 0Z then order a b else order s r)} =
  is_name_key_def a; is_name_key_def b; no_name_def (); is_low_def a; is_low_def b; order_def a b; joined_def a (-1Z :: s); joined_def b (-1Z :: r); order_def (joined a (-1Z :: s)) (joined b (-1Z :: r)); is_low_def [];
  match a, b with v :: a, w :: b -> if v = w then begin is_name_key_def a; is_name_key_def b; joined_order a b s r end else () | _ -> ()
let (records_are @ total) (l : word list) (p : t) (x : {x : line | line_stands l p 0Z 2Z x && is_text x.one && is_text x.two}) (q : t) (y : {y : line | line_stands l q 0Z 2Z y && is_text y.one && is_text y.two}) :
    {u : unit | records_compared l p q = order (record_key x) (record_key y)} =
  records_compared_def l p q; line_stands_def l p 0Z 2Z x; line_stands_def l q 0Z 2Z y; names_are l p x.one q y.one; names_are l (behind_bag l p) x.two (behind_bag l q) y.two; record_key_def x; record_key_def y;
  key_low x.one; key_low y.one; joined_order (name_key x.one) (name_key y.one) (name_key x.two) (name_key y.two)
