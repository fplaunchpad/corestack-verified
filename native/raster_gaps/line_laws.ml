(* The whole program, from the characters of the input to the lines that it gives out: each line is right, and no other lines are. *)
open Word_spec
open Text_spec
open Text_laws
open Json_spec
module View = Vox_string_view

(* {1 One line} *)

(* A line feed ends the text, and there is no other. *)
let[@def] rec is_one_line (t : text) : bool = match t with [] -> false | c :: r -> (match r with [] -> c = 10 | _ :: _ -> c <> 10 && is_one_line r)
let (longer @ total) (c : {c : int | c <> 10}) (l : {l : text | is_one_line l}) : {u : unit | is_one_line (c :: l)} = is_one_line_def (c :: l); is_one_line_def l
let rec (digits_line @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (l : {l : text | is_one_line l}) : {u : unit | is_one_line (digits v l)} =
  digits_def v l; last_is v; longer (last_digit v) l; if Bigint.( < ) v 10Z then () else digits_line (Bigint.div v 10Z) (last_digit v :: l)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (value_line @ total) (v : Bigint.t option) (l : {l : text | is_one_line l}) : {u : unit | is_one_line (Json_spec.cell_text v l)} =
  Json_spec.cell_text_def v l;
  match v with
  | None -> longer 108 l; longer 108 (108 :: l); longer 117 (108 :: 108 :: l); longer 110 (117 :: 108 :: 108 :: l)
  | Some v -> written_def v l; if Bigint.( < ) v 0Z then begin digits_line (Bigint.neg v) l; longer 45 (digits (Bigint.neg v) l) end else digits_line v l
let (comma_line @ total) (l : {l : text | is_one_line l}) : {u : unit | is_one_line (44 :: 32 :: l)} = longer 32 l; longer 44 (32 :: l)
let rec (row_line @ total) (n : Bigint.t) (a : Bigint.t option list) (l : {l : text | is_one_line l}) : {u : unit | is_one_line (row_text n a l)} =
  row_text_def n a l; longer 93 l;
  if Bigint.( <= ) n 0Z then () else match a with
  | [] -> ()
  | v :: _ -> if Bigint.equal n 1Z then value_line v (93 :: l) else begin let r = row_text (Bigint.sub n 1Z) (pair_off a) l in row_line (Bigint.sub n 1Z) (pair_off a) l; comma_line r; value_line v (44 :: 32 :: r) end
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (rows_line @ total) (w : Bigint.t) (h : Bigint.t) (a : Bigint.t option list) (l : {l : text | is_one_line l}) : {u : unit | is_one_line (rows_text w h a l)} =
  rows_text_def w h a l; longer 93 l;
  if Bigint.( <= ) h 0Z then () else begin
    let r = if Bigint.equal h 1Z then 93 :: l else 44 :: 32 :: rows_text w (Bigint.sub h 1Z) (pairs_off w a) l in
    (if Bigint.equal h 1Z then () else begin rows_line w (Bigint.sub h 1Z) (pairs_off w a) l; comma_line (rows_text w (Bigint.sub h 1Z) (pairs_off w a) l) end); row_line w a r; longer 91 (row_text w a r) end
[@@decreases if Bigint.( <= ) h 0Z then 0Z else h]
let (raster_line @ total) (w : Bigint.t) (h : Bigint.t) (a : Bigint.t option list) : {u : unit | is_one_line (raster_text w h a)} =
  raster_text_def w h a; let m = [ 125; 10 ] in is_one_line_def [ 10 ]; is_one_line_def m; let b = (match a with [] -> [] | _ :: r -> r) in rows_line w h b m; let r = rows_text w h b m in
  longer 91 r; let r = 91 :: r in longer 32 r; let r = 32 :: r in longer 58 r; let r = 58 :: r in longer 34 r; let r = 34 :: r in longer 115 r; let r = 115 :: r in longer 107 r; let r = 107 :: r in longer 114 r; let r = 114 :: r in longer 97 r; let r = 97 :: r in longer 109 r;
  let r = 109 :: r in longer 34 r; let r = 34 :: r in comma_line r; let r = 44 :: 32 :: r in rows_line w h a r; let r = rows_text w h a r in
  longer 91 r; let r = 91 :: r in longer 32 r; let r = 32 :: r in longer 58 r; let r = 58 :: r in longer 34 r; let r = 34 :: r in longer 115 r; let r = 115 :: r in longer 101 r; let r = 101 :: r in longer 117 r; let r = 117 :: r in longer 108 r; let r = 108 :: r in longer 97 r;
  let r = 97 :: r in longer 118 r; let r = 118 :: r in longer 34 r; let r = 34 :: r in longer 123 r
let (refused_line @ total) (why : Bigint.t) : {u : unit | is_one_line (refused_text why)} =
  refused_text_def why; is_one_line_def [ 10 ]; let e = [ 10 ] in longer 125 e; let e = 125 :: e in longer 34 e; let e = 34 :: e in
  longer 101 e; longer 104 e; longer 119 e; longer 122 (101 :: e); longer 105 (122 :: 101 :: e); longer 83 (105 :: 122 :: 101 :: e); longer 99 (104 :: e); longer 97 (99 :: 104 :: e); longer 101 (97 :: 99 :: 104 :: e); longer 82 (101 :: 97 :: 99 :: 104 :: e);
  longer 111 (119 :: e); longer 76 (111 :: 119 :: e); longer 117 (101 :: e); longer 108 (117 :: 101 :: e); longer 97 (108 :: 117 :: 101 :: e); longer 86 (97 :: 108 :: 117 :: 101 :: e); longer 108 (101 :: e); longer 97 (108 :: 101 :: e); longer 99 (97 :: 108 :: 101 :: e);
  longer 83 (99 :: 97 :: 108 :: 101 :: e);
  let r = (if Bigint.equal why 11Z then [ 83; 105; 122; 101; 34; 125; 10 ] else if Bigint.equal why 12Z then [ 82; 101; 97; 99; 104; 34; 125; 10 ] else if Bigint.equal why 13Z then [ 76; 111; 119; 34; 125; 10 ] else if Bigint.equal why 14Z then [ 86; 97; 108; 117; 101; 34; 125; 10 ] else [ 83; 99; 97; 108; 101; 34; 125; 10 ]) in
  longer 34 r; let r = 34 :: r in longer 32 r; let r = 32 :: r in longer 58 r; let r = 58 :: r in longer 34 r; let r = 34 :: r in longer 100 r; let r = 100 :: r in longer 101 r; let r = 101 :: r in longer 115 r; let r = 115 :: r in longer 117 r; let r = 117 :: r in longer 102 r;
  let r = 102 :: r in longer 101 r; let r = 101 :: r in longer 114 r; let r = 114 :: r in longer 34 r; let r = 34 :: r in longer 123 r;
  longer 108 e; longer 108 [ 10 ]; longer 108 [ 108; 10 ]; longer 117 [ 108; 108; 10 ]; longer 110 [ 117; 108; 108; 10 ]
let (answer_line_is @ total) (l : word list) (a : Bigint.t option list) : {u : unit | is_one_line (answer_text l a)} =
  answer_text_def l a; is_one_line_def [ 10 ]; match a with [] -> () | v :: r -> (match v with Some why -> refused_line why | None -> ()); (match l with _ :: _ :: _ :: _ :: _ :: Word (Some w) :: Word (Some h) :: _ -> raster_line w h r | _ -> ())

(* [t] is a line of the input, [out] the line that is given out for it, and [a] its values: they are right for the words of [t], and [out] has the tokens that say
   them, written in the one way of json_spec.ml. *)
let[@def] line_right (t : text) (out : text) (a : Bigint.t option list) : bool @ ghost = ghost_ (
  let l = words_in t in Rule_plain.right l a && Token_spec.tokens out === Json_plain.answer_tokens l a && is_one_line out && out === answer_text l a)
let (line_told @ total) (t : text) : {u : unit | line_right t (line_answer t) (Question_spec.reply (words_in t))} = ghost_ (
  let l = words_in t in let a = Question_spec.reply l in line_answer_def t; Rule_laws.reply_is_right l; Print_laws.answer_read l a; answer_line_is l a; Token_spec.tokens_def (answer_text l a); line_right_def t (line_answer t) a)

(* {1 All lines} *)

(* As many lines are given out as there are, in the same order, and each is right. *)
let[@def] rec all_right (l : text list) (out : text list) (a : Bigint.t option list list) : bool @ ghost = ghost_ (
  match l, out, a with [], [], [] -> true | t :: l, o :: out, a :: more -> line_right t o a && all_right l out more | _ -> false)
let[@def] rec replies (l : text list) : Bigint.t option list list = match l with [] -> [] | t :: r -> Question_spec.reply (words_in t) :: replies r
let rec (all_told @ total) (l : text list) : {u : unit | all_right l (line_answers l) (replies l)} =
  line_answers_def l; replies_def l; all_right_def l (line_answers l) (replies l); match l with [] -> () | t :: rest -> ghost_ (line_told t); all_told rest
let rec (only_one @ total) (falls : Root_plain.falls @ total) (l : text list) (x : text list) (a : {a : Bigint.t option list list | all_right l x a}) (y : text list) (b : {b : Bigint.t option list list | all_right l y b}) : {u : unit | x === y && a === b} = ghost_ (
  all_right_def l x a; all_right_def l y b;
  match l, x, a, y, b with t :: l, o :: x, v :: a, p :: y, w :: b -> line_right_def t o v; line_right_def t p w; Rule_laws.one_answer falls (words_in t) v w; only_one falls l x a y b | _ -> ())

(* {1 One way to cut the input into lines} *)

let[@def] line_ends (r : text) : bool = match r with [] -> true | c :: _ -> c = 10
let rec (same_line @ total) (w : {w : text | no_feed w}) (r : {r : text | line_ends r}) (x : {x : text | no_feed x}) (q : {q : text | line_ends q && append w r === append x q}) : {u : unit | w === x && r === q} =
  no_feed_def w; no_feed_def x; append_def w r; append_def x q; line_ends_def r; line_ends_def q;
  match w, x with _ :: w, _ :: x -> same_line w r x q | _ -> ()
let rec (append_nothing @ total) (w : text) : {u : unit | append w [] === w} = append_def w []; match w with [] -> () | _ :: later -> append_nothing later
(* What follows the first line in a text of lines. *)
let[@def] behind_first (l : text list) : text = match l with [] -> [] | _ :: later -> (match later with [] -> [] | _ -> 10 :: glued later)
let (first_line @ total) (l : text list) : {u : unit | line_ends (behind_first l) && (match l with [] -> true | w :: _ -> glued l === append w (behind_first l))} =
  behind_first_def l; glued_def l; line_ends_def (behind_first l); match l with [] -> () | w :: _ -> append_nothing w
let rec (same_glued @ total) (a : {a : text list | no_feeds a}) (b : {b : text list | no_feeds b && glued a === glued b && (match a, b with [], [] | _ :: _, _ :: _ -> true | _ -> false)}) : {u : unit | a === b} =
  no_feeds_def a; no_feeds_def b; first_line a; first_line b; behind_first_def a; behind_first_def b;
  match a, b with w :: a', x :: b' -> same_line w (behind_first a) x (behind_first b); (match a', b' with _ :: _, _ :: _ -> same_glued a' b' | _ -> ()) | _ -> ()
let (one_cutting @ total) (b : characters) (l : {l : text list | cut_into b l}) (m : {m : text list | cut_into b m}) : {u : unit | l === m} = ghost_ (cut_into_def b l; cut_into_def b m; same_glued l m)
