(* The line that is given out has the tokens that json_plain.ml says, and is one line. *)
open Bigint
open Word_spec
open Token_spec
open Json_spec
open Plain
open Place_laws
open Rule_plain
open Json_plain
open Token_laws

let (value_read @ total) (v : t option) (later : {l : text | not (starts_word l)}) : {u : unit | tokens_from Between (cell_text v later) === value_token v :: tokens_from Between later} =
  cell_text_def v later; value_token_def v; match v with None -> null_read later | Some v -> number_read v later
let (separated @ total) (later : text) : {u : unit | tokens_from Between (44 :: 32 :: later) === Comma :: tokens_from Between later && not (starts_word (44 :: 32 :: later))} =
  sign_in_def 44; is_sign_def Comma; sign_read 44 (32 :: later); is_blank_def 32; blank_read 32 later
let (bracket_read @ total) (later : text) :
    {u : unit | tokens_from Between (93 :: later) === Bracket_end :: tokens_from Between later && not (starts_word (93 :: later)) && tokens_from Between (91 :: later) === Bracket :: tokens_from Between later && not (starts_word (91 :: later))} =
  sign_in_def 93; is_sign_def Bracket_end; sign_read 93 later; sign_in_def 91; is_sign_def Bracket; sign_read 91 later
let rec (none_behind @ total) (a : t option list) (o : {o : t | 0Z <= o && tail a o === []}) : {u : unit | tail a (o + 1Z) === []} =
  tail_def a o; tail_def a (o + 1Z); match a with [] -> () | _ :: r -> if o = 0Z then () else none_behind r (o - 1Z)
let (pair_is @ total) (a : t option list) (o : {o : t | 0Z <= o}) : {u : unit | pair_off (tail a o) === tail a (o + 2Z)} = pair_off_def (tail a o); tail_step a o; tail_step a (o + 1Z);
  match tail a o with [] -> none_behind a o; none_behind a (o + 1Z) | _ :: r -> (match r with [] -> none_behind a (o + 1Z) | _ :: _ -> ())
let rec (pairs_are @ total) (n : t) (a : t option list) (o : {o : t | 0Z <= o}) : {u : unit | pairs_off n (tail a o) === tail a (if n <= 0Z then o else o + 2Z * n)} =
  pairs_off_def n (tail a o); if n <= 0Z then () else begin pair_is a o; pairs_are (n - 1Z) a (o + 2Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (row_read @ total) (w : t) (a : t option list) (o : {o : t | 0Z <= o && o + 2Z * (w - 1Z) < size a}) (x : {x : t | 0Z <= x && x < w}) (l : text) :
    {u : unit | tokens_from Between (row_text (w - x) (tail a (o + 2Z * x)) l) === put_row (row_at w a o x) (tokens_from Between l)} =
  let p = o + 2Z * x in let r = tail a p in row_text_def (w - x) r l; tail_step a p; tail_size a p; bracket_read l; row_at_def w a o x; row_at_def w a o (x + 1Z); put_row_def (row_at w a o x) (tokens_from Between l);
  match r with
  | [] -> ()
  | v :: _ -> if x = w - 1Z then value_read v (93 :: l) else begin row_read w a o (x + 1Z) l; pair_is a p; let s = row_text (w - x - 1Z) (pair_off r) l in separated s; value_read v (44 :: 32 :: s) end
[@@decreases w - x]
let rec (rows_read @ total) (w : {w : t | 1Z <= w}) (h : t) (a : t option list) (o : {o : t | 0Z <= o && o + 2Z * (w * h) <= size a + 1Z}) (y : {y : t | 0Z <= y && y < h}) (l : text) :
    {u : unit | tokens_from Between (rows_text w (h - y) (tail a (o + 2Z * (y * w))) l) === put_rows (rows_at w h a o y) (tokens_from Between l)} =
  let p = o + 2Z * (y * w) in let r = tail a p in let _ : {u : unit | 0Z <= y * w && y * w + w <= w * h && (y + 1Z) * w = y * w + w} = (let _ : {u : unit | 0Z <= (h - y - 1Z) * w} = () in ()) in
  rows_text_def w (h - y) r l; rows_at_def w h a o y; rows_at_def w h a o (y + 1Z); put_rows_def (rows_at w h a o y) (tokens_from Between l); bracket_read l;
  let later = if y = h - 1Z then 93 :: l else 44 :: 32 :: rows_text w (h - y - 1Z) (pairs_off w r) l in row_read w a p 0Z later; bracket_read (row_text w r later);
  if y = h - 1Z then () else begin rows_read w h a o (y + 1Z) l; pairs_are w a p; separated (rows_text w (h - y - 1Z) (pairs_off w r) l) end
[@@decreases h - y]

(* {1 The names} *)

let (named @ total) (n : {n : name | is_name n}) (later : text) : {u : unit | tokens_from Between (34 :: quoted (name_text n) later) === Name n :: tokens_from Between later} = name_is n; text_read (name_text n) later
let (values_read @ total) (l : text) : {u : unit | tokens_from Between (34 :: 118 :: 97 :: 108 :: 117 :: 101 :: 115 :: 34 :: 58 :: 32 :: 91 :: l) === Name Values :: Colon :: Bracket :: tokens_from Between l} =
  let r = 58 :: 32 :: 91 :: l in is_name_def Values; name_text_def Values; named Values r; quoted_def (name_text Values) r; quoted_def [ 97; 108; 117; 101; 115 ] r; quoted_def [ 108; 117; 101; 115 ] r; quoted_def [ 117; 101; 115 ] r; quoted_def [ 101; 115 ] r; quoted_def [ 115 ] r; quoted_def [] r;
  sign_in_def 58; is_sign_def Colon; sign_read 58 (32 :: 91 :: l); is_blank_def 32; blank_read 32 (91 :: l); bracket_read l
let (marks_read @ total) (l : text) : {u : unit | tokens_from Between (34 :: 109 :: 97 :: 114 :: 107 :: 115 :: 34 :: 58 :: 32 :: 91 :: l) === Name Marks :: Colon :: Bracket :: tokens_from Between l} =
  let r = 58 :: 32 :: 91 :: l in is_name_def Marks; name_text_def Marks; named Marks r; quoted_def (name_text Marks) r; quoted_def [ 97; 114; 107; 115 ] r; quoted_def [ 114; 107; 115 ] r; quoted_def [ 107; 115 ] r; quoted_def [ 115 ] r; quoted_def [] r;
  sign_in_def 58; is_sign_def Colon; sign_read 58 (32 :: 91 :: l); is_blank_def 32; blank_read 32 (91 :: l); bracket_read l
let (last_read @ total) (u : unit) : {u : unit | tokens_from Between [ 125; 10 ] === [ Brace_end ] && tokens_from Between [ 10 ] === []} =
  sign_in_def 125; is_sign_def Brace_end; sign_read 125 [ 10 ]; is_blank_def 10; blank_read 10 []; tokens_from_def Between []; ended_def Between []
let (refused_read @ total) (l : text) : {u : unit | tokens_from Between (34 :: 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 34 :: 58 :: 32 :: l) === Name Refused :: Colon :: tokens_from Between l} =
  let r = 58 :: 32 :: l in is_name_def Refused; name_text_def Refused; named Refused r; quoted_def (name_text Refused) r; quoted_def [ 101; 102; 117; 115; 101; 100 ] r; quoted_def [ 102; 117; 115; 101; 100 ] r; quoted_def [ 117; 115; 101; 100 ] r; quoted_def [ 115; 101; 100 ] r; quoted_def [ 101; 100 ] r;
  quoted_def [ 100 ] r; quoted_def [] r; sign_in_def 58; is_sign_def Colon; sign_read 58 (32 :: l); is_blank_def 32; blank_read 32 l
let (reason_read @ total) (why : {w : t | 11Z <= w && w <= 15Z}) : {u : unit | tokens_from Between (refused_text why) === [ Brace; Name Refused; Colon; Name (Refusal why); Brace_end ]} =
  refused_text_def why; let n = Refusal why in let r = [ 125; 10 ] in is_name_def n; name_text_def n; named n r; last_read (); let q = 34 :: quoted (name_text n) r in refused_read q;
  sign_in_def 123; is_sign_def Brace; sign_read 123 (34 :: 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 34 :: 58 :: 32 :: q);
  let w = name_text n in quoted_def w r; (match w with [] -> () | _ :: w -> quoted_def w r; (match w with [] -> () | _ :: w -> quoted_def w r; (match w with [] -> () | _ :: w -> quoted_def w r; (match w with [] -> () | _ :: w -> quoted_def w r; (match w with [] -> () | _ :: w -> quoted_def w r)))))

(* {1 The whole answer} *)

let (answer_read @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | tokens_from Between (answer_text l a) === answer_tokens l a} =
  right_def l a; answer_text_def l a; answer_tokens_def l a; alone_def a 2Z; alone_def a 11Z; alone_def a 12Z; alone_def a 13Z; alone_def a 14Z; alone_def a 15Z; size_def a; out_def a 0Z; value_def a 0Z;
  gives_def a 0Z 0Z; gives_def a 0Z 2Z; gives_def a 0Z 11Z; gives_def a 0Z 12Z; gives_def a 0Z 13Z; gives_def a 0Z 14Z; gives_def a 0Z 15Z; raster_right_def l a; size_def [];
  match a with
  | [] -> ()
  | v :: r ->
    size_up r; size_def r; (match r with [] -> () | _ :: s -> size_up s);
    if is_question l && not (bad_size l) && not (bad_reach l) && not (too_far (number_at l 0Z)) && not (bad_value l 7Z (amount l)) && not (bad_scale l) then begin
      Rule_laws.numbers_are l; Rule_laws.question_in_def l; bad_size_def l; let w = wide l in let h = high l in outside_def 1Z w 4_000Z; outside_def 1Z h 4_000Z; let _ : {u : unit | 1Z <= w * h} = () in
      tail_step a 0Z; tail_step a 1Z; tail_def a 0Z; tail_size a 1Z; let m = [ 125; 10 ] in last_read (); raster_text_def w h r; rows_read w h a 2Z 0Z m; let e = rows_text w h (tail a 2Z) m in marks_read e; let t = 34 :: 109 :: 97 :: 114 :: 107 :: 115 :: 34 :: 58 :: 32 :: 91 :: e in separated t;
      let c = 44 :: 32 :: t in rows_read w h a 1Z 0Z c; let f = rows_text w h r c in values_read f; sign_in_def 123; is_sign_def Brace; sign_read 123 (34 :: 118 :: 97 :: 108 :: 117 :: 101 :: 115 :: 34 :: 58 :: 32 :: 91 :: f)
    end else (match v with Some why -> if why = 2Z then begin refused_text_def 2Z; starts_word_def [ 10 ]; Text_spec.is_digit_def 10; is_letter_def 10; null_read [ 10 ]; last_read () end else reason_read why | None -> ())
