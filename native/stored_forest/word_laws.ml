(* Words, lines and numbers of a stored text: what is written is read, and what is read was written. *)
open Text_spec
open Asked_spec
open Stored_spec
open Plain_stored

let rec (same_is @ total) (v : signs) (w : signs) : {u : unit | same_text v w === (v === w)} = same_text_def v w; match v, w with _ :: v, _ :: w -> same_is v w | _ -> ()

(* {1 Piles} *)

let rec (onto_twice @ total) (a : ('a : immutable_data) list) (b : ('a : immutable_data) list) : {u : unit | onto (onto a b) [] === onto b a} = onto_def a b; match a with [] -> () | v :: r -> onto_def (v :: b) r; onto_twice r (v :: b)
let (turned @ total) (a : ('a : immutable_data) list) : {u : unit | onto (onto a []) [] === a} = onto_twice a []; onto_def [] a
let rec (onto_joins @ total) (a : signs) (b : signs) (c : signs) : {u : unit | Text_laws.append (onto a b) c === onto a (Text_laws.append b c)} =
  onto_def a b; onto_def a (Text_laws.append b c); match a with [] -> () | v :: r -> Text_laws.append_def (v :: b) c; onto_joins r (v :: b) c
let rec (join_none @ total) (a : signs) : {u : unit | Text_laws.append a [] === a} = Text_laws.append_def a []; match a with [] -> () | _ :: r -> join_none r

(* {1 Pieces} *)

let[@def] rec free (c : int) (w : signs) : bool = match w with [] -> true | d :: r -> d <> c && free c r
let[@def] rec all_free (c : int) (l : signs list) : bool = match l with [] -> true | w :: r -> free c w && all_free c r
let rec (word_free @ total) (w : signs) : {u : unit | is_word w = (free 32 w && free 10 w)} = is_word_def w; free_def 32 w; free_def 10 w; match w with [] -> () | c :: r -> is_def c 32; is_def c 10; word_free r

let rec (cut_word @ total) (c : int) (word : signs) (front : signs list) (w : {w : signs | free c w}) (r : signs) : {u : unit | cut_on c word front (Text_laws.append w r) === cut_on c (onto w word) front r} =
  free_def c w; Text_laws.append_def w r; onto_def w word; match w with [] -> () | d :: m -> cut_on_def c word front (Text_laws.append w r); cut_word c (d :: word) front m r
let rec (words_cut @ total) (c : int) (front : signs list) (l : {l : signs list | all_free c l && (match l with [] -> false | _ :: _ -> true)}) : {u : unit | cut_on c [] front (with_between c l) === onto l front} =
  all_free_def c l; with_between_def c l; onto_def l front;
  match l with
  | [] -> ()
  | w :: r ->
    turned w;
    (match r with
      | [] -> join_none w; cut_word c [] front w []; cut_on_def c (onto w []) front []; onto_def [] (w :: front)
      | _ :: _ -> let m = with_between c r in cut_word c [] front w (c :: m); cut_on_def c (onto w []) front (c :: m); words_cut c (w :: front) r)
let rec (lines_cut @ total) (front : signs list) (l : {l : signs list | all_free 10 l}) : {u : unit | cut_on 10 [] front (with_newlines l) === [] :: onto l front} =
  all_free_def 10 l; with_newlines_def l; onto_def l front; onto_def [] ([] : signs); cut_on_def 10 [] front [];
  match l with [] -> () | w :: r -> let m = with_newlines r in turned w; cut_word 10 [] front w (10 :: m); cut_on_def 10 (onto w []) front (10 :: m); lines_cut (w :: front) r

let[@def] is_some_list (l : signs list) : bool = match l with [] -> false | _ :: _ -> true
let rec (between_same @ total) (c : int) (f : signs list) (x : {x : signs list | is_some_list x}) (y : {y : signs list | is_some_list y && with_between c x === with_between c y}) :
    {u : unit | with_between c (onto f x) === with_between c (onto f y)} =
  onto_def f x; onto_def f y; is_some_list_def x; is_some_list_def y; match f with [] -> () | v :: r -> with_between_def c (v :: x); with_between_def c (v :: y); is_some_list_def (v :: x); is_some_list_def (v :: y); between_same c r (v :: x) (v :: y)
(* The pieces of a text with the character between them are the text. *)
let rec (pieces_back @ total) (c : int) (word : signs) (front : signs list) (w : signs) : {u : unit | with_between c (onto (cut_on c word front w) []) === with_between c (onto front [ onto word w ])} =
  cut_on_def c word front w; let first = onto word [] in onto_def (first :: front) [];
  match w with
  | [] -> ()
  | d :: r ->
    if d = c then begin
      pieces_back c [] (first :: front) r; onto_def [] r; onto_def (first :: front) [ r ];
      onto_joins word [] w; Text_laws.append_def [] w; with_between_def c [ first; r ]; with_between_def c [ r ]; with_between_def c [ onto word w ];
      is_some_list_def [ first; r ]; is_some_list_def [ onto word w ]; between_same c front [ first; r ] [ onto word w ]
    end else begin pieces_back c (d :: word) front r; onto_def (d :: word) r end
let (words_back @ total) (w : signs) : {u : unit | with_between 32 (onto (cut_on 32 [] [] w) []) === w} = pieces_back 32 [] [] w; onto_def [] w; onto_def [] [ (w : signs) ]; with_between_def 32 [ w ]
let rec (newlines_same @ total) (l : signs list) (x : {x : signs list | is_some_list x}) (y : {y : signs list | with_between 10 x === with_newlines y}) : {u : unit | with_between 10 (onto l x) === with_newlines (onto l y)} =
  onto_def l x; onto_def l y; is_some_list_def x; match l with [] -> () | v :: r -> with_between_def 10 (v :: x); with_newlines_def (v :: y); is_some_list_def (v :: x); newlines_same r (v :: x) (v :: y)
let (lines_back @ total) (w : signs) (l : {l : signs list | cut_on 10 [] [] w === [] :: l}) : {u : unit | with_newlines (onto l []) === w} =
  pieces_back 10 [] [] w; onto_def [] w; onto_def [] [ (w : signs) ]; with_between_def 10 [ w ]; onto_def (([] : signs) :: l) []; with_between_def 10 [ [] ]; with_newlines_def []; is_some_list_def [ [] ]; newlines_same l [ [] ] []

(* {1 The kinds of words}  None of them has a blank or a newline in it. *)

let rec (loose_word @ total) (seen : bool) (point : bool) (w : {w : signs | loose_from seen point w}) : {u : unit | is_word w} =
  loose_from_def seen point w; is_word_def w; match w with [] -> () | c :: r -> is_numeral_def c; is_def c 46; is_def c 32; is_def c 10; if is_numeral c then loose_word true point r else loose_word seen true r
let (loose_is_word @ total) (w : {w : signs | is_loose w}) : {u : unit | is_word w} = is_loose_def w; loose_word false false w
let (signed_is_word @ total) (w : {w : signs | is_loose_signed w}) : {u : unit | is_word w} =
  is_loose_signed_def w; is_word_def w; match w with [] -> () | c :: r -> is_def c 45; is_def c 32; is_def c 10; if is c 45 then loose_is_word r else loose_is_word w
let rec (onto_word @ total) (a : signs) (b : signs) : {u : unit | is_word (onto a b) = (is_word a && is_word b)} = onto_def a b; is_word_def a; match a with [] -> () | c :: r -> is_word_def (c :: b); onto_word r (c :: b)
let (bracketed_is_word @ total) (w : {w : signs | is_bracketed w}) : {u : unit | is_word w} =
  is_bracketed_def w; is_word_def w;
  match w with
  | [] -> ()
  | c :: r -> is_def c 40; is_def c 32; is_def c 10; onto_word r []; is_word_def []; let m = onto r [] in is_word_def m; (match m with [] -> () | d :: m -> is_def d 41; is_def d 32; is_def d 10; loose_is_word m)
let rec (behind_word @ total) (p : Bigint.t) (v : Bigint.t) (w : {w : signs | match behind_point p v w with Some _ -> true | None -> false}) : {u : unit | is_word w} =
  behind_point_def p v w; is_word_def w; match w with [] -> () | c :: r -> is_numeral_def c; is_def c 32; is_def c 10; behind_word (Bigint.sub p 1Z) (Bigint.add (Bigint.mul 10Z v) (numeral c)) r
let rec (before_word @ total) (p : Bigint.t) (v : Bigint.t) (w : {w : signs | match before_point p v w with Some _ -> true | None -> false}) : {u : unit | is_word w} =
  before_point_def p v w; is_word_def w;
  match w with [] -> () | c :: r -> is_numeral_def c; is_def c 46; is_def c 32; is_def c 10; if is_numeral c then before_word p (Bigint.add (Bigint.mul 10Z v) (numeral c)) r else (match r with [] -> () | _ :: _ -> behind_word p v r)
let (decimal_is_word @ total) (p : Bigint.t) (w : {w : signs | match decimal p w with Some _ -> true | None -> false}) : {u : unit | is_word w} =
  decimal_def p w; is_word_def w;
  match w with [] -> () | c :: r -> is_def c 45; is_def c 32; is_def c 10; if is c 45 then begin unsigned_def p r; before_word p 0Z r end else begin unsigned_def p w; before_word p 0Z w end

(* {1 The number of a node} *)

open Bigint

let (last_is @ total) (v : {v : t | 0Z <= v}) : {u : unit | let c = last_digit v in is_numeral c && numeral c = v mod 10Z && (is c 48 === (v mod 10Z = 0Z)) && not (is c 32) && not (is c 10) && not (is c 41)} =
  let c = last_digit v in Text_laws.last_is v; last_digit_def v; Text_spec.is_digit_def c; Text_spec.digit_def c; is_numeral_def c; numeral_def c; is_def c 48; is_def c 32; is_def c 10; is_def c 41
let rec (digits_read @ total) (k : {k : t | 1Z <= k}) (r : signs) : {u : unit | number_of (digits k r) === number_from k r && is_word r === is_word (digits k r)} =
  digits_def k r; last_is k; let c = last_digit k in is_word_def (c :: r);
  if k < 10Z then number_of_def (c :: r) else begin digits_read (k / 10Z) (c :: r); number_from_def (k / 10Z) (c :: r) end
[@@decreases if k < 0Z then 0Z else k]
let (number_there @ total) (k : {k : t | 1Z <= k}) : {u : unit | number_of (digits k [ 41 ]) === Some k && is_word (digits k [ 41 ])} =
  digits_read k [ 41 ]; number_from_def k [ 41 ]; is_numeral_def 41; is_def 41 41; is_word_def [ 41 ]; is_word_def []; is_def 41 32; is_def 41 10
let (last_back @ total) (v : {v : t | 0Z <= v}) (c : {c : int | is_numeral c}) : {u : unit | let w = 10Z * v + numeral c in last_digit w === c && w / 10Z = v && 0Z <= numeral c && numeral c <= 9Z} =
  is_numeral_def c; numeral_def c; let w = 10Z * v + numeral c in last_digit_def w; Text_laws.last_is w; Text_spec.digit_def (last_digit w); Text_spec.is_digit_def (last_digit w)
let rec (number_back @ total) (v : {v : t | 1Z <= v}) (w : signs) : {u : unit | match number_from v w with Some k -> digits v w === digits k [ 41 ] && 1Z <= k | None -> true} =
  number_from_def v w;
  match w with
  | [] -> ()
  | c :: r -> is_def c 41; if is_numeral c then begin last_back v c; digits_def (10Z * v + numeral c) r; number_back (10Z * v + numeral c) r end else ()
let (number_was @ total) (w : signs) : {u : unit | match number_of w with Some k -> w === digits k [ 41 ] && 1Z <= k | None -> true} =
  number_of_def w; match w with [] -> () | c :: r -> is_def c 48; if is_numeral c && not (is c 48) then begin is_numeral_def c; numeral_def c; last_back 0Z c; digits_def (numeral c) r; number_back (numeral c) r end else ()

(* {1 The blanks in front} *)

let rec (gaps_move @ total) (n : t) (l : signs list) : {u : unit | gaps n ([] :: l) === [] :: gaps n l} = gaps_def n l; gaps_def n ([] :: l); if n <= 0Z then () else gaps_move (n - 1Z) l
[@@decreases if n <= 0Z then 0Z else n]
let rec (gaps_turned @ total) (n : t) (l : signs list) (a : signs list) : {u : unit | onto (gaps n l) a === onto l (gaps n a)} =
  gaps_def n l; gaps_def n a; if n <= 0Z then () else begin onto_def (([] : signs) :: gaps (n - 1Z) l) a; gaps_turned (n - 1Z) l (([] : signs) :: a); gaps_move (n - 1Z) a end
[@@decreases if n <= 0Z then 0Z else n]
let rec (gaps_there @ total) (k : t) (n : {n : t | 0Z <= n}) : {u : unit | empty_from k (gaps n []) === Some (k + n)} = gaps_def n []; empty_from_def k (gaps n []); if n <= 0Z then () else gaps_there (k + 1Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (gaps_back @ total) (k : t) (l : signs list) : {u : unit | match empty_from k l with Some n -> k <= n && l === gaps (n - k) [] | None -> true} =
  empty_from_def k l; match l with [] -> gaps_def 0Z [] | w :: r -> gaps_back (k + 1Z) r; (match w with [] -> (match empty_from k l with Some n -> gaps_def (n - k) [] | None -> ()) | _ :: _ -> ())
let rec (gaps_free @ total) (c : int) (n : t) (l : {l : signs list | all_free c l}) : {u : unit | all_free c (gaps n l)} = gaps_def n l; if n <= 0Z then () else begin all_free_def c ([] :: gaps (n - 1Z) l); free_def c []; gaps_free c (n - 1Z) l end
[@@decreases if n <= 0Z then 0Z else n]
