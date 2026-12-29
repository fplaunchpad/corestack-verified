(* Tokens and how they are written. [spaced] writes tokens with blanks of any kind in front of each, and reading gives the same tokens back. *)
open Token_spec

(* A number, or a word without quotes, goes on behind these characters. *)
let[@def] starts_word (t : text) : bool = match t with [] -> false | c :: _ -> Text_spec.is_digit c || is_letter c
let[@def] is_sign (k : token) : bool = match k with Brace | Brace_end | Bracket | Bracket_end | Comma | Colon -> true | _ -> false

(* {1 Numbers} *)

let (digit_is @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) :
    {u : unit | let c = Text_spec.last_digit v in Text_spec.is_digit c && Text_spec.digit c === Bigint.modulo v 10Z && (c = 48) === Bigint.equal (Bigint.modulo v 10Z) 0Z && not (is_blank c) && not (is_letter c) && c <> 45 && c <> 34} =
  let c = Text_spec.last_digit v in Text_spec.last_digit_def v; Text_spec.is_digit_def c; Text_spec.digit_def c; is_blank_def c; is_letter_def c
(* The digits of a number from 1 on, read between two tokens or behind a minus. *)
let rec (digits_read @ total) (minus : bool) (v : {v : Bigint.t | Bigint.( <= ) 1Z v}) (later : text) :
    {u : unit | let t = Text_spec.digits v later in let r = tokens_from (Digits (minus, v)) later in
      (if minus then tokens_from Minus t === r else tokens_from Between t === r) && (match t with [] -> false | c :: _ -> Text_spec.is_digit c)} =
  let t = Text_spec.digits v later in let c = Text_spec.last_digit v in let m = if minus then Minus else Between in Text_spec.digits_def v later; digit_is v;
  if Bigint.( < ) v 10Z then begin tokens_from_def m t; goes_on_def m c; begins_def c; ended_def m (tokens_from (Digits (minus, v)) later) end
  else begin
    let u = Bigint.div v 10Z in digits_read minus u (c :: later); let n = Digits (minus, u) in tokens_from_def n (c :: later); goes_on_def n c
  end
[@@decreases v]
let (number_ends @ total) (m : {m : mode | match m with Digits _ | Zero | Unquoted _ -> true | _ -> false}) (later : {t : text | not (starts_word t)}) : {u : unit | tokens_from m later === ended m (tokens_from Between later)} =
  tokens_from_def m later; tokens_from_def Between later; starts_word_def later; ended_def Between [];
  match later with
  | [] -> ()
  | c :: r -> goes_on_def m c; goes_on_def Between c; Text_spec.is_digit_def c; ended_def Between (match begins c with Some n -> tokens_from n r | None -> sign_in c :: tokens_from Between r)
let (number_read @ total) (v : Bigint.t) (later : {t : text | not (starts_word t)}) : {u : unit | tokens_from Between (Text_spec.written v later) === Number v :: tokens_from Between later} =
  let t = Text_spec.written v later in Text_spec.written_def v later;
  if Bigint.equal v 0Z then begin
    Text_spec.digits_def 0Z later; digit_is 0Z; tokens_from_def Between t; goes_on_def Between 48; begins_def 48; is_blank_def 48; Text_spec.last_digit_def 0Z; number_ends Zero later; ended_def Zero (tokens_from Between later);
    ended_def Between (tokens_from Zero later)
  end else if Bigint.( < ) v 0Z then begin
    let w = Bigint.neg v in digits_read true w later; let r = Text_spec.digits w later in tokens_from_def Between t; goes_on_def Between 45; begins_def 45; is_blank_def 45; ended_def Between (tokens_from Minus r);
    number_ends (Digits (true, w)) later; ended_def (Digits (true, w)) (tokens_from Between later)
  end else begin digits_read false v later; number_ends (Digits (false, v)) later; ended_def (Digits (false, v)) (tokens_from Between later) end

(* {1 Signs, blanks and texts} *)

let (blank_read @ total) (c : {c : int | is_blank c}) (later : text) : {u : unit | tokens_from Between (c :: later) === tokens_from Between later && not (starts_word (c :: later))} =
  tokens_from_def Between (c :: later); goes_on_def Between c; begins_def c; is_blank_def c; ended_def Between (tokens_from Between later); starts_word_def (c :: later); Text_spec.is_digit_def c; is_letter_def c
let (sign_read @ total) (c : {c : int | is_sign (sign_in c)}) (later : text) : {u : unit | tokens_from Between (c :: later) === sign_in c :: tokens_from Between later && not (starts_word (c :: later))} =
  tokens_from_def Between (c :: later); goes_on_def Between c; begins_def c; is_blank_def c; is_sign_def (sign_in c); sign_in_def c; Text_spec.is_digit_def c; is_letter_def c; ended_def Between (sign_in c :: tokens_from Between later); starts_word_def (c :: later)
let (null_read @ total) (later : {t : text | not (starts_word t)}) : {u : unit | tokens_from Between (110 :: 117 :: 108 :: 108 :: later) === Null :: tokens_from Between later} =
  let l = Unquoted [ 108; 108; 117; 110 ] in number_ends l later; ended_def l (tokens_from Between later); is_letter_def 110; is_letter_def 117; is_letter_def 108; is_blank_def 110; Text_spec.is_digit_def 110;
  tokens_from_def Between (110 :: 117 :: 108 :: 108 :: later); goes_on_def Between 110; begins_def 110; ended_def Between (tokens_from (Unquoted [ 110 ]) (117 :: 108 :: 108 :: later));
  tokens_from_def (Unquoted [ 110 ]) (117 :: 108 :: 108 :: later); goes_on_def (Unquoted [ 110 ]) 117; tokens_from_def (Unquoted [ 117; 110 ]) (108 :: 108 :: later); goes_on_def (Unquoted [ 117; 110 ]) 108;
  tokens_from_def (Unquoted [ 108; 117; 110 ]) (108 :: later); goes_on_def (Unquoted [ 108; 117; 110 ]) 108
let[@def] rec no_quote (w : text) : bool = match w with [] -> true | c :: r -> c <> 34 && no_quote r
let[@def] rec quoted (w : text) (later : text) : text = match w with [] -> 34 :: later | c :: r -> c :: quoted r later
let rec (inside_read @ total) (front : text) (w : {w : text | no_quote w}) (later : text) : {u : unit | tokens_from (Inside front) (quoted w later) === name_in (turned (turned w front) []) :: tokens_from Between later} =
  no_quote_def w; quoted_def w later; turned_def w front; tokens_from_def (Inside front) (quoted w later);
  match w with [] -> goes_on_def (Inside front) 34 | c :: r -> goes_on_def (Inside front) c; inside_read (c :: front) r later
let[@def] rec followed (w : text) (l : text) : text = match w with [] -> l | c :: r -> c :: followed r l
let rec (turned_twice @ total) (w : text) (front : text) (l : text) : {u : unit | turned (turned w front) l === turned front (followed w l)} =
  turned_def w front; followed_def w l; match w with [] -> () | c :: r -> turned_twice r (c :: front) l; turned_def (c :: front) (followed r l)
let rec (followed_by_none @ total) (w : text) : {u : unit | followed w [] === w} = followed_def w []; match w with [] -> () | _ :: r -> followed_by_none r
let (text_read @ total) (w : {w : text | no_quote w}) (later : text) : {u : unit | tokens_from Between (34 :: quoted w later) === name_in w :: tokens_from Between later && not (starts_word (34 :: quoted w later))} =
  let t = 34 :: quoted w later in tokens_from_def Between t; goes_on_def Between 34; begins_def 34; is_blank_def 34; Text_spec.is_digit_def 34; is_letter_def 34; starts_word_def t; ended_def Between (tokens_from (Inside []) (quoted w later));
  inside_read [] w later; turned_twice w [] []; followed_by_none w; turned_def [] w

(* {1 A line of tokens with blanks of any kind between them} *)

let[@def] rec all_blank (w : text) : bool = match w with [] -> true | c :: r -> is_blank c && all_blank r
(* The characters of a name, as they stand between its quotes. *)
let[@def] name_text (n : name) : text =
  match n with
  | Question -> [ 113; 117; 101; 115; 116; 105; 111; 110 ] | Gaps -> [ 103; 97; 112; 115 ] | Cells -> [ 99; 101; 108; 108; 115 ] | Low -> [ 108; 111; 119 ] | Reach -> [ 114; 101; 97; 99; 104 ] | Size -> [ 115; 105; 122; 101 ]
  | Tie -> [ 116; 105; 101 ] | Mean -> [ 109; 101; 97; 110 ] | Column -> [ 99; 111; 108; 117; 109; 110 ] | Row -> [ 114; 111; 119 ] | Scale_a -> [ 97 ] | Scale_b -> [ 98 ] | Values -> [ 118; 97; 108; 117; 101; 115 ]
  | Marks -> [ 109; 97; 114; 107; 115 ] | Refused -> [ 114; 101; 102; 117; 115; 101; 100 ]
  | Refusal w ->
    if Bigint.equal w 11Z then [ 83; 105; 122; 101 ] else if Bigint.equal w 12Z then [ 82; 101; 97; 99; 104 ] else if Bigint.equal w 13Z then [ 76; 111; 119 ] else if Bigint.equal w 14Z then [ 86; 97; 108; 117; 101 ] else [ 83; 99; 97; 108; 101 ]
let[@def] is_name (n : name) : bool = match n with Refusal w -> Bigint.( <= ) 11Z w && Bigint.( <= ) w 15Z | _ -> true
let (name_is @ total) (n : {n : name | is_name n}) : {u : unit | name_in (name_text n) === Name n && no_quote (name_text n)} =
  let w = name_text n in name_text_def n; is_name_def n; name_in_def w; no_quote_def w;
  match w with [] -> () | _ :: w -> no_quote_def w; (match w with [] -> () | _ :: w -> no_quote_def w; (match w with [] -> () | _ :: w -> no_quote_def w; (match w with [] -> () | _ :: w -> no_quote_def w; (match w with [] -> () | _ :: w -> no_quote_def w;
    (match w with [] -> () | _ :: w -> no_quote_def w; (match w with [] -> () | _ :: w -> no_quote_def w; (match w with [] -> () | _ :: w -> no_quote_def w)))))))
let[@def] token_text (k : token) (later : text) : text =
  match k with
  | Brace -> 123 :: later | Brace_end -> 125 :: later | Bracket -> 91 :: later | Bracket_end -> 93 :: later | Comma -> 44 :: later | Colon -> 58 :: later
  | Null -> 110 :: 117 :: 108 :: 108 :: later | Number v -> Text_spec.written v later | Name n -> 34 :: quoted (name_text n) later | Bad -> 0 :: later
(* A token with the blanks in front of it. *)
type spaced = { gap : text; token : token }
let[@def] rec spaced_text (l : spaced list) (ending : text) : text = match l with [] -> ending | k :: r -> followed k.gap (token_text k.token (spaced_text r ending))
let[@def] rec only_tokens (l : spaced list) : token list = match l with [] -> [] | k :: r -> k.token :: only_tokens r
(* No token is [Bad], the gaps are blank, and a number or null is not followed at once by another one. *)
let[@def] is_word (k : token) : bool = match k with Number _ | Null -> true | _ -> false
let[@def] rec are_apart (l : spaced list) : bool =
  match l with
  | [] -> true
  | k :: r -> (match k.token with Bad -> false | Name n -> is_name n | _ -> true) && all_blank k.gap && (match r with [] -> true | n :: _ -> not (is_word k.token && is_word n.token && (match n.gap with [] -> true | _ -> false))) && are_apart r
let rec (gap_read @ total) (gap : {g : text | all_blank g}) (later : text) : {u : unit | tokens_from Between (followed gap later) === tokens_from Between later && (match gap with [] -> true | _ -> not (starts_word (followed gap later)))} =
  all_blank_def gap; followed_def gap later; match gap with [] -> () | c :: r -> gap_read r later; blank_read c (followed r later)
let (token_read @ total) (k : {k : token | match k with Bad -> false | Name n -> is_name n | _ -> true}) (later : {t : text | not (is_word k && starts_word t)}) : {u : unit | tokens_from Between (token_text k later) === k :: tokens_from Between later && (is_word k || not (starts_word (token_text k later)))} =
  token_text_def k later; is_word_def k; is_sign_def k; sign_in_def 123; sign_in_def 125; sign_in_def 91; sign_in_def 93; sign_in_def 44; sign_in_def 58;
  match k with
  | Brace -> sign_read 123 later | Brace_end -> sign_read 125 later | Bracket -> sign_read 91 later | Bracket_end -> sign_read 93 later | Comma -> sign_read 44 later | Colon -> sign_read 58 later
  | Null -> null_read later | Number v -> number_read v later | Name n -> name_is n; text_read (name_text n) later | Bad -> ()
let rec (spaced_read @ total) (l : {l : spaced list | are_apart l}) (ending : {e : text | all_blank e}) : {u : unit | tokens_from Between (spaced_text l ending) === only_tokens l && (match l with [] -> not (starts_word ending) | k :: _ -> (is_word k.token && (match k.gap with [] -> true | _ -> false)) || not (starts_word (spaced_text l ending)))} =
  are_apart_def l; spaced_text_def l ending; only_tokens_def l;
  match l with
  | [] -> gap_read ending []; followed_by_none ending; tokens_from_def Between []; ended_def Between []; starts_word_def ending; starts_word_def []
  | k :: r -> spaced_read r ending; let t = spaced_text r ending in is_word_def k.token; spaced_text_def r ending; (match r with [] -> () | n :: _ -> (match n.gap with [] -> () | _ :: _ -> ())); token_read k.token t; gap_read k.gap (token_text k.token t); followed_def [] (token_text k.token t)
