(* Section 7: the definition is right by the second statement, which allows one answer only. *)
open Bigint
open Letters_spec
open Yield_spec
module P = Yield_plain

let rec (same_is @ total) (a : letters) (b : letters) : {u : unit | same a b === (a === b)} = same_def a b; match a, b with _ :: a, _ :: b -> same_is a b | _ -> ()

(* {1 Blanks at both ends} *)

(* The last letter is no blank. *)
let[@def] rec closed (w : letters) : bool = match w with [] -> true | c :: rest -> (match rest with [] -> c <> 32Z | _ -> closed rest)
let[@def] begins_blank (w : letters) : bool = match w with [] -> false | c :: _ -> c = 32Z
let[@def] stands (w : letters) (l : letters) : bool = match P.behind w l with Gone -> false | Text rest -> P.only_blanks rest
let rec (back_is @ total) (w : {w : letters | closed w}) (l : letters) : {u : unit | stands w l === (without_back l === w)} =
  closed_def w; stands_def w l; P.behind_def w l; without_back_def l; P.only_blanks_def l;
  match l with
  | [] -> ()
  | c :: more ->
    is_blank_def c;
    (match w with
     | [] -> back_is [] more; stands_def [] more; P.behind_def [] more
     | _ :: w -> closed_def w; back_is w more; stands_def w more)
let[@def] rec somewhere (w : letters) (l : letters) : bool = stands w l || (match l with [] -> false | c :: rest -> c = 32Z && somewhere w rest)
let rec (trim_is @ total) (w : {w : letters | closed w && not (begins_blank w)}) (l : letters) : {u : unit | somewhere w l === (without_back (without_front l) === w)} =
  begins_blank_def w; somewhere_def w l; without_front_def l; back_is w l;
  match l with
  | [] -> ()
  | c :: rest -> is_blank_def c; trim_is w rest; stands_def w l; P.behind_def w l; P.only_blanks_def l; stands_def w rest; P.behind_def w rest; somewhere_def w rest; back_is w (without_front l)

(* {1 A text that is spelled} *)

let[@def transparent] joined (w : letters) (onto : letters) : letters =
  match w with
  | [] -> onto
  | [ a ] -> a :: onto
  | [ a; b ] -> a :: b :: onto
  | [ a; b; c ] -> a :: b :: c :: onto
  | [ a; b; c; d ] -> a :: b :: c :: d :: onto
  | [ a; b; c; d; e; f; g; h ] -> a :: b :: c :: d :: e :: f :: g :: h :: onto
  | _ -> onto
let[@def] rec append (a : letters) (b : letters) : letters = match a with [] -> b | c :: rest -> c :: append rest b
let rec (append_behind @ total) (a : letters) (b : letters) (l : letters) : {u : unit | P.behind (append a b) l === (match P.behind a l with Gone -> Gone | Text l -> P.behind b l)} =
  append_def a b; P.behind_def a l; P.behind_def (append a b) l; match a, l with _ :: a, _ :: l -> append_behind a b l | _ -> ()
let[@def] rec flat (s : P.sign list) : letters = match s with [] -> [] | g :: rest -> append (P.spelled g) (flat rest)
let rec (flat_is @ total) (s : P.sign list) (l : letters) : {u : unit | P.behind (flat s) l === P.behind_all s l} =
  flat_def s; P.behind_all_def s l; P.behind_def [] l;
  match s with [] -> () | g :: rest -> append_behind (P.spelled g) (flat rest) l; (match P.behind (P.spelled g) l with Gone -> () | Text l -> flat_is rest l)
let rec (reads_is @ total) (s : P.sign list) (l : letters) : {u : unit | P.reads s l === somewhere (flat s) l} =
  P.reads_def s l; somewhere_def (flat s) l; stands_def (flat s) l; flat_is s l; match l with [] -> () | _ :: rest -> reads_is s rest

(* A sign has at most eight letters. *)
let (joined_is @ total) (g : P.sign) (onto : letters) : {u : unit | append (P.spelled g) onto === joined (P.spelled g) onto} =
  P.spelled_def g; let go (w : letters) : {r : letters | (match w with [] -> append w onto === onto && r === [] | c :: rest -> append w onto === c :: append rest onto && r === rest)} = append_def w onto; (match w with [] -> [] | _ :: rest -> rest) in
  let w = go (P.spelled g) in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let _ = go w in ()
(* The letters of a text of at most ten signs. *)
let[@def transparent] out (s : P.sign list) : letters = (match s with [] -> [] | g10 :: s10 -> joined (P.spelled g10) (match s10 with [] -> [] | g9 :: s9 -> joined (P.spelled g9) (match s9 with [] -> [] | g8 :: s8 -> joined (P.spelled g8) (match s8 with [] -> [] | g7 :: s7 -> joined (P.spelled g7) (match s7 with [] -> [] | g6 :: s6 -> joined (P.spelled g6) (match s6 with [] -> [] | g5 :: s5 -> joined (P.spelled g5) (match s5 with [] -> [] | g4 :: s4 -> joined (P.spelled g4) (match s4 with [] -> [] | g3 :: s3 -> joined (P.spelled g3) (match s3 with [] -> [] | g2 :: s2 -> joined (P.spelled g2) (match s2 with [] -> [] | g1 :: s1 -> joined (P.spelled g1) []))))))))))
let[@def transparent] at_most_ten (s : P.sign list) : bool = match s with [] | [_] | [_; _] | [_; _; _] | [_; _; _; _] | [_; _; _; _; _] | [_; _; _; _; _; _] | [_; _; _; _; _; _; _] | [_; _; _; _; _; _; _; _] | [_; _; _; _; _; _; _; _; _] | [_; _; _; _; _; _; _; _; _; _] -> true | _ -> false
let (out_is @ total) (s : {s : P.sign list | at_most_ten s}) : {u : unit | flat s === out s} =
  let go (s : P.sign list) : {r : P.sign list | (match s with [] -> flat s === [] && r === [] | g :: rest -> flat s === joined (P.spelled g) (flat rest) && r === rest)} =
    flat_def s; (match s with [] -> [] | g :: rest -> joined_is g (flat rest); rest) in
  let s = go s in let s = go s in let s = go s in let s = go s in let s = go s in let s = go s in let s = go s in let s = go s in let s = go s in let s = go s in let _ = go s in ()

(* {1 The two tables} *)

let[@def transparent] ends_well (w : letters) : bool = match w with [] -> true | [c] | [_; c] | [_; _; c] | [_; _; _; c] | [_; _; _; _; c] | [_; _; _; _; _; c] | [_; _; _; _; _; _; c] | [_; _; _; _; _; _; _; c] | [_; _; _; _; _; _; _; _; c] | [_; _; _; _; _; _; _; _; _; c] | [_; _; _; _; _; _; _; _; _; _; c] | [_; _; _; _; _; _; _; _; _; _; _; c] -> c <> 32Z | _ -> false
let (closed_is @ total) (w : {w : letters | ends_well w}) : {u : unit | closed w} =
  let go (w : letters) : {r : letters | (match w with [] -> closed w | [ c ] -> closed w === (c <> 32Z) && r === [] | _ :: rest -> closed w === closed rest && r === rest)} = closed_def w; (match w with [] -> [] | _ :: rest -> rest) in
  let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let w = go w in let _ = go w in ()
(* A row is spelled in at most ten signs and twelve letters, and no blank is at an end. *)
let[@def transparent] is_row (e : P.entry) : bool = at_most_ten e.P.text && (let w = out e.P.text in ends_well w && (match w with [] -> true | c :: _ -> c <> 32Z))
let (fits_is @ total) (e : {e : P.entry | is_row e}) (w : words) : {u : unit | P.fits e w === (trimmed w === out e.P.text)} =
  let l = letters_of w in letters_of_def w; P.fits_def e w; trimmed_def w; out_is e.P.text; reads_is e.P.text l; closed_is (out e.P.text); begins_blank_def (out e.P.text); trim_is (out e.P.text) l

let[@def transparent] numbers_of (y : yields) (e : P.entry) : bool =
  match y with Nothing -> e.P.low = -1Z && e.P.high = -1Z | One v -> e.P.low = v && e.P.high = v | Two (low, high) -> e.P.low = low && e.P.high = high
let[@def transparent] is_pair (r : row) (e : P.entry) : bool @ ghost = ghost_ (is_row e && r.words === out e.P.text && numbers_of r.yield_ e && (match r.yield_ with Two (a, b) -> (a + b) mod 2Z = 0Z | _ -> true))
(* The two tables have the same rows in the same order. *)
let[@def] rec alike (l : row list) (m : P.entry list) : bool @ ghost = ghost_ (match l, m with [], [] -> true | r :: l, e :: m -> is_pair r e && alike l m | _ -> false)
let rec (one_text @ total) (take : take) (w : words) (v : t) (l : row list) (m : {m : P.entry list | alike l m}) :
    {u : unit | match look_up l (trimmed w) with
      | Unknown -> P.fits_none m w && not (P.some_says take m w v)
      | Known y -> not (P.fits_none m w) && P.some_says take m w v === (v = figure take y)} =
  alike_def l m; look_up_def l (trimmed w); P.fits_none_def m w; P.some_says_def take m w v;
  match l, m with
  | r :: l, e :: m -> ghost_ (fits_is e w); same_is r.words (trimmed w); P.is_yield_def take e v; figure_def take r.yield_; one_text take w v l m
  | _ -> ()

let (without_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (without l) (P.without m)} = ghost_ (
  without_def l; P.without_def m; P.spelled_def P.Blank; P.spelled_def P.Explored; P.spelled_def P.Minus; P.spelled_def P.Not;
  let l0 = without l in let m0 = P.without m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; ())
let (up_to_1_5_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (up_to_1_5 l) (P.up_to_1_5 m)} = ghost_ (
  up_to_1_5_def l; P.up_to_1_5_def m; P.spelled_def P.Blank; P.spelled_def P.Percent; P.spelled_def P.Point; P.spelled_def P.To; P.spelled_def P.Up; P.spelled_def P.Upto; P.spelled_def (P.Digit 1Z); P.spelled_def (P.Digit 2Z); P.spelled_def (P.Digit 5Z);
  let l0 = up_to_1_5 l in let m0 = P.up_to_1_5 m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; let l3 = (match l2 with [] -> [] | _ :: l -> l) in let m3 = (match m2 with [] -> [] | _ :: m -> m) in
  alike_def l3 m3; ())
let (up_to_3_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (up_to_3 l) (P.up_to_3 m)} = ghost_ (
  up_to_3_def l; P.up_to_3_def m; P.spelled_def P.Blank; P.spelled_def P.Percent; P.spelled_def P.Point; P.spelled_def P.Upto; P.spelled_def (P.Digit 2Z); P.spelled_def (P.Digit 3Z); P.spelled_def (P.Digit 5Z);
  let l0 = up_to_3 l in let m0 = P.up_to_3 m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; let l3 = (match l2 with [] -> [] | _ :: l -> l) in let m3 = (match m2 with [] -> [] | _ :: m -> m) in
  alike_def l3 m3; ())
let (up_to_5_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (up_to_5 l) (P.up_to_5 m)} = ghost_ (
  up_to_5_def l; P.up_to_5_def m; P.spelled_def P.Blank; P.spelled_def P.Minus; P.spelled_def P.Percent; P.spelled_def P.Point; P.spelled_def P.Upto; P.spelled_def (P.Digit 2Z); P.spelled_def (P.Digit 3Z); P.spelled_def (P.Digit 4Z); P.spelled_def (P.Digit 5Z);
  let l0 = up_to_5 l in let m0 = P.up_to_5 m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; let l3 = (match l2 with [] -> [] | _ :: l -> l) in let m3 = (match m2 with [] -> [] | _ :: m -> m) in
  alike_def l3 m3; let l4 = (match l3 with [] -> [] | _ :: l -> l) in let m4 = (match m3 with [] -> [] | _ :: m -> m) in
  alike_def l4 m4; ())
let (up_to_15_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (up_to_15 l) (P.up_to_15 m)} = ghost_ (
  up_to_15_def l; P.up_to_15_def m; P.spelled_def P.Blank; P.spelled_def P.Percent; P.spelled_def P.Point; P.spelled_def P.Upto; P.spelled_def (P.Digit 0Z); P.spelled_def (P.Digit 1Z); P.spelled_def (P.Digit 5Z); P.spelled_def (P.Digit 6Z); P.spelled_def (P.Digit 8Z); P.spelled_def (P.Digit 9Z);
  let l0 = up_to_15 l in let m0 = P.up_to_15 m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; let l3 = (match l2 with [] -> [] | _ :: l -> l) in let m3 = (match m2 with [] -> [] | _ :: m -> m) in
  alike_def l3 m3; let l4 = (match l3 with [] -> [] | _ :: l -> l) in let m4 = (match m3 with [] -> [] | _ :: m -> m) in
  alike_def l4 m4; ())
let (from_1_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (from_1 l) (P.from_1 m)} = ghost_ (
  from_1_def l; P.from_1_def m; P.spelled_def P.Minus; P.spelled_def P.Percent; P.spelled_def P.Point; P.spelled_def (P.Digit 1Z); P.spelled_def (P.Digit 2Z); P.spelled_def (P.Digit 3Z); P.spelled_def (P.Digit 5Z);
  let l0 = from_1 l in let m0 = P.from_1 m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; let l3 = (match l2 with [] -> [] | _ :: l -> l) in let m3 = (match m2 with [] -> [] | _ :: m -> m) in
  alike_def l3 m3; let l4 = (match l3 with [] -> [] | _ :: l -> l) in let m4 = (match m3 with [] -> [] | _ :: m -> m) in
  alike_def l4 m4; ())
let (from_6_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (from_6 l) (P.from_6 m)} = ghost_ (
  from_6_def l; P.from_6_def m; P.spelled_def P.Blank; P.spelled_def P.Minus; P.spelled_def P.Percent; P.spelled_def (P.Digit 0Z); P.spelled_def (P.Digit 1Z); P.spelled_def (P.Digit 2Z); P.spelled_def (P.Digit 5Z); P.spelled_def (P.Digit 6Z); P.spelled_def (P.Digit 8Z);
  let l0 = from_6 l in let m0 = P.from_6 m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; let l3 = (match l2 with [] -> [] | _ :: l -> l) in let m3 = (match m2 with [] -> [] | _ :: m -> m) in
  alike_def l3 m3; let l4 = (match l3 with [] -> [] | _ :: l -> l) in let m4 = (match m3 with [] -> [] | _ :: m -> m) in
  alike_def l4 m4; ())
let (from_8_alike @ total) (l : row list) (m : {m : P.entry list | alike l m}) : {u : unit | alike (from_8 l) (P.from_8 m)} = ghost_ (
  from_8_def l; P.from_8_def m; P.spelled_def P.Blank; P.spelled_def P.Minus; P.spelled_def P.Percent; P.spelled_def (P.Digit 0Z); P.spelled_def (P.Digit 1Z); P.spelled_def (P.Digit 2Z); P.spelled_def (P.Digit 5Z); P.spelled_def (P.Digit 6Z); P.spelled_def (P.Digit 8Z);
  let l0 = from_8 l in let m0 = P.from_8 m in
  alike_def l0 m0; let l1 = (match l0 with [] -> [] | _ :: l -> l) in let m1 = (match m0 with [] -> [] | _ :: m -> m) in
  alike_def l1 m1; let l2 = (match l1 with [] -> [] | _ :: l -> l) in let m2 = (match m1 with [] -> [] | _ :: m -> m) in
  alike_def l2 m2; let l3 = (match l2 with [] -> [] | _ :: l -> l) in let m3 = (match m2 with [] -> [] | _ :: m -> m) in
  alike_def l3 m3; let l4 = (match l3 with [] -> [] | _ :: l -> l) in let m4 = (match m3 with [] -> [] | _ :: m -> m) in
  alike_def l4 m4; let l5 = (match l4 with [] -> [] | _ :: l -> l) in let m5 = (match m4 with [] -> [] | _ :: m -> m) in
  alike_def l5 m5; ())
let (tables_alike @ total) (u : unit) : {u : unit | alike (table ()) (P.entries ())} = ghost_ (
  table_def (); P.entries_def (); alike_def [] [];
  let l = [] in let m = [] in
  from_8_alike l m; let l = from_8 l in let m = P.from_8 m in
  from_6_alike l m; let l = from_6 l in let m = P.from_6 m in
  from_1_alike l m; let l = from_1 l in let m = P.from_1 m in
  up_to_15_alike l m; let l = up_to_15 l in let m = P.up_to_15 m in
  up_to_5_alike l m; let l = up_to_5 l in let m = P.up_to_5 m in
  up_to_3_alike l m; let l = up_to_3 l in let m = P.up_to_3 m in
  up_to_1_5_alike l m; let l = up_to_1_5 l in let m = P.up_to_1_5 m in
  without_alike l m;
  ())

(* {1 The answer and the refusals} *)

let rec (known_after @ total) (l : words list) (k : {k : t | 1Z <= k}) : {u : unit | let v = first_unknown l k in v = 0Z || k <= v} =
  first_unknown_def l k; match l with [] -> () | _ :: rest -> known_after rest (k + 1Z)
let rec (figures_right @ total) (take : take) (l : words list) (k : {k : t | 1Z <= k && first_unknown l k = 0Z}) : {u : unit | P.yields_right take l (figures take l)} =
  first_unknown_def l k; figures_def take l; P.yields_right_def take l (figures take l);
  match l with
  | [] -> ()
  | w :: rest ->
    let v = (match look_up (table ()) (trimmed w) with Unknown -> -1Z | Known y -> figure take y) in
    ghost_ (tables_alike ()); one_text take w v (table ()) (P.entries ()); figures_right take rest (k + 1Z)
let rec (unknown_is @ total) (l : words list) (k : {k : t | 1Z <= k}) (place : t) :
    {u : unit | P.none_unknown l === (first_unknown l k = 0Z) && (1Z > place || P.is_first_unknown l place === (first_unknown l k = place + k - 1Z))} =
  first_unknown_def l k; P.none_unknown_def l; P.is_first_unknown_def l place;
  match l with
  | [] -> ()
  | w :: rest -> ghost_ (tables_alike ()); one_text Top w 0Z (table ()) (P.entries ()); unknown_is rest (k + 1Z) (place - 1Z); known_after rest (k + 1Z)
let rec (long_is @ total) (l : letters) (left : t) : {u : unit | P.is_long l left === (left < length l) && 0Z <= length l} = P.is_long_def l left; length_def l; match l with [] -> () | _ :: rest -> long_is rest (left - 1Z)
let (short_is @ total) (w : words) : {u : unit | is_short w === not (P.too_long w)} = is_short_def w; letters_of_def w; P.too_long_def w; length_def []; match w with Gone -> () | Text l -> long_is l 10_000Z
let rec (shorts_are @ total) (l : words list) : {u : unit | all_short l === not (P.some_long l)} = all_short_def l; P.some_long_def l; match l with [] -> () | w :: rest -> short_is w; shorts_are rest
let rec (many_is @ total) (l : words list) (left : t) : {u : unit | P.many_texts l left === (left < how_many l) && 0Z <= how_many l} = P.many_texts_def l left; how_many_def l; match l with [] -> () | _ :: rest -> many_is rest (left - 1Z)
let (too_long_is @ total) (l : words list) : {u : unit | P.is_too_long l === (1_000_000Z < how_many l || not (all_short l))} = P.is_too_long_def l; many_is l 1_000_000Z; shorts_are l

(* {1 One answer} *)

let rec (one_yield @ total) (take : take) (l : P.entry list) (w : words) (v : {v : t | P.some_says take l w v}) (u : {v : t | P.some_says take l w v}) : {x : unit | v = u} =
  P.some_says_def take l w v; P.some_says_def take l w u; match l with [] -> () | e :: rest -> P.is_yield_def take e v; P.is_yield_def take e u; if P.fits e w then () else one_yield take rest w v u
let rec (one_answer @ total) (take : take) (l : words list) (a : {a : t list | P.yields_right take l a}) (b : {b : t list | P.yields_right take l b}) : {u : unit | a === b} =
  P.yields_right_def take l a; P.yields_right_def take l b; match l, a, b with w :: l, v :: a, u :: b -> one_yield take (P.entries ()) w v u; one_answer take l a b | _ -> ()
let rec (one_place @ total) (l : words list) (p : {p : t | P.is_first_unknown l p && 1Z <= p}) (q : {q : t | P.is_first_unknown l q && 1Z <= q}) : {u : unit | p = q && not (P.none_unknown l)} =
  P.is_first_unknown_def l p; P.is_first_unknown_def l q; P.none_unknown_def l; match l with [] -> () | _ :: rest -> if p = 1Z || q = 1Z then () else one_place rest (p - 1Z) (q - 1Z)
