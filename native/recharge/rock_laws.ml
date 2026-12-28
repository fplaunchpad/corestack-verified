(* Section 4: the definition is right by the second statement, which allows one answer only. *)
open Bigint
open Letters_spec
open Rock_spec
module P = Rock_plain
let (same_is @ total) (a : letters) (b : letters) : {u : unit | same a b === (a === b)} = Yield_laws.same_is a b

(* {1 A word at a place and as a piece} *)

(* The first piece, and the others. *)
let[@def] run (l : letters) : letters = match pieces l with [] -> [] | w :: _ -> w
let[@def] later (l : letters) : letters list = match pieces l with [] -> [] | _ :: more -> more
let (gap_is @ total) (c : t) : {u : unit | P.is_gap c === cuts c} = P.is_gap_def c; cuts_def c
let rec (pieces_are @ total) (l : letters) :
    {u : unit | pieces l === run l :: later l && P.over l === (run l === []) && (match l with [] -> run l === [] && later l === [] | c :: rest -> if P.is_gap c then run l === [] && later l === pieces rest else run l === small c :: run rest && later l === later rest)} =
  pieces_def l; run_def l; later_def l; P.over_def l; match l with [] -> () | c :: rest -> gap_is c; pieces_are rest; run_def rest; later_def rest
let (letter_is @ total) (c : t) (d : t) : {u : unit | P.same_letter c d === (small c = small d)} = P.same_letter_def c d; small_def c; small_def d
let rec (word_is @ total) (a : letters) (b : letters) : {u : unit | P.same_word a b === (run a === run b)} =
  P.same_word_def a b; P.over_def a; P.over_def b; pieces_are a; pieces_are b; match a, b with c :: a', d :: b' -> letter_is c d; word_is a' b' | _ -> ()
let rec (words_are @ total) (a : letters) (b : letters) (fresh : bool) : {u : unit | P.over a || P.has_word a b fresh === is_among (run a) (if fresh then pieces b else later b)} =
  P.has_word_def a b fresh; pieces_are a; pieces_are b; word_is a b; is_among_def (run a) (pieces b); is_among_def (run a) []; same_is (run a) (run b);
  match b with [] -> () | d :: rest -> words_are a rest (P.is_gap d)
let rec (along_is @ total) (a : letters) (b : letters) : {u : unit | P.along a b === begins (run a) (all_small b)} =
  P.along_def a b; pieces_are a; begins_def (run a) (all_small b); all_small_def b; match a, b with c :: a, d :: b -> letter_is c d; along_is a b | _ -> ()
let rec (part_is @ total) (a : letters) (b : letters) : {u : unit | P.has_part a b === stands_in (run a) (all_small b)} =
  P.has_part_def a b; along_is a b; stands_in_def (run a) (all_small b); all_small_def b; match b with [] -> () | _ :: rest -> part_is a rest
let (short_word @ total) (w : {w : letters | match w with [ a; b ] -> small a = a && small b = b && not (P.is_gap a || P.is_gap b) | [ a; b; c ] -> small a = a && small b = b && small c = c && not (P.is_gap a || P.is_gap b || P.is_gap c)
      | [ a; b; c; d ] -> small a = a && small b = b && small c = c && small d = d && not (P.is_gap a || P.is_gap b || P.is_gap c || P.is_gap d) | _ -> false}) : {u : unit | run w === w} =
  pieces_are []; pieces_are w; match w with [] -> () | _ :: w -> pieces_are w; (match w with [] -> () | _ :: w -> pieces_are w; (match w with [] -> () | _ :: w -> pieces_are w))
let (little_is @ total) (a : letters) : {u : unit | P.is_little a === is_among (run a) (little_words ())} =
  let r = run a in P.is_little_def a; little_words_def ();
  let c (v : t) : {u : unit | small v = (if 65Z <= v && v <= 90Z then v + 32Z else v) && P.is_gap v === cuts v} = small_def v; gap_is v in let g (v : t) : {u : unit | cuts v === (v = 32Z || v = 44Z || v = 47Z || v = 92Z || v = 40Z || v = 41Z || v = 38Z || v = 42Z || v = 45Z)} = cuts_def v in
  c 97Z; c 110Z; c 100Z; c 105Z; c 111Z; c 102Z; c 114Z; c 116Z; c 119Z; c 104Z; g 97Z; g 110Z; g 100Z; g 105Z; g 111Z; g 102Z; g 114Z; g 116Z; g 119Z; g 104Z;
  let one (w : {w : letters | run w === w}) (more : letters list) : {u : unit | is_among r (w :: more) === (P.same_word a w || is_among r more)} = is_among_def r (w :: more); same_is r w; word_is a w in
  let w1 = [ 97Z; 110Z; 100Z ] in let w2 = [ 105Z; 110Z ] in let w3 = [ 111Z; 102Z ] in let w4 = [ 111Z; 114Z ] in let w5 = [ 116Z; 111Z ] in let w6 = [ 119Z; 105Z; 116Z; 104Z ] in
  short_word w1; short_word w2; short_word w3; short_word w4; short_word w5; short_word w6;
  one w6 []; one w5 [ w6 ]; one w4 [ w5; w6 ]; one w3 [ w4; w5; w6 ]; one w2 [ w3; w4; w5; w6 ]; one w1 [ w2; w3; w4; w5; w6 ]; is_among_def r []

(* {1 Hits} *)

let rec (tally_is @ total) (k : choices) (l : letters) (fresh : bool) (b : letters) : {u : unit | P.tally k l fresh b = found k.how (kept k (if fresh then pieces l else later l)) b && 0Z <= P.tally k l fresh b} =
  P.tally_def k l fresh b; pieces_are l; kept_def k []; found_def k.how [] b;
  match l with
  | [] -> kept_def k (pieces l); empty_def (run l)
  | c :: rest ->
    tally_is k rest (P.is_gap c) b; pieces_are rest;
    let w = run l in let more = later l in
    kept_def k (w :: more); empty_def w; found_def k.how (w :: kept k more) b; is_found_def k.how w b;
    if P.is_gap c then () else begin P.over_def l; P.counts_def k l b; little_is l; words_are l rest false; words_are l b true; part_is l b end
let (shared_is @ total) (k : choices) (w : words) (v : words) : {u : unit | P.shared k w v = hits k.how (words_of k w) v && 0Z <= P.shared k w v} =
  P.shared_def k w v; words_of_def k w; hits_def k.how (words_of k w) v; match w, v with Text l, Text b -> tally_is k l true b | Gone, Text b -> found_def k.how [] b | _ -> ()

(* {1 The best aquifer} *)

let[@def transparent] texts_of (g : words) (n : words) (a : words) : P.texts = { P.of_group = g; of_name = n; of_age = a }
let[@def] rock_of (k : choices) (r : P.texts) : rock = { of_how = k.how; groups = words_of k r.P.of_group; names = words_of k r.P.of_name; ages = words_of k r.P.of_age }
let rec (allowed_is @ total) (may : t list) (n : t) : {u : unit | P.allowed may n === is_in n may} = P.allowed_def may n; is_in_def n may; match may with [] -> () | _ :: rest -> allowed_is rest n
let (points_are @ total) (k : choices) (r : P.texts) (may : t list) (n : t) (a : aquifer) : {u : unit | P.points k r may n a = score (rock_of k r) may n a && 0Z <= P.points k r may n a} =
  let q = rock_of k r in rock_of_def k r; P.points_def k r may n a; score_def q may n a; fit_def q a; P.match__def k r a; allowed_is may n;
  shared_is k r.P.of_group a.principal; shared_is k r.P.of_group a.major; shared_is k r.P.of_name a.principal; shared_is k r.P.of_name a.major; shared_is k r.P.of_age a.age
let (class_is @ total) (f : t) (c : t) : {u : unit | P.is_class f c === (c = class_of f)} = P.is_class_def f c; class_of_def f

(* The number that is chosen is one of the list, or 0 when no aquifer is left. *)
let rec (place_of @ total) (q : rock) (may : t list) (l : aquifer list) (i : t) : {u : unit | let c = choose q may l i in 0Z <= c.best && (if c.best = 0Z then c.number = 0Z && c.cls = -1Z else i <= c.number && P.reaches l (c.number - i + 1Z))} =
  let c = choose q may l i in choose_def q may l i; P.reaches_def l (c.number - i + 1Z); match l with [] -> () | _ :: rest -> place_of q may rest (i + 1Z)
let rec (chosen_right @ total) (k : choices) (r : P.texts) (may : t list) (l : aquifer list) (i : {i : t | 1Z <= i}) (n : t) (best : t) (cls : t)
    (u : {u : unit | let c = choose (rock_of k r) may l i in (n = c.number && best = c.best && cls = c.cls) || (n < i && c.best <= best) }) :
    {u : unit | P.none_better k r may l i n best cls} =
  let q = rock_of k r in choose_def q may l i; P.none_better_def k r may l i n best cls;
  match l with
  | [] -> ()
  | a :: rest -> points_are k r may i a; class_is a.factor cls; place_of q may rest (i + 1Z); chosen_right k r may rest (i + 1Z) n best cls ()
let rec (another_is @ total) (k : choices) (r : P.texts) (may : t list) (l : aquifer list) (i : t) (c : chosen) : {u : unit | is_open (rock_of k r) may l i c === (0Z < c.best && P.another k r may l i c.best c.cls)} =
  is_open_def (rock_of k r) may l i c; P.another_def k r may l i c.best c.cls;
  match l with [] -> () | a :: rest -> points_are k r may i a; class_is a.factor c.cls; another_is k r may rest (i + 1Z) c
let (rock_told @ total) (k : choices) (r : P.texts) (may : t list) (l : aquifer list) : {u : unit | P.rock_right k r may l (rock_figures (rock_of k r) may l)} =
  let q = rock_of k r in let c = choose q may l 1Z in
  rock_figures_def q may l; P.rock_right_def k r may l (rock_figures q may l); place_of q may l 1Z; chosen_right k r may l 1Z c.number c.best c.cls (); another_is k r may l 1Z c

(* {1 Refusals} *)

let rec (out_is @ total) (low : t) (high : t) (l : t list) : {u : unit | P.some_out low high l === not (all_between low high l)} = P.some_out_def low high l; all_between_def low high l; match l with [] -> () | _ :: rest -> out_is low high rest
let rec (factors_are @ total) (l : aquifer list) : {u : unit | P.some_factor l === not (factors_right l)} = P.some_factor_def l; factors_right_def l; match l with [] -> () | _ :: rest -> factors_are rest
let (three_are @ total) (a : words) (b : words) (c : words) : {u : unit | Yield_plain.some_long [ a; b; c ] === not (is_short a && is_short b && is_short c)} =
  Yield_laws.short_is a; Yield_laws.short_is b; Yield_laws.short_is c; Yield_plain.some_long_def [ a; b; c ]; Yield_plain.some_long_def [ b; c ]; Yield_plain.some_long_def [ c ]; Yield_plain.some_long_def []
let rec (texts_are @ total) (l : aquifer list) : {u : unit | P.some_text l === not (texts_short l)} = P.some_text_def l; texts_short_def l; match l with [] -> () | a :: rest -> three_are a.principal a.major a.age; texts_are rest
let rec (many_is @ total) (l : aquifer list) (left : t) : {u : unit | P.many_aquifers l left === (left < aquifers l) && 0Z <= aquifers l} = P.many_aquifers_def l left; aquifers_def l; match l with [] -> () | _ :: rest -> many_is rest (left - 1Z)
let (rock_long_is @ total) (r : P.texts) (l : aquifer list) (may : t list) :
    {u : unit | P.rock_long r l may === (1_000_000Z < aquifers l || 1_000_000Z < length may || not (is_short r.P.of_group && is_short r.P.of_name && is_short r.P.of_age && texts_short l))} =
  P.rock_long_def r l may; many_is l 1_000_000Z; Yield_laws.long_is may 1_000_000Z; three_are r.P.of_group r.P.of_name r.P.of_age; texts_are l

(* {1 One answer} *)

let (one_class @ total) (f : t) (c : {c : t | P.is_class f c}) (d : {d : t | P.is_class f d}) : {u : unit | c = d} = P.is_class_def f c; P.is_class_def f d
(* The aquifer that one answer names has no more points than the other answer gives, and fewer when it comes first. *)
let rec (its_points @ total) (k : choices) (r : P.texts) (may : t list) (l : aquifer list) (i : t) (n : {n : t | i <= n && P.reaches l (n - i + 1Z)}) (best : t) (cls : {c : t | P.none_better k r may l i n best c})
    (m : t) (more : t) (d : {d : t | P.none_better k r may l i m more d}) : {u : unit | best <= more && (m <= n || best < more) && (m <> n || (best = more && cls = d))} =
  P.none_better_def k r may l i n best cls; P.none_better_def k r may l i m more d; P.reaches_def l (n - i + 1Z);
  match l with [] -> () | a :: rest -> if n = i then (if m = n then one_class a.factor cls d else ()) else its_points k r may rest (i + 1Z) n best cls m more d
let (one_rock @ total) (k : choices) (r : P.texts) (may : t list) (l : aquifer list) (a : {a : t list | P.rock_right k r may l a}) (b : {b : t list | P.rock_right k r may l b}) : {u : unit | a === b} =
  P.rock_right_def k r may l a; P.rock_right_def k r may l b;
  match a, b with
  | [ n; x; c; _ ], [ m; y; d; _ ] ->
    P.reaches_def l n; P.reaches_def l m; (if n <= 0Z then () else its_points k r may l 1Z n x c m y d); if m <= 0Z then () else its_points k r may l 1Z m y d n x c
  | _ -> ()

(* When no aquifer has a hit there is no class: no answer, and not the class of some aquifer. *)
let[@def] rec none_fits (k : choices) (r : P.texts) (may : t list) (l : aquifer list) (i : t) : bool = match l with [] -> true | a :: rest -> (P.match_ k r a <= 0Z || not (P.allowed may i)) && none_fits k r may rest (i + 1Z)
let rec (nothing_there @ total) (k : choices) (r : P.texts) (may : t list) (l : aquifer list) (i : t) (n : {n : t | i <= n && P.reaches l (n - i + 1Z)}) (best : t) (cls : {c : t | P.none_better k r may l i n best c}) (u : {u : unit | none_fits k r may l i}) : {u : unit | best = 0Z} =
  P.none_better_def k r may l i n best cls; P.reaches_def l (n - i + 1Z); match l with [] -> () | a :: rest -> none_fits_def k r may l i; P.points_def k r may i a; if n = i then () else nothing_there k r may rest (i + 1Z) n best cls ()
let (no_answer @ total) (k : choices) (r : P.texts) (may : t list) (l : {l : aquifer list | none_fits k r may l 1Z}) (a : {a : t list | P.rock_right k r may l a}) : {u : unit | a === [ 0Z; 0Z; -1Z; 0Z ]} =
  P.rock_right_def k r may l a; match a with [ n; best; cls; _ ] -> P.reaches_def l n; if n <= 0Z then () else nothing_there k r may l 1Z n best cls () | _ -> ()
