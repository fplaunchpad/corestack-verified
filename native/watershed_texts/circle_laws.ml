(* Section 4: the answer of circle_spec.ml is right by circle_plain.ml, no other is, and the bounds of pi never leave two. *)
open Bigint
open Word_spec
open Cell_spec
open Numbers_spec
open Circle_spec
open Plain
open Circle_plain
open Place_laws

(* {1 The bounds are near enough}  A fraction u / v that is between them has a [v] of more than 4 * 10^21: 11895062545096656711950 / 3786316004878788190109 is above
   both, 1850401877973371917511 / 589001211171976529866 is below both, and the two are neighbours: every fraction between them has a [v] of at least the sum of
   the two. Here u is 100 P^2, at most 10^22, and v is less than a third of it. *)
let (neighbours @ total) (u : t) (v : t) :
    {x : unit | v = 3_786_316_004_878_788_190_109Z * (589_001_211_171_976_529_866Z * u - 1_850_401_877_973_371_917_511Z * v) + 589_001_211_171_976_529_866Z * (11_895_062_545_096_656_711_950Z * v - 3_786_316_004_878_788_190_109Z * u)} = ()
let (near @ total) (u : {u : t | 0Z <= u && u <= 10_000_000_000_000_000_000_000Z}) (v : {v : t | 0Z <= v && v * 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z <= u * 100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z}) :
    {x : unit | v * 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_511Z <= u * 100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z} = neighbours u v
let (between @ total) (u : {u : t | 0Z <= u && u <= 10_000_000_000_000_000_000_000Z}) (v : {v : t | 0Z <= v && v * pi_low () <= u * pi_unit ()}) : {x : unit | v * pi_high () <= u * pi_unit ()} =
  pi_low_def (); pi_high_def (); pi_unit_def (); near u v

(* {1 The largest number} *)

let (squares @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) : {u : unit | x * x <= y * y && 0Z <= x * x} = ()
let (times @ total) (x : t) (y : {y : t | x <= y}) (a : {a : t | 0Z <= a}) : {u : unit | x * a <= y * a} = ()
(* What fits, for a smaller number too, and what does not, for a larger one too. *)
let (fits_down @ total) (p : t) (a : {a : t | 0Z <= a}) (k : {k : t | 1Z <= k}) (n : {n : t | k <= n && fits p a n}) : {u : unit | fits p a k} =
  fits_def p a k; fits_def p a n; pi_high_def (); let x = 2Z * k - 1Z in let y = 2Z * n - 1Z in squares x y; times (x * x) (y * y) a; times (x * x * a) (y * y * a) (pi_high ())
let[@def] rec twice (n : t) : t = if n <= 0Z then 1Z else 2Z * twice (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (twice_up @ total) (n : t) : {u : unit | 1Z <= twice n} = twice_def n; if n <= 0Z then () else twice_up (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (climb_told @ total) (p : t) (a : t) (k : {k : t | 0Z <= k && (k = 0Z || fits p a k)}) (n : {n : t | 0Z <= n && not (fits p a (k + twice n))}) :
    {u : unit | let r = climb p a k (if n = 0Z then 0Z else twice (n - 1Z)) in 0Z <= r && (r = 0Z || fits p a r) && not (fits p a (r + 1Z))} =
  twice_def n; twice_up n;
  if n = 0Z then climb_def p a k 0Z
  else begin
    let s = twice (n - 1Z) in twice_def (n - 1Z); twice_up (n - 1Z); climb_def p a k s; (if n = 1Z then () else twice_up (n - 2Z));
    let half : {h : t | h = s / 2Z && h = (if n - 1Z = 0Z then 0Z else twice (n - 2Z))} = s / 2Z in ignore (half : t);
    climb_told p a (if fits p a (k + s) then k + s else k) (n - 1Z)
  end
[@@decreases n]
let (twice_35 @ total) (u : unit) : {u : unit | twice 35Z = 34_359_738_368Z && twice 34Z = 17_179_869_184Z} =
  twice_def 35Z; twice_def 34Z; twice_def 33Z; twice_def 32Z; twice_def 31Z; twice_def 30Z; twice_def 29Z; twice_def 28Z; twice_def 27Z; twice_def 26Z; twice_def 25Z; twice_def 24Z;
  twice_def 23Z; twice_def 22Z; twice_def 21Z; twice_def 20Z; twice_def 19Z; twice_def 18Z; twice_def 17Z; twice_def 16Z; twice_def 15Z; twice_def 14Z; twice_def 13Z; twice_def 12Z;
  twice_def 11Z; twice_def 10Z; twice_def 9Z; twice_def 8Z; twice_def 7Z; twice_def 6Z; twice_def 5Z; twice_def 4Z; twice_def 3Z; twice_def 2Z; twice_def 1Z; twice_def 0Z
(* The three conditions as those of u = 100 P^2 and v = (2 k - 1)^2 A. *)
let (parts_are @ total) (p : t) (a : t) (k : t) :
    {u : unit | let x = 2Z * k - 1Z in let v = x * x * a in let u = 100Z * (p * p) in
      fits p a k === (v * pi_high () <= u * pi_unit ()) && surely_fits p a k === (v * pi_high () <= u * pi_unit ()) && surely_not p a k === (u * pi_unit () < v * pi_low ())} =
  fits_def p a k; surely_fits_def p a k; surely_not_def p a k; below_def (); pi_low_def (); pi_high_def (); pi_unit_def (); square_def (2Z * k - 1Z); square_def p
let (fits_is @ total) (p : {p : t | 0Z <= p && p <= 10_000_000_000Z}) (a : {a : t | 1Z <= a}) (k : {k : t | 1Z <= k}) :
    {u : unit | fits p a k === surely_fits p a k && not (fits p a k) === surely_not p a k && (k < 34_359_738_368Z || not (fits p a k))} =
  parts_are p a k; let x = 2Z * k - 1Z in squares p 10_000_000_000Z; let v = x * x * a in let u = 100Z * (p * p) in squares 1Z x; times 1Z a (x * x);
  let _ : {w : unit | x * x <= v} = () in
  pi_high_def (); pi_unit_def (); pi_low_def ();
  let _ : {w : unit | v * pi_low () <= v * pi_high ()} = () in
  (if v * pi_low () <= u * pi_unit () then between u v else ());
  if 34_359_738_368Z <= k then squares 68_719_476_735Z x else ()
let (compact_told @ total) (p : {p : t | 0Z <= p && p <= 10_000_000_000Z}) (a : {a : t | 1Z <= a}) : {u : unit | is_compactness p a (compactness p a)} =
  let k = compactness p a in compactness_def p a; twice_35 (); fits_is p a 34_359_738_368Z; climb_told p a 0Z 35Z; is_compactness_def p a k; fits_is p a (k + 1Z); if k = 0Z then () else fits_is p a k
let (compact_one @ total) (p : {p : t | 0Z <= p && p <= 10_000_000_000Z}) (a : {a : t | 1Z <= a}) (j : {j : t | is_compactness p a j}) (k : {k : t | is_compactness p a k}) : {u : unit | j = k} =
  is_compactness_def p a j; is_compactness_def p a k; fits_is p a (j + 1Z); fits_is p a (k + 1Z); (if j = 0Z then () else fits_is p a j); (if k = 0Z then () else fits_is p a k);
  if j < k then fits_down p a (j + 1Z) k else if k < j then fits_down p a (k + 1Z) j else ()

(* {1 The answer} *)

let (circle_told @ total) (l : word list) : {u : unit | let a = circle_reply l in settled (circle_question l) false false (circle_range l) (circle_says l a) a} =
  let a = circle_reply l in settled_def (circle_question l) false false (circle_range l) (circle_says l a) a;
  circle_reply_def l; circle_question_def l; circle_range_def l; circle_says_def l a; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; amount_rest l (if 5Z <= amount l then 5Z else 0Z); amount_def [];
  match l with
  | [ _; p; p'; q; q' ] ->
    cell_is l 1Z 0Z 10_000_000_000Z; cell_is l 3Z 0Z 100_000_000_000_000Z; let p = cell_of p p' in let q = cell_of q q' in is_cell_def 0Z 10_000_000_000Z p; is_cell_def 0Z 100_000_000_000_000Z q;
    if circle_range l then () else begin
      num_is l 1Z p; num_is l 3Z q; num_def p; num_def q;
      let c = [ p; q ] in let v = if num q = 0Z then 0Z else compactness (num p) (num q) in let own = first_missing c in let f = figure c (num q <> 0Z) v in
      figure_def c (num q <> 0Z) v; first_missing_def c; first_missing_def [ q ]; first_missing_def []; first_why_def l 1Z 5Z; first_why_def l 3Z 5Z; first_why_def l 5Z 5Z;
      no_answer_if_def (number_at l 3Z = 0Z); or_else_def (first_why l 1Z 5Z) (no_answer_if (number_at l 3Z = 0Z)); let r = or_else (first_why l 1Z 5Z) (no_answer_if (number_at l 3Z = 0Z)) in
      put_told a 1Z f []; tail_size a 1Z; put_def f []; size_def (tail a 1Z); size_def [ Some f.why ];
      over_def r v; missing_def r; known_def v; is_none_def a 1Z; gives_def a 2Z r; value_def a 1Z; is_figure_that_def a 1Z r (is_compactness (number_at l 1Z) (number_at l 3Z) (value a 1Z));
      ignore (own : t); if r = 0Z then compact_told (num p) (num q) else ()
    end
  | _ -> ()

let (circle_one @ total) (l : word list) (ok : {u : unit | not (circle_range l)}) (a : {a : t option list | gives a 0Z 0Z && circle_says l a}) (b : {b : t option list | gives b 0Z 0Z && circle_says l b}) : {u : unit | a === b} =
  let q = number_at l 3Z in let p = number_at l 1Z in let r = or_else (first_why l 1Z 5Z) (no_answer_if (q = 0Z)) in let v = value a 1Z in let w = value b 1Z in
  circle_says_def l a; circle_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; is_figure_that_def a 1Z r (is_compactness p q v); is_figure_that_def b 1Z r (is_compactness p q w);
  circle_range_def l; bad_cell_def l 1Z 0Z 10_000_000_000Z; bad_cell_def l 3Z 0Z 100_000_000_000_000Z; word_is l 1Z; word_is l 3Z; is_mark_def l 1Z; bad_argument_def l 1Z 0Z 10_000_000_000Z; bad_argument_def l 3Z 0Z 100_000_000_000_000Z;
  outside_def 0Z p 10_000_000_000Z; outside_def 0Z q 100_000_000_000_000Z; no_answer_if_def (q = 0Z); or_else_def (first_why l 1Z 5Z) (no_answer_if (q = 0Z));
  first_why_def l 1Z 5Z; first_why_def l 3Z 5Z; first_why_def l 5Z 5Z;
  (if r = 0Z then compact_one p q v w else ()); that_more a b 1Z r; same_list a b

(* What lean/Asked.lean calls [is_round] is what circle_plain.ml asks for. *)
let (round_is @ total) (p : t) (a : t) (k : t) : {u : unit | is_compactness p a k === is_round p a k} =
  is_compactness_def p a k; is_round_def p a k; surely_fits_def p a k; surely_not_def p a (k + 1Z); below_def (); pi_low_def (); pi_high_def (); pi_unit_def (); square_def (2Z * k - 1Z); square_def (2Z * (k + 1Z) - 1Z); square_def p
