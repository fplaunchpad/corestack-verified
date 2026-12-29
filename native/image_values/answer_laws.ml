(* The answer to a question is right by the second statement, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Plain
open Common_plain
open Asked_spec
open Pixel_spec
open Plain_values
open Common_laws
open Bit_laws
open Band_laws

(* {1 Refusals} *)

let (is_there @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (off low v high)} = in__def low v high; off_def low v high
let rec (numbers_are @ total) (l : t list) : {u : unit | numbers_in l === not (some_off l)} = numbers_in_def l; some_off_def l; match l with [] -> () | v :: r -> is_there 0Z v 65_535Z; numbers_are r
let rec (tests_are @ total) (l : test list) : {u : unit | tests_sized l === not (bad_length l) && tests_in l === not (bad_test l)} =
  tests_sized_def l; bad_length_def l; tests_in_def l; bad_test_def l;
  match l with
  | [] -> ()
  | k :: r -> tests_are r; is_there 1Z (many_numbers k.allowed) 16Z; in_or_missing_def 0Z k.quality 65_535Z; is_there 0Z k.mask 65_535Z; numbers_are k.allowed; (match k.quality with Some v -> is_there 0Z v 65_535Z | None -> ())
let rec (lines_are @ total) (l : line list) : {u : unit | lines_in l === not (bad_line l)} =
  lines_in_def l; bad_line_def l; match l with [] -> () | k :: r -> lines_are r; is_there 1Z k.m 1_000_000_000Z; is_there 1Z k.d 1_000_000_000Z; is_there (-1_000_000_000_000Z) k.c 1_000_000_000_000Z
let (limits_are @ total) (n : limits option) : {u : unit | limits_in n === not (bad_limits n)} =
  limits_in_def n; bad_limits_def n; match n with None -> () | Some n -> is_there (-1_000_000_000_000Z) n.lo 1_000_000_000_000Z; is_there (-1_000_000_000_000Z) n.hi 1_000_000_000_000Z; is_there 1Z n.below_by 1_000_000_000Z
let rec (bands_are @ total) (l : weighted list) :
    {u : unit | bands_sized l === not (too_many_lines l) && values_in l === not (bad_value l) && all_lines_in l === not (some_bad_line l) && all_limits_in l === not (some_bad_limits l) && weights_in l === not (bad_weight l)} =
  bands_sized_def l; too_many_lines_def l; values_in_def l; bad_value_def l; all_lines_in_def l; some_bad_line_def l; all_limits_in_def l; some_bad_limits_def l; weights_in_def l; bad_weight_def l;
  match l with
  | [] -> ()
  | k :: r ->
    bands_are r; in_or_missing_def (-1_000_000_000Z) k.of_band.x 1_000_000_000Z; (match k.of_band.x with Some v -> is_there (-1_000_000_000Z) v 1_000_000_000Z | None -> ());
    lines_are k.of_band.lines; limits_are k.of_band.limits; is_there (-1_000_000_000Z) k.w 1_000_000_000Z
let (refusal_is @ total) (counted : bool) (tests : test list) (l : weighted list) (weighed : bool) (s : scale) :
    {u : unit | let bad = checks (not counted) tests l (not weighed) (bad_scale s) in refusal counted tests l weighed s = first_reason bad && (first_reason bad <> 0Z || (counted && not (some_bad_line l) && not (bad_scale s)))} =
  refusal_def counted tests l weighed s; checks_def (not counted) tests l (not weighed) (bad_scale s); tests_are tests; bands_are l; scale_in_def s; bad_scale_def s; is_there 1Z s.a 1_000_000_000Z; is_there 1Z s.b 1_000_000_000Z;
  off_def 1Z s.a 1_000_000_000Z; off_def 1Z s.b 1_000_000_000Z;
  match checks (not counted) tests l (not weighed) (bad_scale s) with
  | [ a; b; c; d; e; f; g ] -> first_reason_def [ a; b; c; d; e; f; g ]; first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
  | _ -> ()
(* What a question that is not refused has: numbers above 0 where something is divided. *)
let[@def] scale_of (n : question) : scale = match n with Clear _ -> { a = 1Z; b = 1Z } | Value (s, _) -> s | Pair i -> i.index_scale | Sum s -> s.sum_scale
let[@def] bands_of (n : question) : weighted list = match n with Clear _ -> [] | Value (_, v) -> [ one_band v ] | Pair i -> [ one_band i.p; one_band i.q ] | Sum s -> s.bands
let[@def] is_sound (n : question) : bool = not (some_bad_line (bands_of n)) && not (bad_scale (scale_of n)) && (match n with Sum s -> 0Z < s.over_all | _ -> true)
let (scale_up @ total) (s : {s : scale | not (bad_scale s)}) : {u : unit | 0Z < s.a && 0Z < s.b && s.a <= 1_000_000_000Z && s.b <= 1_000_000_000Z} = bad_scale_def s; off_def 1Z s.a 1_000_000_000Z; off_def 1Z s.b 1_000_000_000Z
let (pair_is @ total) (i : index) : {u : unit | pair i === [ one_band i.p; one_band i.q ]} = pair_def i; one_band_def i.p; one_band_def i.q
let (refused_is @ total) (n : question) : {u : unit | refusal_of n = first_reason (checks_of n) && (first_reason (checks_of n) <> 0Z || is_sound n)} =
  refusal_of_def n; checks_of_def n; is_sound_def n; scale_of_def n; bands_of_def n;
  match n with
  | Clear t -> let s = unscaled () in unscaled_def (); refusal_is true t [] true s; bad_scale_def s; off_def 1Z 1Z 1_000_000_000Z; some_bad_line_def []
  | Value (s, v) -> one_band_def v; refusal_is true [] [ one_band v ] true s
  | Pair i -> pair_is i; refusal_is true i.index_tests (pair i) true i.index_scale
  | Sum s ->
    let counted = in_ 1Z (many_bands s.bands) 8Z in let weighed = weights_in s.bands && in_ (-1_000_000_000_000Z) s.plus 1_000_000_000_000Z && in_ 1Z s.over_all 1_000_000_000Z in
    is_there 1Z (many_bands s.bands) 8Z; bands_are s.bands; is_there (-1_000_000_000_000Z) s.plus 1_000_000_000_000Z; is_there 1Z s.over_all 1_000_000_000Z; off_def 1Z s.over_all 1_000_000_000Z;
    refusal_is counted s.sum_tests s.bands weighed s.sum_scale;
    let bad = checks (not counted) s.sum_tests s.bands (not weighed) (bad_scale s.sum_scale) in checks_def (not counted) s.sum_tests s.bands (not weighed) (bad_scale s.sum_scale);
    if first_reason bad = 0Z then (match bad with [ a; b; c; d; e; f; g ] -> first_reason_def bad; first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ] | _ -> ()) else ()

(* {1 What stands in the way} *)

let rec (ways_are @ total) (l : weighted list) :
    {u : unit | has_reason 3Z l === some_no_value l && (has_reason 3Z l || (has_reason 4Z l === some_no_place l && (has_reason 4Z l || has_negative l === some_below_zero l)))} =
  has_reason_def 3Z l; has_reason_def 4Z l; has_negative_def l; some_no_value_def l; some_no_place_def l; some_below_zero_def l;
  match l with [] -> () | k :: r -> ways_are r; value_is k.of_band; fraction_at_def k.of_band; no_place_def k.of_band
let (none_told @ total) (why : {w : t | w <> 0Z}) : {u : unit | let a = Some 0Z :: put (lost why) [] in says_none a why} = lost_def why; missing_def why; put_def (lost why) []; says_none_def (Some 0Z :: put (lost why) []) why
(* The answer [c] is right when it says the reason in the way, or [says] holds of what is worked out. *)
let (unless_told @ total) (tests : test list) (strict : bool) (l : weighted list) (c : cell) (says : bool)
    (good : {u : unit | trouble tests strict l = 0Z && not (some_no_value l) && not (some_no_place l)} -> {u : unit | says}) :
    {u : unit | let why = trouble tests strict l in let d = if why <> 0Z then lost why else c in unless (state tests) l strict says (Some 0Z :: put d [])} =
  let why = trouble tests strict l in let d = if why <> 0Z then lost why else c in let a = Some 0Z :: put d [] in
  trouble_def tests strict l; state_is tests; ways_are l; unless_def (state tests) l strict says a; state_def tests; if why <> 0Z then none_told why else good ()

(* {1 Figures} *)

let (given_told @ total) (v : t) : {u : unit | put (given v) [] === [ Some v; Some 0Z ]} = given_def v; known_def v; put_def (given v) []
let (rounded_told @ total) (top : t) (low : {l : t | l <> 0Z}) (s : {s : scale | 0Z < s.a && 0Z < s.b}) : {u : unit | says_rounded (Some 0Z :: put (given (scaled top low s)) []) top low s} =
  given_told (scaled top low s); scaled_is top low s; says_rounded_def (Some 0Z :: put (given (scaled top low s)) []) top low s
let (by_zero_told @ total) (zeroed : bool) : {u : unit | says_by_zero (Some 0Z :: put (by_zero zeroed) []) zeroed} = by_zero_def zeroed; put_def (by_zero zeroed) []; says_by_zero_def (Some 0Z :: put (by_zero zeroed) []) zeroed
let (quotient_said @ total) (top : t) (low : t) (zeroed : bool) (s : {s : scale | 0Z < s.a && 0Z < s.b}) :
    {u : unit | let a = Some 0Z :: put (quotient top low zeroed s) [] in if low = 0Z then says_by_zero a zeroed else says_rounded a top low s} =
  quotient_def top low zeroed s; if low = 0Z then by_zero_told zeroed else rounded_told top low s
let (index_told @ total) (i : {i : index | 0Z < i.index_scale.a && 0Z < i.index_scale.b && 0Z < under i.p && 0Z < under i.q}) :
    {u : unit | index_said i (Some 0Z :: put (index_of i.kind (fraction_at i.p) (fraction_at i.q) i.zeroed i.index_scale) [])} =
  let p = i.p in let q = i.q in let s = i.index_scale in let f = fraction_at p in let h = fraction_at q in let c = index_of i.kind f h i.zeroed s in let a = Some 0Z :: put c [] in
  index_of_def i.kind f h i.zeroed s; index_said_def i a; fraction_at_def p; fraction_at_def q; apart_def f h; together_def f h; shared_def f h; less_def p q; plus__def p q;
  match i.kind with
  | Difference -> quotient_said (less p q) (plus_ p q) i.zeroed s
  | Soil -> quotient_said (3Z * less p q) (2Z * plus_ p q + under p * under q) i.zeroed s
  | Modified -> modified_is p q s; put_def c []; missing_def 7Z; says_none_def a 7Z
  | Kernel ->
    let top = less p q in let low = plus_ p q in kernel_def top low i.zeroed s;
    if low = 0Z then by_zero_told i.zeroed
    else (let k = Tanh_spec.low_figure top low s.a s.b in if k = Tanh_spec.high_figure top low s.a s.b then begin given_told k; says_value_def a k end else none_told 8Z)

(* {1 The weighted sum} *)

let (summed @ total) (n : t) (d : t) (w : t) (p : t) (q : t) (t_ : t) (l : t) : {u : unit | (n * q + w * p * d) * l + t_ * (d * q) = n * (q * l) + (w * p * l + q * t_) * d && d * q * l = d * (q * l)} = ()
let rec (added_is @ total) (y : fraction) (l : {l : weighted list | not (some_no_value l) && not (some_no_place l)}) : {u : unit | let z = added y l in z.top = y.top * sum_low l + sum_top l * y.low && z.low = y.low * sum_low l} =
  added_def y l; sum_low_def l; sum_top_def l; some_no_value_def l; some_no_place_def l;
  match l with
  | [] -> ()
  | k :: r ->
    fraction_is k.of_band; fraction_at_def k.of_band; let p = above k.of_band in let q = under k.of_band in
    added_is { top = y.top * q + k.w * p * y.low; low = y.low * q } r; summed y.top y.low k.w p q (sum_top r) (sum_low r)
let rec (sum_low_up @ total) (l : {l : weighted list | not (some_bad_line l)}) : {u : unit | 0Z < sum_low l} =
  sum_low_def l; some_bad_line_def l; match l with [] -> () | k :: r -> sum_low_up r; under_def k.of_band; base_up k.of_band.lines; more_than_0 (under k.of_band) (sum_low r)

(* {1 The answer to a question} *)

let (one_band_is @ total) (v : band) : {u : unit | some_no_value [ one_band v ] === no_value v && some_no_place [ one_band v ] === no_place v && some_bad_line [ one_band v ] === bad_line v.lines} =
  let l = [ one_band v ] in one_band_def v; some_no_value_def l; some_no_value_def []; some_no_place_def l; some_no_place_def []; some_bad_line_def l; some_bad_line_def []
let (two_bands_are @ total) (p : band) (q : band) :
    {u : unit | let l = [ one_band p; one_band q ] in some_no_value l === (no_value p || no_value q) && some_no_place l === (no_place p || no_place q) && some_bad_line l === (bad_line p.lines || bad_line q.lines)} =
  let l = [ one_band p; one_band q ] in one_band_def p; one_band_is q; some_no_value_def l; some_no_place_def l; some_bad_line_def l
let (figures_told @ total) (n : {n : question | is_sound n}) : {u : unit | says n (Some 0Z :: figures n)} =
  let a = Some 0Z :: figures n in figures_def n; says_def n a; is_sound_def n; scale_up (scale_of n); scale_of_def n; bands_of_def n;
  match n with
  | Clear t -> says_clear_def t a; state_is t; parts_are t (parts t)
  | Value (s, v) ->
    one_band_is v; value_answer_def s v; value_is v; fraction_at_def v; under_def v; base_up v.lines; unless_def 0Z [ one_band v ] false (says_rounded a (above v) (under v) s) a;
    (match value_of v with Lost why -> none_told why | Got _ -> rounded_told (above v) (under v) s)
  | Pair i ->
    let p = i.p in let q = i.q in let s = i.index_scale in
    two_bands_are p q; pair_is i; index_answer_def i; under_def p; under_def q; base_up p.lines; base_up q.lines;
    let c = index_of i.kind (fraction_of p) (fraction_of q) i.zeroed s in
    unless_told i.index_tests i.strict (pair i) c (index_said i a) (fun _ -> fraction_is p; fraction_is q; index_told i)
  | Sum s ->
    let y = added { top = s.plus; low = 1Z } s.bands in sum_answer_def s; sum_low_up s.bands; let top = sum_top s.bands + s.plus * sum_low s.bands in let low = s.over_all * sum_low s.bands in
    more_than_0 s.over_all (sum_low s.bands);
    unless_told s.sum_tests s.sum_strict s.bands (given (scaled y.top (s.over_all * y.low) s.sum_scale)) (says_rounded a top low s.sum_scale) (fun _ -> added_is { top = s.plus; low = 1Z } s.bands; rounded_told top low s.sum_scale)
let (answer_right @ total) (n : question) : {u : unit | right_for n (answer n)} =
  let a = answer n in answer_def n; refused_is n; right_for_def n a; ends_right_def true (checks_of n) (says n a) a; let why = refusal_of n in
  if why <> 0Z then alone_told why else begin figures_told n; begins_told (figures n) end

(* {1 No other answer} *)

let (none_one @ total) (why : t) (a : {a : t option list | gives a 0Z 0Z && says_none a why}) (b : {b : t option list | gives b 0Z 0Z && says_none b why}) : {u : unit | a === b} =
  says_none_def a why; says_none_def b why; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z
let (rounded_same @ total) (top : t) (low : t) (s : scale) (a : {a : t option list | gives a 0Z 0Z && says_rounded a top low s}) (b : {b : t option list | gives b 0Z 0Z && says_rounded b top low s}) : {u : unit | a === b} =
  says_rounded_def a top low s; says_rounded_def b top low s; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; match a, b with [ _; Some v; _ ], [ _; Some w; _ ] -> rounded_one top low s v w | _ -> ()
let (by_zero_one @ total) (zeroed : bool) (a : {a : t option list | gives a 0Z 0Z && says_by_zero a zeroed}) (b : {b : t option list | gives b 0Z 0Z && says_by_zero b zeroed}) : {u : unit | a === b} =
  says_by_zero_def a zeroed; says_by_zero_def b zeroed; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z
let (index_one @ total) (i : {i : index | 0Z < i.index_scale.b && 0Z < under i.p && 0Z < under i.q}) (a : {a : t option list | gives a 0Z 0Z && index_said i a}) (b : {b : t option list | gives b 0Z 0Z && index_said i b}) : {u : unit | a === b} =
  let p = i.p in let q = i.q in let s = i.index_scale in index_said_def i a; index_said_def i b;
  match i.kind with
  | Difference -> if plus_ p q = 0Z then by_zero_one i.zeroed a b else rounded_same (less p q) (plus_ p q) s a b
  | Soil -> let low = 2Z * plus_ p q + under p * under q in if low = 0Z then by_zero_one i.zeroed a b else rounded_same (3Z * less p q) low s a b
  | Modified ->
    if square p q < 0Z then none_one 7Z a b
    else begin gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; both_low_def p q; more_than_0 (under p) (under q); more_than_0 s.b (both_low p q); match a, b with [ _; Some k; _ ], [ _; Some l; _ ] -> largest_one s.a s.b (wide p q) (both_low p q) (square p q) k l | _ -> () end
  | Kernel ->
    if plus_ p q = 0Z then by_zero_one i.zeroed a b
    else begin let k = Tanh_spec.low_figure (less p q) (plus_ p q) s.a s.b in says_value_def a k; says_value_def b k; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z;
      if k = Tanh_spec.high_figure (less p q) (plus_ p q) s.a s.b then () else none_one 8Z a b end
let (unless_one @ total) (why : t) (l : weighted list) (strict : bool) (in_a : bool) (in_b : bool) (a : {a : t option list | gives a 0Z 0Z && unless why l strict in_a a}) (b : {b : t option list | gives b 0Z 0Z && unless why l strict in_b b})
    (same_ : {u : unit | in_a && in_b} -> {u : unit | a === b}) : {u : unit | a === b} =
  unless_def why l strict in_a a; unless_def why l strict in_b b;
  if why <> 0Z then none_one why a b else if some_no_value l then none_one 3Z a b else if some_no_place l then none_one 4Z a b else if strict && some_below_zero l then none_one 5Z a b else same_ ()
let (says_one @ total) (n : {n : question | is_sound n}) (a : {a : t option list | gives a 0Z 0Z && says n a}) (b : {b : t option list | gives b 0Z 0Z && says n b}) : {u : unit | a === b} =
  says_def n a; says_def n b; is_sound_def n; scale_up (scale_of n); scale_of_def n; bands_of_def n;
  match n with
  | Clear t -> says_clear_def t a; says_clear_def t b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; (match a, b with _ :: _ :: r, _ :: _ :: s -> parts_are t r; parts_are t s | _ -> ())
  | Value (s, v) -> let top = above v in let low = under v in unless_one 0Z [ one_band v ] false (says_rounded a top low s) (says_rounded b top low s) a b (fun _ -> rounded_same top low s a b)
  | Pair i -> two_bands_are i.p i.q; under_def i.p; under_def i.q; base_up i.p.lines; base_up i.q.lines; unless_one (state i.index_tests) [ one_band i.p; one_band i.q ] i.strict (index_said i a) (index_said i b) a b (fun _ -> index_one i a b)
  | Sum s -> let top = sum_top s.bands + s.plus * sum_low s.bands in let low = s.over_all * sum_low s.bands in
    unless_one (state s.sum_tests) s.bands s.sum_strict (says_rounded a top low s.sum_scale) (says_rounded b top low s.sum_scale) a b (fun _ -> rounded_same top low s.sum_scale a b)
let (answer_one @ total) (n : question) (a : {a : t option list | right_for n a}) (b : {b : t option list | right_for n b}) : {u : unit | a === b} =
  right_for_def n a; right_for_def n b; refused_is n; ends_one true (checks_of n) a b (says n a) (says n b) (fun _ -> says_one n a b)
