(* What a reader of the figures expects. The laws speak of the answer to a question that is not refused, [is_asked]; [value_in] and [reason_in] are its two words. *)
open Bigint
open Word_spec
open Cell_spec
open Plain
open Asked_spec
open Pixel_spec
open Plain_values
open Bit_laws
open Band_laws
open Answer_laws

let[@def] value_in (a : t option list) : t option = match a with [ _; v; _ ] -> v | _ -> None
let[@def] reason_in (a : t option list) : t = match a with [ _; _; Some why ] -> why | _ -> -1Z
(* No reason for a refusal holds. *)
let[@def] is_asked (n : question) : bool = Common_plain.first_reason (checks_of n) = 0Z
let (asked_is @ total) (n : question) : {u : unit | is_asked n === (refusal_of n = 0Z) && (not (is_asked n) || is_sound n)} = is_asked_def n; refused_is n
let (said_is @ total) (c : cell) : {u : unit | let a = Some 0Z :: put c [] in value_in a === c.v && reason_in a = c.why} = let a = Some 0Z :: put c [] in put_def c []; value_in_def a; reason_in_def a
let (index_is @ total) (i : {i : index | is_asked (Pair i)}) : {u : unit | value_in (answer (Pair i)) === (index_answer i).v && reason_in (answer (Pair i)) = (index_answer i).why} =
  asked_is (Pair i); answer_def (Pair i); figures_def (Pair i); said_is (index_answer i)
let (sum_is @ total) (s : {s : sum | is_asked (Sum s)}) : {u : unit | value_in (answer (Sum s)) === (sum_answer s).v && reason_in (answer (Sum s)) = (sum_answer s).why} =
  asked_is (Sum s); answer_def (Sum s); figures_def (Sum s); said_is (sum_answer s)
let (value_is_that @ total) (s : scale) (v : {v : band | is_asked (Value (s, v))}) : {u : unit | value_in (answer (Value (s, v))) === (value_answer s v).v && reason_in (answer (Value (s, v))) = (value_answer s v).why} =
  let n = Value (s, v) in asked_is n; answer_def n; figures_def n; said_is (value_answer s v)

(* {1 No figure where there is nothing to say} *)

(* A pixel that is not clear, by the bits themselves: a quality number is missing, or its part is none of the allowed numbers. *)
let (cloudy_index @ total) (i : {i : index | is_asked (Pair i) && state i.index_tests <> 0Z}) : {u : unit | value_in (answer (Pair i)) === None && reason_in (answer (Pair i)) = state i.index_tests} =
  index_is i; index_answer_def i; trouble_def i.index_tests i.strict (pair i); state_is i.index_tests; lost_def (state i.index_tests); missing_def (state i.index_tests)
let (cloudy_sum @ total) (s : {s : sum | is_asked (Sum s) && state s.sum_tests <> 0Z}) : {u : unit | value_in (answer (Sum s)) === None && reason_in (answer (Sum s)) = state s.sum_tests} =
  sum_is s; sum_answer_def s; trouble_def s.sum_tests s.sum_strict s.bands; state_is s.sum_tests; lost_def (state s.sum_tests); missing_def (state s.sum_tests)
(* A missing band. *)
let (lost_way @ total) (tests : test list) (strict : bool) (l : {l : weighted list | some_no_value l}) : {u : unit | let why = trouble tests strict l in why <> 0Z && why = (if state tests <> 0Z then state tests else 3Z)} =
  trouble_def tests strict l; state_is tests; ways_are l
let (missing_index @ total) (i : {i : index | is_asked (Pair i) && (i.p.x === None || i.q.x === None)}) :
    {u : unit | value_in (answer (Pair i)) === None && reason_in (answer (Pair i)) = (if state i.index_tests <> 0Z then state i.index_tests else 3Z)} =
  index_is i; index_answer_def i; pair_is i; two_bands_are i.p i.q; no_value_def i.p; no_value_def i.q; lost_way i.index_tests i.strict (pair i); let why = trouble i.index_tests i.strict (pair i) in lost_def why; missing_def why
let[@def] rec one_missing (l : weighted list) : bool = match l with [] -> false | k :: r -> (match k.of_band.x with None -> true | Some _ -> false) || one_missing r
let rec (one_missing_is @ total) (l : weighted list) : {u : unit | one_missing l === some_no_value l} = one_missing_def l; some_no_value_def l; match l with [] -> () | k :: r -> no_value_def k.of_band; one_missing_is r
let (missing_sum @ total) (s : {s : sum | is_asked (Sum s) && one_missing s.bands}) : {u : unit | value_in (answer (Sum s)) === None && reason_in (answer (Sum s)) = (if state s.sum_tests <> 0Z then state s.sum_tests else 3Z)} =
  sum_is s; sum_answer_def s; one_missing_is s.bands; lost_way s.sum_tests s.sum_strict s.bands; let why = trouble s.sum_tests s.sum_strict s.bands in lost_def why; missing_def why
let (missing_value @ total) (s : scale) (v : {v : band | is_asked (Value (s, v)) && v.x === None}) : {u : unit | value_in (answer (Value (s, v))) === None && reason_in (answer (Value (s, v))) = 3Z} =
  value_is_that s v; value_answer_def s v; value_of_def v; lost_def 3Z; missing_def 3Z

(* {1 More bits in a mask}  The tests [m] are those of [l] with more bits in their masks, and all allow 0 alone. *)

let[@def] rec wider (l : test list) (m : test list) : bool @ ghost = ghost_ (
  match l, m with [], [] -> true | j :: l, k :: m -> j.quality === k.quality && j.allowed === [ 0Z ] && k.allowed === [ 0Z ] && holds_bits j.mask k.mask 16Z && wider l m | _ -> false)
let rec (wider_all @ total) (l : test list) (m : {m : test list | wider l m}) : {u : unit | some_missing l === some_missing m && (not (all_allowed m) || all_allowed l)} =
  wider_def l m; some_missing_def l; some_missing_def m; all_allowed_def l; all_allowed_def m;
  match l, m with
  | j :: l, k :: m ->
    wider_all l m; part_of_def j; part_of_def k;
    (match j.quality with
      | None -> ()
      | Some v -> let a = both v j.mask 16Z in let b = both v k.mask 16Z in is_among_def a [ 0Z ]; is_among_def a []; is_among_def b [ 0Z ]; is_among_def b []; if b = 0Z then fewer_bits v j.mask k.mask 16Z else ())
  | _ -> ()
let (wider_not_clearer @ total) (l : test list) (m : {m : test list | wider l m && state l <> 0Z}) : {u : unit | state m <> 0Z} =
  wider_all l m; state_is l; state_is m; clear_reason_def l; clear_reason_def m

(* {1 The bounds of an index} *)

let (nearest_up @ total) (x : t) (y : {y : t | x <= y}) (b : {b : t | 0Z < b}) : {u : unit | nearest x b <= nearest y b} = nearest_def x b; nearest_def y b
let (between_bounds @ total) (top : t) (low : {l : t | 0Z < l && 0Z - l <= top && top <= l}) (s : {s : scale | 0Z < s.a && 0Z < s.b}) :
    {u : unit | nearest (0Z - s.a) s.b <= scaled top low s && scaled top low s <= nearest s.a s.b} =
  ghost_ (scaled_def top low s; let c = s.b * low in more_than_0 s.b low;
  Place_laws.nearest_is (0Z - s.a) s.b; stretched (0Z - s.a) s.b (nearest (0Z - s.a) s.b) low; Place_laws.nearest_is ((0Z - s.a) * low) c; Place_laws.nearest_one ((0Z - s.a) * low) c (nearest (0Z - s.a) s.b) (nearest ((0Z - s.a) * low) c);
  Place_laws.nearest_is s.a s.b; stretched s.a s.b (nearest s.a s.b) low; Place_laws.nearest_is (s.a * low) c; Place_laws.nearest_one (s.a * low) c (nearest s.a s.b) (nearest (s.a * low) c);
  let _ : {u : unit | (0Z - s.a) * low = 0Z - s.a * low} = () in
  let up = low - top in let down = top + low in
  (if up = 0Z then () else more_than_0 s.a up); (if down = 0Z then () else more_than_0 s.a down);
  let _ : {u : unit | s.a * up = s.a * low - s.a * top && s.a * down = s.a * top + s.a * low} = () in
  nearest_up (0Z - s.a * low) (s.a * top) c; nearest_up (s.a * top) (s.a * low) c)
(* A normalized difference of bands of at least 0 is from -1 to 1. *)
let (difference_within @ total) (i : {i : index | is_asked (Pair i) && i.kind === Difference && i.strict && reason_in (answer (Pair i)) = 0Z}) :
    {u : unit | match value_in (answer (Pair i)) with Some v -> nearest (0Z - i.index_scale.a) i.index_scale.b <= v && v <= nearest i.index_scale.a i.index_scale.b | None -> false} =
  ghost_ (let p = i.p in let q = i.q in let s = i.index_scale in
  index_is i; index_answer_def i; asked_is (Pair i); is_sound_def (Pair i); scale_up (scale_of (Pair i)); scale_of_def (Pair i); bands_of_def (Pair i); pair_is i; two_bands_are p q;
  let why = trouble i.index_tests i.strict (pair i) in lost_def why; missing_def why;
  if why <> 0Z then ()
  else begin
    trouble_def i.index_tests i.strict (pair i); ways_are (pair i); fraction_is p; fraction_is q; under_def p; under_def q; base_up p.lines; base_up q.lines;
    one_band_def p; one_band_def q; some_below_zero_def (pair i); some_below_zero_def [ one_band q ]; some_below_zero_def [];
    let f = fraction_at p in let h = fraction_at q in fraction_at_def p; fraction_at_def q;
    index_of_def Difference f h i.zeroed s; quotient_def (apart f h) (together f h) i.zeroed s; by_zero_def i.zeroed; apart_def f h; together_def f h;
    let v = scaled (apart f h) (together f h) s in given_def v; known_def v;
    (if above p = 0Z then () else more_than_0 (above p) (under q)); (if above q = 0Z then () else more_than_0 (above q) (under p));
    if together f h = 0Z then () else between_bounds (apart f h) (together f h) s end)

(* The same bounds by the inequality of the rounding. *)
let (bounds_are @ total) (i : {i : index | is_asked (Pair i)}) (low : {r : t | is_nearest (0Z - i.index_scale.a) i.index_scale.b r}) (high : {r : t | is_nearest i.index_scale.a i.index_scale.b r}) :
    {u : unit | low = nearest (0Z - i.index_scale.a) i.index_scale.b && high = nearest i.index_scale.a i.index_scale.b} =
  let s = i.index_scale in asked_is (Pair i); is_sound_def (Pair i); scale_up (scale_of (Pair i)); scale_of_def (Pair i);
  Place_laws.nearest_is (0Z - s.a) s.b; Place_laws.nearest_is s.a s.b; Place_laws.nearest_one (0Z - s.a) s.b low (nearest (0Z - s.a) s.b); Place_laws.nearest_one s.a s.b high (nearest s.a s.b)

(* {1 A line and the same line back}  They change no value, before it is rounded, at any place among the lines of a band and in both orders. *)

let[@def] rec with_both (first : line list) (k : line) (rest : line list) : line list =
  match first with [] -> k :: { back = not k.back; m = k.m; c = k.c; d = k.d } :: rest | j :: r -> j :: with_both r k rest
let[@def] rec without (first : line list) (rest : line list) : line list = match first with [] -> rest | j :: r -> j :: without r rest
let (undone @ total) (m : t) (c : t) (d : t) (s : t) (h : t) : {u : unit | c * (d * s) + d * ((0Z - c) * s + m * h) = m * d * h && (0Z - c) * (m * s) + m * (c * s + d * h) = m * d * h} = ()
let (once_more @ total) (t_ : t) (g : t) (b : t) (e : t) (s : t) (h : t) : {u : unit | t_ * (e * s) = e * (t_ * s) && b * (e * s) = e * (b * s) && g * (e * s) + b * (e * h) = e * (g * s + b * h)} = ()
let rec (undone_in @ total) (first : line list) (k : line) (rest : line list) :
    {u : unit | let l = with_both first k rest in let r = without first rest in let e = k.m * k.d in slope l = e * slope r && shift l = e * shift r && base l = e * base r} =
  let l = with_both first k rest in let r = without first rest in with_both_def first k rest; without_def first rest;
  slope_def l; shift_def l; base_def l;
  match first with
  | [] ->
    let j = { back = not k.back; m = k.m; c = k.c; d = k.d } in let n = j :: rest in slope_def n; shift_def n; base_def n;
    times_def k; more_def k; by_def k; times_def j; more_def j; by_def j; undone k.m k.c k.d (slope rest) (shift rest);
    let _ : {u : unit | k.m * (k.d * slope rest) = k.m * k.d * slope rest && k.d * (k.m * slope rest) = k.m * k.d * slope rest && k.m * (k.d * base rest) = k.m * k.d * base rest && k.d * (k.m * base rest) = k.m * k.d * base rest} = () in ()
  | j :: f -> undone_in f k rest; slope_def r; shift_def r; base_def r; let w = without f rest in once_more (times j) (more j) (by j) (k.m * k.d) (slope w) (shift w); once_more 0Z 0Z (by j) (k.m * k.d) (base w) 0Z
let (scaled_same @ total) (top : t) (low : {l : t | 0Z < l}) (e : {e : t | 0Z < e}) (s : {s : scale | 0Z < s.a && 0Z < s.b}) : {u : unit | scaled (e * top) (e * low) s = scaled top low s} =
  scaled_def (e * top) (e * low) s; scaled_def top low s; more_than_0 e low; more_than_0 s.b low; more_than_0 s.b (e * low);
  let p = s.a * top in let q = s.b * low in let r = nearest p q in Place_laws.nearest_is p q; stretched p q r e;
  let _ : {u : unit | s.a * (e * top) = p * e && s.b * (e * low) = q * e} = () in Place_laws.nearest_is (p * e) (q * e); Place_laws.nearest_one (p * e) (q * e) r (nearest (p * e) (q * e))
let (forth_and_back @ total) (s : {s : scale | 0Z < s.a && 0Z < s.b}) (x : t option) (n : limits option) (first : line list) (k : {k : line | 0Z < k.m && 0Z < k.d}) (rest : {r : line list | not (bad_line (without first r))}) :
    {u : unit | let v = { x; lines = with_both first k rest; limits = n } in let w = { x; lines = without first rest; limits = n } in
      value_answer s v === value_answer s w && above v * under w = above w * under v && no_place v === no_place w} =
  let v = { x; lines = with_both first k rest; limits = n } in let w = { x; lines = without first rest; limits = n } in let e = k.m * k.d in
  more_than_0 k.m k.d; undone_in first k rest; base_up w.lines; above_def v; above_def w; under_def v; under_def w; value_answer_def s v; value_answer_def s w; value_is v; value_is w; fraction_at_def v; fraction_at_def w;
  no_value_def v; no_value_def w; no_place_def v; no_place_def w; too_low_def v; too_low_def w; too_high_def v; too_high_def w;
  match x with
  | None -> ()
  | Some y ->
    let _ : {u : unit | e * slope w.lines * y + e * shift w.lines = e * (slope w.lines * y + shift w.lines)} = () in scaled_same (above w) (under w) e s;
    let _ : {u : unit | e * above w * under w = above w * (e * under w)} = () in
    (match n with
      | None -> ()
      | Some n -> larger_by (above w * n.below_by) (n.lo * under w) e; larger_by (n.hi * under w) (above w * n.below_by) e;
        let _ : {u : unit | above w * n.below_by * e = e * above w * n.below_by && n.lo * under w * e = n.lo * (e * under w) && n.hi * under w * e = n.hi * (e * under w)} = () in ())

let rec (line_among @ total) (first : line list) (k : line) (rest : {r : line list | not (bad_line (with_both first k r))}) : {u : unit | 0Z < k.m && 0Z < k.d && not (bad_line (without first rest))} =
  with_both_def first k rest; without_def first rest; bad_line_def (with_both first k rest); off_def 1Z k.m 1_000_000_000Z; off_def 1Z k.d 1_000_000_000Z;
  match first with [] -> bad_line_def ({ back = not k.back; m = k.m; c = k.c; d = k.d } :: rest) | _ :: r -> line_among r k rest; bad_line_def (without first rest)
let (undone_answer @ total) (s : scale) (x : t option) (n : limits option) (first : line list) (k : line)
    (rest : {r : line list | is_asked (Value (s, { x; lines = with_both first k r; limits = n })) && is_asked (Value (s, { x; lines = without first r; limits = n }))}) :
    {u : unit | let v = { x; lines = with_both first k rest; limits = n } in let w = { x; lines = without first rest; limits = n } in answer (Value (s, v)) === answer (Value (s, w)) && above v * under w = above w * under v} =
  let v = { x; lines = with_both first k rest; limits = n } in let w = { x; lines = without first rest; limits = n } in
  asked_is (Value (s, v)); asked_is (Value (s, w)); is_sound_def (Value (s, v)); scale_of_def (Value (s, v)); bands_of_def (Value (s, v)); scale_up s; one_band_is v; line_among first k rest; forth_and_back s x n first k rest;
  answer_def (Value (s, v)); answer_def (Value (s, w)); figures_def (Value (s, v)); figures_def (Value (s, w))

(* {1 The root} *)

(* A modified index is worked out from the whole number r with (r - 1)^2 < s <= r^2. *)
let (root_between_squares @ total) (s : {s : t | 0Z <= s}) : {u : unit | let r = root s in 0Z <= r && s <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < s)} = root_told s

(* {1 The difference of native/images}  Two stored numbers without tests, lines and limits, in millionths, give the value that is proved there. *)

let[@def] stored (kind : kind) (zeroed : bool) (x : t option) (y : t option) : question =
  Pair { kind; strict = true; zeroed; index_scale = { a = 1_000_000Z; b = 1Z }; index_tests = []; p = { x; lines = []; limits = None }; q = { x = y; lines = []; limits = None } }
let (stored_value @ total) (x : t) : {u : unit | let v = { x = Some x; lines = []; limits = None } in above v = x && under v = 1Z && not (no_value v) && not (no_place v)} =
  let v = { x = Some x; lines = []; limits = None } in above_def v; under_def v; no_value_def v; no_place_def v; too_low_def v; too_high_def v; slope_def []; shift_def []; base_def []
let (as_in_images @ total) (zeroed : bool) (x : t option) (y : {y : t option | is_asked (stored Difference zeroed x y)}) :
    {u : unit | value_in (answer (stored Difference zeroed x y)) === Value_spec.difference (if zeroed then 1Z else 0Z) x y} =
  stored_def Difference zeroed x y;
  match stored Difference zeroed x y with
  | Pair i ->
    let p = i.p in let q = i.q in let s = i.index_scale in
    Value_spec.difference_def (if zeroed then 1Z else 0Z) x y; index_is i; index_answer_def i; pair_is i; two_bands_are p q; no_value_def p; no_value_def q;
    trouble_def [] true (pair i); clear_reason_def []; some_missing_def []; all_allowed_def []; ways_are (pair i); let why = trouble [] true (pair i) in lost_def why; missing_def why;
    (match x, y with
      | Some x, Some y ->
        stored_value x; stored_value y; one_band_def p; one_band_def q; some_below_zero_def (pair i); some_below_zero_def [ one_band q ]; some_below_zero_def [];
        fraction_is p; fraction_is q; let f = fraction_at p in let h = fraction_at q in fraction_at_def p; fraction_at_def q; apart_def f h; together_def f h;
        index_of_def Difference f h zeroed s; quotient_def (x - y) (x + y) zeroed s; by_zero_def zeroed; scaled_def (x - y) (x + y) s; given_def (scaled (x - y) (x + y) s); known_def (scaled (x - y) (x + y) s)
      | _ -> ())
  | _ -> ()

(* {1 What lean/Asked.lean asks for}  A figure of [kernel] and one of [modified] come from numbers for which the theorems there hold: these are their premises. *)

let[@def] is_kernel (i : index) (k : t) : bool =
  let s = i.index_scale in let top = less i.p i.q in let low = plus_ i.p i.q in
  low <> 0Z && 1Z <= s.a && s.a <= 1_000_000_000Z && 1Z <= s.b && s.b <= 1_000_000_000Z && k = Tanh_spec.low_figure top low s.a s.b && k = Tanh_spec.high_figure top low s.a s.b
let[@def] is_undecided (i : index) : bool =
  let s = i.index_scale in let top = less i.p i.q in let low = plus_ i.p i.q in
  low <> 0Z && 1Z <= s.a && s.a <= 1_000_000_000Z && 1Z <= s.b && s.b <= 1_000_000_000Z && Tanh_spec.low_figure top low s.a s.b <> Tanh_spec.high_figure top low s.a s.b
let[@def] is_rooted (i : index) (k : t) : bool =
  let s = i.index_scale in let g = both_low i.p i.q in
  0Z < s.a && 0Z < s.b && 0Z < g && 0Z <= square i.p i.q && Root_plain.is_largest s.a s.b (wide i.p i.q) g (square i.p i.q) k
let (clear_way @ total) (i : {i : index | is_asked (Pair i) && trouble i.index_tests i.strict (pair i) = 0Z}) :
    {u : unit | index_answer i === index_of i.kind (fraction_at i.p) (fraction_at i.q) i.zeroed i.index_scale && 0Z < under i.p && 0Z < under i.q && not (bad_scale i.index_scale)} =
  let p = i.p in let q = i.q in asked_is (Pair i); is_sound_def (Pair i); scale_of_def (Pair i); bands_of_def (Pair i); pair_is i; two_bands_are p q; index_answer_def i;
  trouble_def i.index_tests i.strict (pair i); ways_are (pair i); fraction_is p; fraction_is q; under_def p; under_def q; base_up p.lines; base_up q.lines
let (for_lean @ total) (i : {i : index | is_asked (Pair i)}) :
    {u : unit | match i.kind, value_in (answer (Pair i)) with
      | Kernel, Some k -> reason_in (answer (Pair i)) = 6Z || is_kernel i k
      | Kernel, None -> reason_in (answer (Pair i)) <> 8Z || is_undecided i
      | Modified, Some k -> is_rooted i k
      | _ -> true} =
  ghost_ (let p = i.p in let q = i.q in let s = i.index_scale in let why = trouble i.index_tests i.strict (pair i) in
  index_is i; index_answer_def i; lost_def why; missing_def why;
  if why <> 0Z then begin trouble_def i.index_tests i.strict (pair i); clear_reason_def i.index_tests end
  else begin
    clear_way i; scale_up s; let f = fraction_at p in let h = fraction_at q in index_of_def i.kind f h i.zeroed s; fraction_at_def p; fraction_at_def q; apart_def f h; together_def f h; less_def p q; plus__def p q;
    match i.kind with
    | Kernel ->
      let top = less p q in let low = plus_ p q in kernel_def top low i.zeroed s; by_zero_def i.zeroed; let k = Tanh_spec.low_figure top low s.a s.b in given_def k; known_def k; lost_def 8Z; missing_def 8Z; is_kernel_def i k; is_undecided_def i
    | Modified ->
      modified_is p q s; missing_def 7Z; both_low_def p q; more_than_0 (under p) (under q); (match (index_of i.kind f h i.zeroed s).v with Some k -> is_rooted_def i k | None -> ())
    | _ -> () end)
(* The numbers in [is_kernel] and [is_rooted] are those of root_plain.ml, of which lean/ says what they stand for. The numbers below both values are above 0. *)
let (of_two_bands @ total) (i : {i : index | is_asked (Pair i)}) :
    {u : unit | let p = above i.p in let s = under i.p in let q = above i.q in let r = under i.q in
      0Z < s && 0Z < r && less i.p i.q = Root_plain.top_less p s q r && plus_ i.p i.q = Root_plain.top_plus p s q r && wide i.p i.q = Root_plain.top_wide p s r
      && both_low i.p i.q = Root_plain.low_both s r && square i.p i.q = Root_plain.top_square p s q r} =
  let v = i.p in let w = i.q in let p = above v in let s = under v in let q = above w in let r = under w in
  asked_is (Pair i); is_sound_def (Pair i); bands_of_def (Pair i); two_bands_are v w; under_def v; under_def w; base_up v.lines; base_up w.lines;
  less_def v w; plus__def v w; wide_def v w; both_low_def v w; square_def v w;
  Root_plain.top_less_def p s q r; Root_plain.top_plus_def p s q r; Root_plain.top_wide_def p s r; Root_plain.low_both_def s r; Root_plain.top_square_def p s q r

(* {1 Lines}  The answer to the words of a question is that to the question. *)

let[@def] reply_to (n : question) : t option list = Question_spec.reply (written n)
let (replied @ total) (n : question) : {u : unit | reply_to n === answer n} = reply_to_def n; Reading_laws.written_is_read n; Rule_laws.with_question (written n) n []
