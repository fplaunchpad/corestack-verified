(* Sections 2 to 5 of rule_5.md a second time: what is right for a question. Of the definition only the types of asked_spec.ml are used, that is the question itself,
   and for the tanh the two figures of tanh_spec.ml, whose meaning is said and proved in lean/, as is that of root_plain.ml. A fraction is not worked out step by step here: the lines of
   a band are put together from the last one on to one line, (slope x + shift) / base. [a] are the values of an answer. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec

(* {1 Bits} *)

let[@def] odd (v : t) : bool = v mod 2Z = 1Z
(* Of the last [n] bits, [r] has those that [v] and [w] have. *)
let[@def] rec bits_of_both (v : t) (w : t) (r : t) (n : t) : bool = n <= 0Z || ((if odd v && odd w then odd r else not (odd r)) && bits_of_both (v / 2Z) (w / 2Z) (r / 2Z) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] is_part (k : test) (r : t option) : bool =
  match k.quality, r with None, None -> true | Some v, Some r -> 0Z <= r && r < 65_536Z && bits_of_both v k.mask r 16Z | _ -> false
let[@def] rec are_parts (l : test list) (r : t option list) : bool = match l, r with [], [] -> true | k :: l, v :: r -> is_part k v && are_parts l r | _ -> false
(* One of the numbers [l] is the part of the test. *)
let[@def] rec has_part (k : test) (l : t list) : bool = match l with [] -> false | u :: r -> has_part k r || is_part k (Some u)
let[@def] is_unknown (k : test) : bool = match k.quality with None -> true | Some _ -> false
let[@def] rec some_unknown (l : test list) : bool = match l with [] -> false | k :: r -> some_unknown r || is_unknown k
let[@def] rec some_forbidden (l : test list) : bool = match l with [] -> false | k :: r -> some_forbidden r || (not (is_unknown k) && not (has_part k k.allowed))
let[@def] state (l : test list) : t = if some_unknown l then 1Z else if some_forbidden l then 2Z else 0Z

(* {1 The value of a band}  What a line does: y becomes (times y + more) / by. *)

let[@def] times (k : line) : t = if k.back then k.d else k.m
let[@def] more (k : line) : t = if k.back then 0Z - k.c else k.c
let[@def] by (k : line) : t = if k.back then k.m else k.d
let[@def] rec slope (l : line list) : t = match l with [] -> 1Z | k :: r -> times k * slope r
let[@def] rec base (l : line list) : t = match l with [] -> 1Z | k :: r -> by k * base r
let[@def] rec shift (l : line list) : t = match l with [] -> 0Z | k :: r -> more k * slope r + by k * shift r

(* The value of a band is above v / base; 0 when there is none. *)
let[@def] above (v : band) : t = match v.x with None -> 0Z | Some x -> slope v.lines * x + shift v.lines
let[@def] under (v : band) : t = base v.lines
let[@def] too_low (v : band) : bool = match v.limits with None -> false | Some n -> above v * n.below_by < n.lo * under v
let[@def] too_high (v : band) : bool = match v.limits with None -> false | Some n -> n.hi * under v < above v * n.below_by
let[@def] no_value (v : band) : bool = match v.x with None -> true | Some _ -> false
let[@def] no_place (v : band) : bool = not (no_value v) && (too_low v || too_high v)

(* {1 Figures}  [v] is the whole number nearest to top / low times a / b, for a lower number above or below 0 but not 0: top / low is top low / low^2. *)

let[@def] is_rounded (top : t) (low : t) (s : scale) (v : t) : bool = is_nearest (s.a * (top * low)) (s.b * (low * low)) v
(* An answer of a value and a reason behind the 0. *)
let[@def] says_value (a : t option list) (v : t) : bool = match a with [ _; Some w; Some why ] -> why = 0Z && w = v | _ -> false
let[@def] says_none (a : t option list) (reason : t) : bool = match a with [ _; None; Some why ] -> why = reason | _ -> false
let[@def] says_rounded (a : t option list) (top : t) (low : t) (s : scale) : bool = match a with [ _; Some w; Some why ] -> why = 0Z && is_rounded top low s w | _ -> false
let[@def] says_by_zero (a : t option list) (zeroed : bool) : bool = match a with [ _; v; Some why ] -> why = 6Z && (match v with Some w -> zeroed && w = 0Z | None -> not zeroed) | _ -> false

(* {1 Two bands}  Their values are P / Q and R / S. *)

let[@def] less (p : band) (q : band) : t = above p * under q - above q * under p
let[@def] plus_ (p : band) (q : band) : t = above p * under q + above q * under p
(* 2 p + 1 is [wide] / [both_low], and the number under the root is [square] / [both_low]^2. *)
let[@def] wide (p : band) (q : band) : t = (2Z * above p + under p) * under q
let[@def] both_low (p : band) (q : band) : t = under p * under q
let[@def] square (p : band) (q : band) : t = wide p q * wide p q - 8Z * (less p q * both_low p q)
let[@def] index_said (i : index) (a : t option list) : bool =
  let p = i.p in let q = i.q in let s = i.index_scale in
  match i.kind with
  | Difference -> if plus_ p q = 0Z then says_by_zero a i.zeroed else says_rounded a (less p q) (plus_ p q) s
  | Soil -> let low = 2Z * plus_ p q + under p * under q in if low = 0Z then says_by_zero a i.zeroed else says_rounded a (3Z * less p q) low s
  | Modified -> if square p q < 0Z then says_none a 7Z else (match a with [ _; Some k; Some why ] -> why = 0Z && Root_plain.is_largest s.a s.b (wide p q) (both_low p q) (square p q) k | _ -> false)
  | Kernel ->
    if plus_ p q = 0Z then says_by_zero a i.zeroed
    else (let first = Tanh_spec.low_figure (less p q) (plus_ p q) s.a s.b in let last = Tanh_spec.high_figure (less p q) (plus_ p q) s.a s.b in
      if first = last then says_value a first else says_none a 8Z)

(* {1 What stands in the way} *)

let[@def] rec some_no_value (l : weighted list) : bool = match l with [] -> false | k :: r -> some_no_value r || no_value k.of_band
let[@def] rec some_no_place (l : weighted list) : bool = match l with [] -> false | k :: r -> some_no_place r || no_place k.of_band
let[@def] rec some_below_zero (l : weighted list) : bool = match l with [] -> false | k :: r -> some_below_zero r || above k.of_band < 0Z
(* [a] says the first reason that holds, or [says] holds of it. *)
let[@def] unless (why : t) (l : weighted list) (strict : bool) (says : bool) (a : t option list) : bool =
  if why <> 0Z then says_none a why else if some_no_value l then says_none a 3Z else if some_no_place l then says_none a 4Z else if strict && some_below_zero l then says_none a 5Z else says

(* {1 A weighted sum}  The sum of w v over all bands is [sum_top] / [sum_low]. *)

let[@def] rec sum_low (l : weighted list) : t = match l with [] -> 1Z | k :: r -> under k.of_band * sum_low r
let[@def] rec sum_top (l : weighted list) : t = match l with [] -> 0Z | k :: r -> k.w * above k.of_band * sum_low r + under k.of_band * sum_top r

(* {1 Refusals}  Whether some part is outside its range. *)

let[@def] off (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def] rec some_off (l : t list) : bool = match l with [] -> false | v :: r -> some_off r || off 0Z v 65_535Z
let[@def] rec bad_length (l : test list) : bool = match l with [] -> false | k :: r -> bad_length r || off 1Z (many_numbers k.allowed) 16Z
let[@def] rec bad_test (l : test list) : bool =
  match l with [] -> false | k :: r -> bad_test r || (match k.quality with Some v -> off 0Z v 65_535Z | None -> false) || off 0Z k.mask 65_535Z || some_off k.allowed
let[@def] rec bad_line (l : line list) : bool = match l with [] -> false | k :: r -> bad_line r || off 1Z k.m 1_000_000_000Z || off 1Z k.d 1_000_000_000Z || off (-1_000_000_000_000Z) k.c 1_000_000_000_000Z
let[@def] bad_limits (n : limits option) : bool =
  match n with None -> false | Some n -> n.hi < n.lo || off (-1_000_000_000_000Z) n.lo 1_000_000_000_000Z || off (-1_000_000_000_000Z) n.hi 1_000_000_000_000Z || off 1Z n.below_by 1_000_000_000Z
let[@def] bad_scale (s : scale) : bool = off 1Z s.a 1_000_000_000Z || off 1Z s.b 1_000_000_000Z
let[@def] rec too_many_lines (l : weighted list) : bool = match l with [] -> false | k :: r -> too_many_lines r || 4Z <= many_lines k.of_band.lines
let[@def] rec bad_value (l : weighted list) : bool = match l with [] -> false | k :: r -> bad_value r || (match k.of_band.x with Some v -> off (-1_000_000_000Z) v 1_000_000_000Z | None -> false)
let[@def] rec some_bad_line (l : weighted list) : bool = match l with [] -> false | k :: r -> some_bad_line r || bad_line k.of_band.lines
let[@def] rec some_bad_limits (l : weighted list) : bool = match l with [] -> false | k :: r -> some_bad_limits r || bad_limits k.of_band.limits
let[@def] rec bad_weight (l : weighted list) : bool = match l with [] -> false | k :: r -> bad_weight r || off (-1_000_000_000Z) k.w 1_000_000_000Z

let[@def] checks (size_ : bool) (tests : test list) (l : weighted list) (weight : bool) (scale_ : bool) : check list =
  [ { code = 11Z; holds_ = size_ || 5Z <= many_tests tests || bad_length tests || too_many_lines l }; { code = 12Z; holds_ = bad_test tests }; { code = 13Z; holds_ = bad_value l };
    { code = 14Z; holds_ = some_bad_line l }; { code = 15Z; holds_ = some_bad_limits l }; { code = 16Z; holds_ = weight }; { code = 17Z; holds_ = scale_ } ]
let[@def] one_band (v : band) : weighted = { w = 1Z; of_band = v }
let[@def] checks_of (n : question) : check list =
  match n with
  | Clear t -> checks false t [] false false
  | Value (s, v) -> checks false [] [ one_band v ] false (bad_scale s)
  | Pair i -> checks false i.index_tests [ one_band i.p; one_band i.q ] false (bad_scale i.index_scale)
  | Sum s -> checks (off 1Z (many_bands s.bands) 8Z) s.sum_tests s.bands (bad_weight s.bands || off (-1_000_000_000_000Z) s.plus 1_000_000_000_000Z || off 1Z s.over_all 1_000_000_000Z) (bad_scale s.sum_scale)

(* {1 What is right for a question} *)

let[@def] says_clear (l : test list) (a : t option list) : bool = match a with _ :: Some why :: r -> are_parts l r && why = state l | _ -> false
let[@def] says (n : question) (a : t option list) : bool =
  match n with
  | Clear t -> says_clear t a
  | Value (s, v) -> unless 0Z [ one_band v ] false (says_rounded a (above v) (under v) s) a
  | Pair i -> unless (state i.index_tests) [ one_band i.p; one_band i.q ] i.strict (index_said i a) a
  | Sum s -> unless (state s.sum_tests) s.bands s.sum_strict (says_rounded a (sum_top s.bands + s.plus * sum_low s.bands) (s.over_all * sum_low s.bands) s.sum_scale) a
let[@def] right_for (n : question) (a : t option list) : bool = ends_right true (checks_of n) (says n a) a
