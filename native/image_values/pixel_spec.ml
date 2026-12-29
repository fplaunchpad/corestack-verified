(* Sections 2 to 5 of rule_5.md: is the pixel clear, the value of a band, an index and a weighted sum. Definition, and also the code.
   Fractions are two whole numbers, the lower one above 0. Nothing is rounded but the answer. *)
open Bigint
open Word_spec
open Cell_spec
open Asked_spec

(* {1 Bits}  The number that has a bit where both have it, of the last [n] bits. *)
let[@def] rec both (v : t) (w : t) (n : t) : t =
  if n <= 0Z then 0Z else (if v mod 2Z = 1Z && w mod 2Z = 1Z then 1Z else 0Z) + 2Z * both (v / 2Z) (w / 2Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] part_of (t : test) : t option = match t.quality with Some v -> Some (both v t.mask 16Z) | None -> None
let[@def] rec is_among (v : t) (l : t list) : bool = match l with [] -> false | u :: r -> u = v || is_among v r
let[@def] rec some_missing (l : test list) : bool = match l with [] -> false | t :: r -> (match part_of t with None -> true | Some _ -> some_missing r)
let[@def] rec all_allowed (l : test list) : bool = match l with [] -> true | t :: r -> (match part_of t with None -> true | Some v -> is_among v t.allowed) && all_allowed r
(* 0 when the pixel is clear. *)
let[@def] clear_reason (l : test list) : t = if some_missing l then 1Z else if all_allowed l then 0Z else 2Z
let[@def] rec parts (l : test list) : t option list = match l with [] -> [] | t :: r -> part_of t :: parts r

(* {1 The value of a band} *)

type fraction = { top : t; low : t }
type got = Got of fraction | Lost of t
let[@def] through (y : fraction) (l : line) : fraction =
  if l.back then { top = l.d * y.top - l.c * y.low; low = l.m * y.low } else { top = l.m * y.top + l.c * y.low; low = l.d * y.low }
let[@def] rec through_all (y : fraction) (l : line list) : fraction = match l with [] -> y | k :: r -> through_all (through y k) r
let[@def] is_within (y : fraction) (n : limits option) : bool =
  match n with None -> true | Some n -> n.lo * y.low <= y.top * n.below_by && y.top * n.below_by <= n.hi * y.low
let[@def] value_of (v : band) : got =
  match v.x with None -> Lost 3Z | Some x -> let y = through_all { top = x; low = 1Z } v.lines in if is_within y v.limits then Got y else Lost 4Z

(* {1 Answers}  A number or the mark, and a reason. The lower number of [scaled] may be below 0, but not 0. *)

let[@def] scaled (top : t) (low : t) (s : scale) : t = if low < 0Z then nearest (s.a * (0Z - top)) (s.b * (0Z - low)) else nearest (s.a * top) (s.b * low)
let[@def] lost (why : t) : cell = missing why
let[@def] given (v : t) : cell = known v
(* The number under the fraction is 0. *)
let[@def] by_zero (zeroed : bool) : cell = { v = (if zeroed then Some 0Z else None); why = 6Z }
let[@def] quotient (top : t) (low : t) (zeroed : bool) (s : scale) : cell = if low = 0Z then by_zero zeroed else given (scaled top low s)

(* {1 Two bands} *)

(* p - q and p + q, both over the product of the lower numbers. *)
let[@def] apart (p : fraction) (q : fraction) : t = p.top * q.low - q.top * p.low
let[@def] together (p : fraction) (q : fraction) : t = p.top * q.low + q.top * p.low
let[@def] shared (p : fraction) (q : fraction) : t = p.low * q.low
(* 2 p + 1 and the number under the root, over [shared] and its square. *)
let[@def] doubled (p : fraction) (q : fraction) : t = (2Z * p.top + p.low) * q.low
let[@def] under_root (p : fraction) (q : fraction) : t = doubled p q * doubled p q - 8Z * (apart p q * shared p q)
(* The smallest whole number whose square is at least [s]. *)
let[@def] root (s : t) : t = Value_spec.root_between s (-1Z) (s + 1Z)
let[@def] modified (p : fraction) (q : fraction) (s : scale) : cell =
  let u = under_root p q in
  if u < 0Z then lost 7Z else given ((s.a * doubled p q + s.b * shared p q - root (s.a * s.a * u)) / (2Z * (s.b * shared p q)))
let[@def] kernel (top : t) (low : t) (zeroed : bool) (s : scale) : cell =
  if low = 0Z then by_zero zeroed
  else let k = Tanh_spec.low_figure top low s.a s.b in if k = Tanh_spec.high_figure top low s.a s.b then given k else lost 8Z
let[@def] index_of (k : kind) (p : fraction) (q : fraction) (zeroed : bool) (s : scale) : cell =
  match k with
  | Difference -> quotient (apart p q) (together p q) zeroed s
  | Soil -> quotient (3Z * apart p q) (2Z * together p q + shared p q) zeroed s
  | Modified -> modified p q s
  | Kernel -> kernel (apart p q) (together p q) zeroed s

(* {1 What stands in the way}  Of any bands: 3 before 4 before 5. *)

let[@def] rec has_reason (why : t) (l : weighted list) : bool = match l with [] -> false | k :: r -> (match value_of k.of_band with Lost n -> n = why | Got _ -> false) || has_reason why r
let[@def] rec has_negative (l : weighted list) : bool = match l with [] -> false | k :: r -> (match value_of k.of_band with Lost _ -> false | Got y -> y.top < 0Z) || has_negative r
let[@def] trouble (tests : test list) (strict : bool) (l : weighted list) : t =
  let why = clear_reason tests in
  if why <> 0Z then why else if has_reason 3Z l then 3Z else if has_reason 4Z l then 4Z else if strict && has_negative l then 5Z else 0Z
let[@def] fraction_of (v : band) : fraction = match value_of v with Got y -> y | Lost _ -> { top = 0Z; low = 1Z }
let[@def] pair (i : index) : weighted list = [ { w = 1Z; of_band = i.p }; { w = 1Z; of_band = i.q } ]
let[@def] index_answer (i : index) : cell =
  let why = trouble i.index_tests i.strict (pair i) in if why <> 0Z then lost why else index_of i.kind (fraction_of i.p) (fraction_of i.q) i.zeroed i.index_scale

(* {1 A weighted sum} *)

let[@def] rec added (y : fraction) (l : weighted list) : fraction =
  match l with [] -> y | k :: r -> let v = fraction_of k.of_band in added { top = y.top * v.low + k.w * v.top * y.low; low = y.low * v.low } r
let[@def] sum_answer (s : sum) : cell =
  let why = trouble s.sum_tests s.sum_strict s.bands in
  if why <> 0Z then lost why else let y = added { top = s.plus; low = 1Z } s.bands in given (scaled y.top (s.over_all * y.low) s.sum_scale)

(* {1 Asked alone} *)

let[@def] value_answer (s : scale) (v : band) : cell = match value_of v with Lost why -> lost why | Got y -> given (scaled y.top y.low s)

(* {1 Refusals}  Whether each part is in its range. *)

let[@def] in_ (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] in_or_missing (low : t) (v : t option) (high : t) : bool = match v with None -> true | Some v -> in_ low v high
let[@def] rec numbers_in (l : t list) : bool = match l with [] -> true | v :: r -> in_ 0Z v 65_535Z && numbers_in r
let[@def] rec tests_sized (l : test list) : bool = match l with [] -> true | t :: r -> in_ 1Z (many_numbers t.allowed) 16Z && tests_sized r
let[@def] rec tests_in (l : test list) : bool = match l with [] -> true | t :: r -> in_or_missing 0Z t.quality 65_535Z && in_ 0Z t.mask 65_535Z && numbers_in t.allowed && tests_in r
let[@def] rec lines_in (l : line list) : bool =
  match l with [] -> true | k :: r -> in_ 1Z k.m 1_000_000_000Z && in_ (-1_000_000_000_000Z) k.c 1_000_000_000_000Z && in_ 1Z k.d 1_000_000_000Z && lines_in r
let[@def] limits_in (n : limits option) : bool =
  match n with None -> true | Some n -> in_ (-1_000_000_000_000Z) n.lo 1_000_000_000_000Z && in_ (-1_000_000_000_000Z) n.hi 1_000_000_000_000Z && n.lo <= n.hi && in_ 1Z n.below_by 1_000_000_000Z
let[@def] scale_in (s : scale) : bool = in_ 1Z s.a 1_000_000_000Z && in_ 1Z s.b 1_000_000_000Z
let[@def] rec bands_sized (l : weighted list) : bool = match l with [] -> true | k :: r -> many_lines k.of_band.lines <= 3Z && bands_sized r
let[@def] rec values_in (l : weighted list) : bool = match l with [] -> true | k :: r -> in_or_missing (-1_000_000_000Z) k.of_band.x 1_000_000_000Z && values_in r
let[@def] rec all_lines_in (l : weighted list) : bool = match l with [] -> true | k :: r -> lines_in k.of_band.lines && all_lines_in r
let[@def] rec all_limits_in (l : weighted list) : bool = match l with [] -> true | k :: r -> limits_in k.of_band.limits && all_limits_in r
let[@def] rec weights_in (l : weighted list) : bool = match l with [] -> true | k :: r -> in_ (-1_000_000_000Z) k.w 1_000_000_000Z && weights_in r

(* 11 Size, 12 Test, 13 Value, 14 Line, 15 Limits, 16 Weight and 17 Scale, the first that holds, and 0 for none. *)
let[@def] refusal (counted : bool) (tests : test list) (l : weighted list) (weighed : bool) (s : scale) : t =
  if not (counted && many_tests tests <= 4Z && tests_sized tests && bands_sized l) then 11Z
  else if not (tests_in tests) then 12Z else if not (values_in l) then 13Z else if not (all_lines_in l) then 14Z else if not (all_limits_in l) then 15Z
  else if not weighed then 16Z else if not (scale_in s) then 17Z else 0Z
let[@def] unscaled (u : unit) : scale = { a = 1Z; b = 1Z }
let[@def] refusal_of (n : question) : t =
  match n with
  | Clear t -> refusal true t [] true (unscaled ())
  | Value (s, v) -> refusal true [] [ { w = 1Z; of_band = v } ] true s
  | Pair i -> refusal true i.index_tests (pair i) true i.index_scale
  | Sum s -> refusal (in_ 1Z (many_bands s.bands) 8Z) s.sum_tests s.bands (weights_in s.bands && in_ (-1_000_000_000_000Z) s.plus 1_000_000_000_000Z && in_ 1Z s.over_all 1_000_000_000Z) s.sum_scale

(* {1 The answer to a question} *)

let[@def] figures (n : question) : t option list =
  match n with
  | Clear t -> Some (clear_reason t) :: parts t
  | Value (s, v) -> put (value_answer s v) []
  | Pair i -> put (index_answer i) []
  | Sum s -> put (sum_answer s) []
let[@def] answer (n : question) : t option list = let why = refusal_of n in if why <> 0Z then refuse why else Some 0Z :: figures n
