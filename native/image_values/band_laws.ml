(* The value of a band, the rounding and the root: both statements say the same. *)
open Bigint
open Word_spec
open Cell_spec
open Plain
open Asked_spec
open Pixel_spec
open Plain_values

(* {1 The lines of a band} *)

let (step_is @ total) (y : fraction) (k : line) : {u : unit | let z = through y k in z.top = times k * y.top + more k * y.low && z.low = by k * y.low} =
  through_def y k; times_def k; more_def k; by_def k
let (joined @ total) (f : t) (g : t) (s : t) (h : t) (b : t) (x : t) (z : t) :
    {u : unit | s * (f * x + g * z) + h * (b * z) = f * s * x + (g * s + b * h) * z} = ()
let (thrice @ total) (b : t) (c : t) (z : t) : {u : unit | c * (b * z) = b * c * z} = ()
let rec (through_is @ total) (y : fraction) (l : line list) : {u : unit | let z = through_all y l in z.top = slope l * y.top + shift l * y.low && z.low = base l * y.low} =
  through_all_def y l; slope_def l; shift_def l; base_def l;
  match l with
  | [] -> ()
  | k :: r -> let z = through y k in step_is y k; through_is z r; joined (times k) (more k) (slope r) (shift r) (by k) y.top y.low; thrice (by k) (base r) y.low
(* A line in its range has a number above 0 below. *)
let (more_than_0 @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let rec (base_up @ total) (l : {l : line list | not (bad_line l)}) : {u : unit | 0Z < base l} =
  base_def l; bad_line_def l; match l with [] -> () | k :: r -> base_up r; by_def k; off_def 1Z k.m 1_000_000_000Z; off_def 1Z k.d 1_000_000_000Z; more_than_0 (by k) (base r)

let[@def] fraction_at (v : band) : fraction = { top = above v; low = under v }
let (value_is @ total) (v : band) :
    {u : unit | (match value_of v with Lost why -> (if no_value v then why = 3Z else no_place v && why = 4Z) | Got y -> not (no_value v) && not (no_place v) && y === fraction_at v)} =
  value_of_def v; no_value_def v; no_place_def v; above_def v; under_def v; fraction_at_def v; too_low_def v; too_high_def v;
  match v.x with None -> () | Some x -> through_is { top = x; low = 1Z } v.lines; is_within_def (fraction_at v) v.limits
let (fraction_is @ total) (v : {v : band | not (no_value v) && not (no_place v)}) : {u : unit | fraction_of v === fraction_at v} = value_is v; fraction_of_def v

(* {1 Rounding} *)

let (larger_by @ total) (x : t) (y : t) (c : {c : t | 0Z < c}) : {u : unit | (x < y) === (x * c < y * c)} =
  let _ : {u : unit | y * c - x * c = (y - x) * c} = () in if x < y then more_than_0 (y - x) c else if y < x then more_than_0 (x - y) c else ()
let (stretched @ total) (p : t) (q : t) (r : t) (c : {c : t | 0Z < c}) : {u : unit | is_nearest (p * c) (q * c) r === is_nearest p q r} =
  is_nearest_def (p * c) (q * c) r; is_nearest_def p q r; larger_by (2Z * p - q) (2Z * (r * q)) c; larger_by (2Z * p + q) (2Z * (r * q)) c;
  let _ : {u : unit | (2Z * p - q) * c = 2Z * (p * c) - q * c && (2Z * p + q) * c = 2Z * (p * c) + q * c && 2Z * (r * q) * c = 2Z * (r * (q * c))} = () in ()
let (turned @ total) (s : t) (x : t) (y : t) : {u : unit | s * (0Z - x) * (0Z - y) = s * (x * y)} = ()
let (kept_sign @ total) (s : t) (x : t) (y : t) : {u : unit | s * x * y = s * (x * y)} = ()
let (scaled_is @ total) (top : t) (low : {l : t | l <> 0Z}) (s : {s : scale | 0Z < s.a && 0Z < s.b}) : {u : unit | is_rounded top low s (scaled top low s)} =
  let r = scaled top low s in scaled_def top low s; is_rounded_def top low s r;
  if low < 0Z then begin
    let c = 0Z - low in let p = s.a * (0Z - top) in let q = s.b * (0Z - low) in
    more_than_0 s.b c; Place_laws.nearest_is p q; stretched p q r c; turned s.a top low; turned s.b low low end
  else begin let p = s.a * top in let q = s.b * low in more_than_0 s.b low; Place_laws.nearest_is p q; stretched p q r low; kept_sign s.a top low; kept_sign s.b low low end
let (rounded_one @ total) (top : t) (low : t) (s : scale) (v : {v : t | is_rounded top low s v}) (w : {w : t | is_rounded top low s w}) : {u : unit | v = w} =
  is_rounded_def top low s v; is_rounded_def top low s w; Place_laws.nearest_one (s.a * (top * low)) (s.b * (low * low)) v w

(* {1 The root} *)

let (root_told @ total) (s : {s : t | 0Z <= s}) : {u : unit | let r = root s in 0Z <= r && s <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < s)} =
  root_def s; let _ : {u : unit | (s + 1Z) * (s + 1Z) = s * s + 2Z * s + 1Z && 0Z <= s * s} = () in Value_laws.root_is s (-1Z) (s + 1Z)
(* The whole numbers that the root of [s] leaves room for: the largest k with root <= up - 2 k g. *)
let (floor_is @ total) (up : t) (r : t) (g : {g : t | 0Z < g}) : {u : unit | let k = (up - r) / (2Z * g) in r <= up - 2Z * k * g && up - 2Z * k * g - 2Z * g < r} =
  ghost_ (let k = (up - r) / (2Z * g) in let _ : {u : unit | 2Z * g * k <= up - r && up - r < 2Z * g * k + 2Z * g} = () in let _ : {u : unit | 2Z * g * k = 2Z * k * g} = () in ())
(* [r] is the smallest whole number whose square is at least [e], and it lies between two others. *)
let (between @ total) (e : t) (r : {r : t | 0Z <= r && e <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < e)}) (this : {n : t | r <= n}) (next : {n : t | n < r}) :
    {u : unit | 0Z <= this && e <= this * this && not (0Z <= next && e <= next * next)} =
  Value_laws.squares r this; if 0Z <= next then Value_laws.squares next (r - 1Z) else ()
let (goes_on @ total) (e : t) (this : {n : t | 0Z <= n && e <= n * n}) (d : {d : t | 0Z <= d}) : {u : unit | 0Z <= this + d && e <= (this + d) * (this + d)} = Value_laws.squares this (this + d)
(* What follows is about the numbers of root_plain.ml. *)
let (turn_is @ total) (a : t) (b : t) (d : t) (g : t) (k : t) :
    {u : unit | let h = b * g in let up = a * d + h in Root_plain.turn a b d g k = up - 2Z * k * h && Root_plain.turn a b d g (k + 1Z) = up - 2Z * k * h - 2Z * h} =
  ghost_ (Root_plain.turn_def a b d g k; Root_plain.turn_def a b d g (k + 1Z); let h = b * g in let _ : {u : unit | (2Z * k - 1Z) * h = 2Z * k * h - h && (2Z * (k + 1Z) - 1Z) * h = 2Z * k * h + h} = () in ())
let (chosen @ total) (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) (e : {e : t | e = a * a * u})
    (r : {r : t | 0Z <= r && e <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < e) && r <= Root_plain.turn a b d g k && Root_plain.turn a b d g (k + 1Z) < r}) : {w : unit | Root_plain.is_largest a b d g u k} =
  Root_plain.is_largest_def a b d g u k; Root_plain.up_to_def a b d g u k; Root_plain.up_to_def a b d g u (k + 1Z); between e r (Root_plain.turn a b d g k) (Root_plain.turn a b d g (k + 1Z))
let (square_up @ total) (a : {a : t | 0Z < a}) (v : {v : t | 0Z <= v}) : {u : unit | 0Z <= a * a * v} = more_than_0 a a; if v = 0Z then () else more_than_0 (a * a) v
let (largest_told @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) (d : t) (g : {g : t | 0Z < g}) (u : {u : t | 0Z <= u}) :
    {w : unit | Root_plain.is_largest a b d g u ((a * d + b * g - root (a * a * u)) / (2Z * (b * g)))} =
  ghost_ (let e = a * a * u in square_up a u; root_told e; more_than_0 b g; let r = root e in let h = b * g in let up = a * d + h in let k = (up - r) / (2Z * h) in
  floor_is up r h; turn_is a b d g k; chosen a b d g u k e r)
let (apart_by @ total) (l : t) (k : t) (g : {g : t | 0Z < g}) : {u : unit | (2Z * l - 1Z) * g - (2Z * (k + 1Z) - 1Z) * g = 2Z * ((l - k - 1Z) * g) && (l <= k || 0Z <= 2Z * ((l - k - 1Z) * g))} =
  if k + 1Z < l then more_than_0 (l - k - 1Z) g else ()
let (goes_down @ total) (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) (l : {l : t | k < l && 0Z < b * g && Root_plain.up_to a b d g u l}) : {w : unit | Root_plain.up_to a b d g u (k + 1Z)} =
  Root_plain.up_to_def a b d g u l; Root_plain.up_to_def a b d g u (k + 1Z); Root_plain.turn_def a b d g l; Root_plain.turn_def a b d g (k + 1Z);
  apart_by l k (b * g); goes_on (a * a * u) (Root_plain.turn a b d g l) (2Z * ((l - k - 1Z) * (b * g)))
let (largest_one @ total) (a : t) (b : t) (d : t) (g : {g : t | 0Z < b * g}) (u : t) (k : {k : t | Root_plain.is_largest a b d g u k}) (l : {l : t | Root_plain.is_largest a b d g u l}) : {w : unit | k = l} =
  Root_plain.is_largest_def a b d g u k; Root_plain.is_largest_def a b d g u l; if k < l then goes_down a b d g u k l else if l < k then goes_down a b d g u l k else ()

let (parts_are_those @ total) (p : band) (q : band) :
    {u : unit | let f = fraction_at p in let h = fraction_at q in under_root f h = square p q && doubled f h = wide p q && shared f h = both_low p q} =
  let f = fraction_at p in let h = fraction_at q in
  fraction_at_def p; fraction_at_def q; under_root_def f h; doubled_def f h; shared_def f h; apart_def f h; square_def p q; less_def p q; wide_def p q; both_low_def p q
let (modified_is @ total) (p : band) (q : band) (s : {s : scale | 0Z < s.a && 0Z < s.b && 0Z < under p && 0Z < under q}) :
    {u : unit | let c = modified (fraction_at p) (fraction_at q) s in
      if square p q < 0Z then c === missing 7Z else (match c.v with Some k -> c.why = 0Z && Root_plain.is_largest s.a s.b (wide p q) (both_low p q) (square p q) k | None -> false)} =
  modified_def (fraction_at p) (fraction_at q) s; lost_def 7Z; parts_are_those p q; let u = square p q in
  if u < 0Z then ()
  else begin
    let d = wide p q in let g = both_low p q in both_low_def p q; more_than_0 (under p) (under q); ghost_ (largest_told s.a s.b d g u);
    let k = (s.a * d + s.b * g - root (s.a * s.a * u)) / (2Z * (s.b * g)) in given_def k; known_def k end
