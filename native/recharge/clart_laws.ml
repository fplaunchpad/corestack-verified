(* Section 6: what clart_spec.ml gives out is right by clart_plain.ml, the program gives out just that, and the second statement allows one
   answer only. *)
open Bigint
open Text_spec
open Bytes_spec
open Bytes_laws
open Clart_spec
module B = Bytes_plain
module P = Clart_plain
module View = Vox_string_view

type near = {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 1_000_000_000}

(* {1 A denominator in lowest terms}  n / d has a denominator of at most F = 1.6 10^25 when some number goes into both and d is at most F times
   it. [is_plain] asks the greatest such number only, and these two laws say that this is the same. *)

let[@def] goes (g : t) (a : t) : bool = 1Z <= g && a mod g = 0Z
let (goes_in @ total) (g : {g : t | 1Z <= g}) (q : t) (a : {a : t | a = g * q}) : {u : unit | goes g a && a / g = q} = goes_def g a
let (goes_out @ total) (g : t) (a : {a : t | goes g a}) : {q : t | a = g * q && q = a / g} = goes_def g a; a / g
(* What goes into two numbers goes into what is left when one is taken from the other some times, and the other way round. *)
let (goes_rest @ total) (g : t) (a : t) (b : {b : t | 0Z < b && goes g b}) : {u : unit | goes g (a mod b) === goes g a} =
  goes_def g b; let k = goes_out g b in let q = a / b in let r = a mod b in goes_def g a; goes_def g r;
  let _ : {u : unit | a = b * q + r && b * q = g * (k * q)} = () in
  (if goes g a then begin let m = goes_out g a in let _ : {u : unit | r = g * (m - k * q)} = () in goes_in g (m - k * q) r end else ());
  if goes g r then begin let m = goes_out g r in let _ : {u : unit | a = g * (m + k * q)} = () in goes_in g (m + k * q) a end else ()
let rec (common_goes @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z <= b}) : {u : unit | goes (common a b) a && goes (common a b) b} =
  common_def a b; let g = common a b in
  if b <= 0Z then begin goes_in a 1Z a; goes_in a 0Z b end else begin
    common_def b (a mod b); common_goes b (a mod b); goes_rest g a b end
[@@decreases b]
let rec (common_most @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z <= b}) (g : {g : t | goes g a && goes g b}) : {u : unit | goes g (common a b)} =
  common_def a b; if b <= 0Z then () else begin goes_rest g a b; common_most b (a mod b) g end
[@@decreases b]
(* There is such a number, [g]. *)
let (plain_shown @ total) (n : {n : t | 0Z <= n}) (d : {d : t | 0Z < d && is_plain n d}) : {g : t | goes g n && goes g d && d <= 16_000_000_000_000_000_000_000_000Z * g} =
  is_plain_def n d; finest_def (); common_goes d n; let g = common d n in goes_def g n;
  if d <= finest () then begin goes_def 1Z n; goes_def 1Z d; 1Z end
  else begin let q = ghost_ (goes_out g d) in let _ : {u : unit | g * q <= g * 16_000_000_000_000_000_000_000_000Z} = (let _ : {u : unit | 0Z <= g * (16_000_000_000_000_000_000_000_000Z - q)} = () in ()) in g end
(* When there is one, the greatest one will do. *)
let (plain_only @ total) (n : {n : t | 0Z <= n}) (d : {d : t | 0Z < d}) (g : {g : t | goes g n && goes g d && d <= 16_000_000_000_000_000_000_000_000Z * g}) : {u : unit | is_plain n d} =
  is_plain_def n d; finest_def (); common_goes d n; common_most d n g; let c = common d n in goes_def g n; goes_def c d;
  let k = ghost_ (goes_out g c) in let q = goes_out c d in let f = 16_000_000_000_000_000_000_000_000Z in
  let _ : {u : unit | 1Z <= k} = () in
  let _ : {u : unit | f * g <= f * c} = (let _ : {u : unit | 0Z <= g * (k - 1Z)} = () in ()) in
  let _ : {u : unit | q <= f} = (if q <= f then () else let _ : {u : unit | c <= c * (q - f)} = (let _ : {u : unit | 0Z <= c * (q - f - 1Z)} = () in ()) in ()) in ()

(* {1 The numbers of the file} *)

let[@def] is_sized (b : characters) : bool = Stdlib.( <= ) 0 (count b) && Stdlib.( <= ) (count b) 1_000_000_000 && of_int (count b) = P.pixels b
let (pixel_is @ total) (b : characters) (i : near) :
    {u : unit | let p = of_int i in octet b (spot i) === P.region b p && is_byte (P.region b p) && in_area b i === (P.region b p === 1) && potential b i === P.potential b p && is_byte (P.potential b p)
      && upper_part b i = P.over b p && 0Z <= P.over b p && lower_part b i = P.under b p && 0Z <= P.under b p && is_steep b i === (1Z <= P.under b p)} =
  let p = of_int i in let k = spot i in spot_def i;
  byte_is b k; byte_is b (Stdlib.( + ) k 1); wide_is b (Stdlib.( + ) k 2); wide_is b (Stdlib.( + ) k 18);
  in_area_def b i; potential_def b i; upper_part_def b i; lower_part_def b i; is_steep_def b i; P.region_def b p; P.potential_def b p; P.over_def b p; P.under_def b p

(* {1 Refusals} *)

let rec (marks_are @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) : {u : unit | P.some_mark b (of_int i) === not (all_marks b i)} =
  is_sized_def b; P.some_mark_def b (of_int i); all_marks_def b i;
  if Stdlib.( < ) i (count b) then begin pixel_is b i; marks_right_def b i; marks_are b (Stdlib.( + ) i 1) end else ()
[@@decreases let i : int = i in Stdlib.( - ) 1_000_000_000 i]
let rec (slopes_are @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) : {u : unit | P.some_slope b (of_int i) === not (all_slopes b i)} =
  is_sized_def b; P.some_slope_def b (of_int i); all_slopes_def b i;
  if Stdlib.( < ) i (count b) then begin pixel_is b i; is_slope_def (upper_part b i) (lower_part b i); slopes_are b (Stdlib.( + ) i 1) end else ()
[@@decreases let i : int = i in Stdlib.( - ) 1_000_000_000 i]
let (sized @ total) (b : {b : characters | 0Z <= word b 24 && word b 24 <= 1_000_000_000Z}) : {u : unit | is_sized b} = is_sized_def b; count_def b; whole_def (word b 24); word_is b 24; P.pixels_def b
let (refused_told @ total) (b : characters) : {u : unit | let why = of_int (refusal b) in if why = 0Z then P.is_accepted b && is_sized b else P.is_refused b why} =
  let why = of_int (refusal b) in
  refusal_def b; is_own_def b; P.is_given_def b; P.is_accepted_def b; P.is_refused_def b why; is_mark_def (word b 0); is_mark_def (word b 8);
  P.wrong_def b 1Z; P.wrong_def b 61Z; P.wrong_def b 2Z; P.wrong_def b 62Z; P.wrong_def b 63Z; B.length_def b;
  word_is b 0; word_is b 8; word_is b 16; word_is b 24; P.pixels_def b;
  if 0Z <= word b 24 && word b 24 <= 1_000_000_000Z then begin sized b; is_sized_def b; spot_def (count b); marks_are b 0; slopes_are b 0 end else ()

(* {1 The steepest slope} *)

let[@def] slope_of (h : height) : P.slope = { P.n = h.n; d = h.d }
let rec (steep_sign @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) : {u : unit | let m = steepest b i in 0Z <= m.n && 1Z <= m.d} =
  is_sized_def b; steepest_def b i; if Stdlib.( = ) i 0 then () else begin let k = Stdlib.( - ) i 1 in pixel_is b k; steep_sign b k end
[@@decreases let i : int = i in i]
(* a/x <= b/y and b/y <= c/z. *)
let (chain @ total) (a : t) (x : {x : t | 0Z < x}) (b : t) (y : {y : t | 0Z < y && a * y <= b * x}) (c : t) (z : {z : t | 0Z < z && b * z <= c * y}) : {u : unit | a * z <= c * x} =
  let _ : {u : unit | a * y * z <= b * x * z} = (let _ : {u : unit | 0Z <= (b * x - a * y) * z} = () in ()) in
  let _ : {u : unit | b * z * x <= c * y * x} = (let _ : {u : unit | 0Z <= (c * y - b * z) * x} = () in ()) in
  let _ : {u : unit | y * (a * z) <= y * (c * x)} = () in
  if a * z <= c * x then () else let _ : {u : unit | y <= y * (a * z - c * x)} = (let _ : {u : unit | 0Z <= y * (a * z - c * x - 1Z)} = () in ()) in ()
let rec (none_up @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) (m : {m : height | 0Z < m.d}) (u : {u : unit | (let h = steepest b i in h.n * m.d <= m.n * h.d) && P.none_above b (of_int i) (slope_of m)}) : {u : unit | P.none_above b 0Z (slope_of m)} =
  slope_of_def m;
  if Stdlib.( = ) i 0 then () else begin
    let k = Stdlib.( - ) i 1 in is_sized_def b; steepest_def b i; pixel_is b k; P.counts_def b (of_int k); P.none_above_def b (of_int k) (slope_of m); steep_sign b k;
    let h = steepest b k in let g = ghost_ (steepest b i) in
    if in_area b k && is_steep b k then begin let n = upper_part b k in let d = lower_part b k in
      if h.n * d < n * h.d then chain h.n h.d n d m.n m.d else chain n d h.n h.d m.n m.d end
    else (let _ : {u : unit | g === h} = () in ());
    none_up b k m () end
[@@decreases let i : int = i in i]
let rec (some_up @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) (m : height) (u : {u : unit | (m === steepest b i && m.n <> 0Z) || P.some_is b (of_int i) (slope_of m)}) : {u : unit | P.some_is b 0Z (slope_of m)} =
  slope_of_def m; steepest_def b i;
  if Stdlib.( = ) i 0 then () else begin
    let k = Stdlib.( - ) i 1 in is_sized_def b; pixel_is b k; P.counts_def b (of_int k); P.some_is_def b (of_int k) (slope_of m); some_up b k m () end
[@@decreases let i : int = i in i]
let (top_told @ total) (b : {b : characters | refusal b === 0}) : {u : unit | P.steepest_right b (slope_of (top_of b)) && is_sized b && 0Z <= (top_of b).n && 1Z <= (top_of b).d} =
  let m = top_of b in refused_told b; is_sized_def b; top_of_def b; slope_of_def m; P.steepest_right_def b (slope_of m); refusal_def b; is_own_def b; P.is_given_def b; is_mark_def (word b 8); word_is b 8; word_is b 16;
  if is_own b then begin let n = count b in steep_sign b n; P.none_above_def b (of_int n) (slope_of m); none_up b n m (); if m.n = 0Z then () else some_up b n m () end else ()

(* {1 The class} *)

let (class_told @ total) (fill : bool) (p : int) (here : {h : height | 0Z <= h.n && 1Z <= h.d}) (m : {h : height | 0Z <= h.n && 1Z <= h.d}) : {u : unit | P.class_right fill p here.n here.d (slope_of m) (class_of fill p here m)} =
  slope_of_def m; class_of_def fill p here m; P.class_right_def fill p here.n here.d (slope_of m) (class_of fill p here m);
  let _ : {u : unit | 0Z <= here.n * m.d && 0Z <= m.n * here.d && (m.n = 0Z || 0Z < m.n * here.d)} = () in ()
let (pixel_told @ total) (b : {b : characters | refusal b === 0}) (i : {i : near | Stdlib.( < ) i (count b)}) : {u : unit | P.pixel_right b (slope_of (top_of b)) (of_int i) (class_at b (top_of b) i)} =
  let m = top_of b in top_told b; pixel_is b i; class_at_def b m i; P.pixel_right_def b (slope_of m) (of_int i) (class_at b m i); word_is b 0;
  if is_steep b i then class_told (word b 0 = 1Z) (potential b i) { n = upper_part b i; d = lower_part b i } m else ()
let rec (all_told @ total) (b : {b : characters | refusal b === 0}) (i : {i : near | Stdlib.( <= ) i (count b)}) : {u : unit | P.all_right b (slope_of (top_of b)) (of_int i) (classes b (top_of b) i)} =
  let m = top_of b in refused_told b; is_sized_def b; classes_def b m i; P.all_right_def b (slope_of m) (of_int i) (classes b m i);
  if Stdlib.( < ) i (count b) then begin pixel_told b i; all_told b (Stdlib.( + ) i 1) end else ()
[@@decreases let i : int = i in Stdlib.( - ) 1_000_000_000 i]

let[@def] told_of (r : result) : P.told = match r with Refused why -> P.No why | Given (m, out) -> P.Yes (slope_of m, out)
let (result_told @ total) (b : characters) : {u : unit | P.right b (told_of (result b))} =
  result_def b; told_of_def (result b); P.right_def b (told_of (result b)); refused_told b;
  if Stdlib.( <> ) (refusal b) 0 then () else begin top_told b; is_sized_def b; all_told b 0 end

(* {1 The program}  It is asked for one pixel after the other until there is none, as run.ml does. *)

let rec (asked @ total) (s : string) (j : {j : Clart.job | Clart.is_job (View.contents s) j}) (q : {q : Clart.spot | Clart.is_spot (View.contents s) q.Clart.i} @ unique) : {r : text | r === classes (View.contents s) (top_of (View.contents s)) q.Clart.i} =
  ghost_ (Clart.is_job_def (View.contents s) j; Clart.is_whole_def (View.contents s) j.Clart.count_);
  match Clart.next s j q with Clart.Done -> [] | Clart.One (v, later) -> let more = asked s j later in v :: more
[@@decreases Stdlib.( - ) 1_000_000_000 q.Clart.i]
(* What the program gives out, with the steepest slope that it took. *)
let (everything @ total) (s : string) : {r : P.told | P.right (View.contents s) r && r === told_of (result (View.contents s))} =
  let b = ghost_ (View.contents s) in
  ghost_ (result_told b; result_def b; told_of_def (result b));
  match Clart.judge s with
  | Clart.Bad why -> P.No why
  | Clart.Good n -> let j = Clart.job_of s n in ghost_ (Clart.is_job_def b j; slope_of_def (top_of b)); P.Yes ({ P.n = j.Clart.top.n; d = j.Clart.top.d }, asked s j (Clart.origin s j))

(* {1 One answer}  The steepest slope can be written as more than one fraction, but the classes are the same with each. *)

let[@def transparent] same (m : P.slope) (k : P.slope) : bool = m.P.n * k.P.d = k.P.n * m.P.d
let rec (not_above @ total) (b : B.file) (p : {p : t | 0Z <= p}) (m : {m : P.slope | 1Z <= m.P.d && P.some_is b p m}) (k : {k : P.slope | 1Z <= k.P.d && P.none_above b p k}) : {u : unit | m.P.n * k.P.d <= k.P.n * m.P.d} =
  P.some_is_def b p m; P.none_above_def b p k; P.counts_def b p;
  if p < P.pixels b then begin if P.counts b p && P.over b p * m.P.d = m.P.n * P.under b p then chain m.P.n m.P.d (P.over b p) (P.under b p) k.P.n k.P.d else not_above b (p + 1Z) m k end else ()
[@@decreases if p < P.pixels b then P.pixels b - p else 0Z]
let rec (worth_sign @ total) (b : B.file) (i : t) (n : t) : {u : unit | 0Z <= B.worth b i n} = B.worth_def b i n; if n <= 0Z then () else begin (match to_int_opt i with _ -> B.byte_at_def b i); worth_sign b (i + 1Z) (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (is_sign @ total) (b : B.file) (p : t) (m : {m : P.slope | 1Z <= m.P.d && P.some_is b p m}) : {u : unit | 0Z <= m.P.n} =
  P.some_is_def b p m; P.counts_def b p; P.over_def b p; worth_sign b (P.at p 2Z) 16Z;
  if p < P.pixels b then begin if P.counts b p && P.over b p * m.P.d = m.P.n * P.under b p then (let _ : {u : unit | 0Z <= P.over b p * m.P.d} = () in if 0Z <= m.P.n then () else let _ : {u : unit | m.P.n * P.under b p < 0Z} = () in ()) else is_sign b (p + 1Z) m end else ()
[@@decreases if p < P.pixels b then P.pixels b - p else 0Z]
let (one_steepest @ total) (b : B.file) (m : {m : P.slope | P.steepest_right b m}) (k : {k : P.slope | P.steepest_right b k}) : {u : unit | same m k && 1Z <= m.P.d && 1Z <= k.P.d} =
  P.steepest_right_def b m; P.steepest_right_def b k;
  if P.is_given b then begin let v = ghost_ (B.signed b 16Z * B.signed b 16Z) in let _ : {u : unit | 100_000_000Z * m.P.n * k.P.d = v * m.P.d * k.P.d && 100_000_000Z * k.P.n * m.P.d = v * k.P.d * m.P.d} = () in () end
  else if m.P.n = 0Z && k.P.n = 0Z then ()
  else if m.P.n = 0Z then begin is_sign b 0Z k; not_above b 0Z k m end
  else if k.P.n = 0Z then begin is_sign b 0Z m; not_above b 0Z m k end
  else begin not_above b 0Z m k; not_above b 0Z k m end

(* a m.d is compared with b m.n just as a k.d is with b k.n. *)
let (compares @ total) (a : t) (b : t) (m : {m : P.slope | 1Z <= m.P.d}) (k : {k : P.slope | 1Z <= k.P.d && same m k}) : {u : unit | (a * m.P.d <= b * m.P.n) === (a * k.P.d <= b * k.P.n)} =
  let one (m : {m : P.slope | 1Z <= m.P.d}) (k : {k : P.slope | 1Z <= k.P.d && same m k}) (u : {u : unit | a * m.P.d <= b * m.P.n}) : {u : unit | a * k.P.d <= b * k.P.n} =
    let _ : {u : unit | a * m.P.d * k.P.d <= b * m.P.n * k.P.d} = (let _ : {u : unit | 0Z <= (b * m.P.n - a * m.P.d) * k.P.d} = () in ()) in
    let _ : {u : unit | b * m.P.n * k.P.d = b * k.P.n * m.P.d} = (let _ : {u : unit | b * (m.P.n * k.P.d) = b * (k.P.n * m.P.d)} = () in ()) in
    let x = a * k.P.d in let y = b * k.P.n in let _ : {u : unit | m.P.d * x <= m.P.d * y} = () in
    if x <= y then () else let _ : {u : unit | m.P.d <= m.P.d * (x - y)} = (let _ : {u : unit | 0Z <= m.P.d * (x - y - 1Z)} = () in ()) in () in
  (if a * m.P.d <= b * m.P.n then one m k () else ()); if a * k.P.d <= b * k.P.n then one k m () else ()
let (one_class @ total) (fill : bool) (p : int) (n : t) (d : t) (m : {m : P.slope | 1Z <= m.P.d}) (k : {k : P.slope | 1Z <= k.P.d && same m k}) (v : {v : int | P.class_right fill p n d m v}) (w : {w : int | P.class_right fill p n d k w}) : {u : unit | v === w} =
  P.class_right_def fill p n d m v; P.class_right_def fill p n d k w;
  compares (100Z * n) (9Z * d) m k; compares (- (16Z * n)) (- d) m k; compares (25Z * n) d m k; compares n 0Z m k;
  let same_product (m : P.slope) : {u : unit | 100Z * n * m.P.d = 100Z * (n * m.P.d) && 9Z * d * m.P.n = 9Z * (m.P.n * d) && (- (16Z * n)) * m.P.d = - (16Z * (n * m.P.d)) && (- d) * m.P.n = - (m.P.n * d) && 25Z * n * m.P.d = 25Z * (n * m.P.d) && d * m.P.n = m.P.n * d} = () in
  same_product m; same_product k
let (one_pixel @ total) (b : B.file) (m : {m : P.slope | 1Z <= m.P.d}) (k : {k : P.slope | 1Z <= k.P.d && same m k}) (p : t) (v : {v : int | P.pixel_right b m p v}) (w : {w : int | P.pixel_right b k p w}) : {u : unit | v === w} =
  P.pixel_right_def b m p v; P.pixel_right_def b k p w;
  if Stdlib.( = ) (P.region b p) 1 && Stdlib.( <> ) (P.potential b p) 0 && P.under b p <> 0Z then one_class (B.signed b 0Z = 1Z) (P.potential b p) (P.over b p) (P.under b p) m k v w else ()
let rec (one_list @ total) (b : B.file) (m : {m : P.slope | 1Z <= m.P.d}) (k : {k : P.slope | 1Z <= k.P.d && same m k}) (p : t) (x : {x : int list | P.all_right b m p x}) (y : {y : int list | P.all_right b k p y}) : {u : unit | x === y} =
  P.all_right_def b m p x; P.all_right_def b k p y; match x, y with v :: x, w :: y -> one_pixel b m k p v w; one_list b m k (p + 1Z) x y | _ -> ()
let (only_one @ total) (b : B.file) (x : {x : P.told | P.right b x}) (y : {y : P.told | P.right b y}) : {u : unit | match x, y with P.No v, P.No w -> v === w | P.Yes (m, x), P.Yes (k, y) -> same m k && x === y | _ -> false} =
  P.right_def b x; P.right_def b y; P.is_accepted_def b;
  match x, y with
  | P.No v, P.No w -> P.is_refused_def b (of_int v); P.is_refused_def b (of_int w); P.wrong_def b (of_int v); P.wrong_def b (of_int w)
  | P.Yes (m, x), P.Yes (k, y) -> one_steepest b m k; one_list b m k 0Z x y
  | P.No v, P.Yes _ | P.Yes _, P.No v -> P.is_refused_def b (of_int v); P.wrong_def b (of_int v)

(* {1 What one steep pixel does} *)

(* With a given top the class of a pixel comes from the marks, the top and its own bytes: two files that agree in these give it the same class,
   whatever the other pixels are and however many. *)
let (given_top @ total) (b : characters) (c : {c : characters | word b 0 = word c 0 && word b 16 = word c 16 && not (is_own b) && not (is_own c)}) (i : int)
    (j : {j : int | in_area b i === in_area c j && potential b i === potential c j && upper_part b i = upper_part c j && lower_part b i = lower_part c j}) : {u : unit | class_at b (top_of b) i === class_at c (top_of c) j} =
  top_of_def b; top_of_def c; is_steep_def b i; is_steep_def c j; class_at_def b (top_of b) i; class_at_def c (top_of c) j
(* With the own top it does not. A slope of 0.1, T = 1/100, with potential 1: beside a slope of 0.4, T = 16/100, it is 4, and beside one of 3,
   T = 9, it is 1. *)
let (own_top @ total) (u : unit) : {u : unit | class_of false 1 { n = 1Z; d = 100Z } { n = 16Z; d = 100Z } === 4 && class_of false 1 { n = 1Z; d = 100Z } { n = 9Z; d = 1Z } === 1} =
  class_of_def false 1 { n = 1Z; d = 100Z } { n = 16Z; d = 100Z }; class_of_def false 1 { n = 1Z; d = 100Z } { n = 9Z; d = 1Z }
(* The same two in the words of the second statement. *)
let (given_top_plain @ total) (b : B.file) (c : {c : B.file | P.is_given b && P.is_given c && B.signed b 16Z = B.signed c 16Z && B.signed b 0Z = B.signed c 0Z}) (m : {m : P.slope | P.steepest_right b m}) (k : {k : P.slope | P.steepest_right c k})
    (p : t) (q : {q : t | P.region b p === P.region c q && P.potential b p === P.potential c q && P.over b p = P.over c q && P.under b p = P.under c q}) (v : {v : int | P.pixel_right b m p v}) (w : {w : int | P.pixel_right c k q w}) : {u : unit | v === w} =
  P.steepest_right_def b m; P.steepest_right_def c k; P.pixel_right_def b m p v; P.pixel_right_def c k q w;
  let s = ghost_ (B.signed b 16Z * B.signed b 16Z) in let _ : {u : unit | 100_000_000Z * m.P.n * k.P.d = s * m.P.d * k.P.d && 100_000_000Z * k.P.n * m.P.d = s * k.P.d * m.P.d} = () in
  if Stdlib.( = ) (P.region b p) 1 && Stdlib.( <> ) (P.potential b p) 0 && P.under b p <> 0Z then one_class (B.signed b 0Z = 1Z) (P.potential b p) (P.over b p) (P.under b p) m k v w else ()
let (own_top_plain @ total) (u : unit) :
    {u : unit | let low = { P.n = 16Z; d = 100Z } in let high = { P.n = 9Z; d = 1Z } in P.class_right false 1 1Z 100Z low 4 && not (P.class_right false 1 1Z 100Z low 1) && P.class_right false 1 1Z 100Z high 1 && not (P.class_right false 1 1Z 100Z high 4)} =
  let low = { P.n = 16Z; d = 100Z } in let high = { P.n = 9Z; d = 1Z } in P.class_right_def false 1 1Z 100Z low 4; P.class_right_def false 1 1Z 100Z low 1; P.class_right_def false 1 1Z 100Z high 1; P.class_right_def false 1 1Z 100Z high 4
