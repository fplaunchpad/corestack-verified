(* Steps 4 to 7 of spec.ml are those of plain_years.ml. *)
open Spec
open Questions
open Plain
open Plain_years
open Agree_z
open Agree_years

(* {1 Step 4} *)

let (kind_law @ total) (p : ready) (x : {x : int | missing x || (p.way = 0 && 0 <= x && x <= 10_000_000) || (p.way <> 0 && -100_000_000 <= x && x <= 100_000_000)}) :
    {u : unit | same_kind (kind p (scale p) x) (year_is p x)} = ghost_ (
  gone_is (); ranges p; edge_good_def p.way p.edge; kind_def p (scale p) x; year_is_def p x; same_kind_def (kind p (scale p) x) (year_is p x);
  if p.way = 0 && not (missing x) then scale_kind p x else ())

let (index_value @ total) (p : ready) (t : int) : {u : unit | let x = value p.index t in missing x || (p.way = 0 && 0 <= x && x <= 10_000_000) || (p.way <> 0 && -100_000_000 <= x && x <= 100_000_000)} =
  ranges p; index_good_def p.way p.index; if p.way = 0 then value_good 0 10_000_000 p.index t else value_good (-100_000_000) 100_000_000 p.index t

let rec (kinds_at @ total) (p : pixel) (z : Zscore.scale) (l : int list) (n : {n : few | has_length l n}) (t : {t : int | 1 <= t && t <= n}) : {u : unit | year (kinds p z l) t = kind p z (year l t)} =
  has_length_def l n; kinds_def p z l; year_def l t; year_def (kinds p z l) t; match l with [] -> () | _ :: later -> if t = 1 then () else kinds_at p z later (n - 1) (t - 1)

let (kind_at @ total) (p : ready) (t : {t : int | 1 <= t && t <= p.years}) : {u : unit | same_kind (year (kinds_of p) t) (year_is p (value p.index t))} = ghost_ (
  ranges p; kinds_of_def p; kinds_at p (scale p) p.index p.years t; same_value p.index t; index_value p t; kind_law p (value p.index t))

let[@def] term (p : pixel) = period p (woods p)

let (base_year_is @ total) (p : ready) (t : {t : int | 1 <= t && t <= p.years}) : {u : unit | is_base_year p (kinds_of p) (term p) t = (p.start <= t && t <= p.stop && usual_green p t)} = ghost_ (
  gone_is (); ranges p; kind_at p t; same_kind_def (year (kinds_of p) t) (year_is p (value p.index t)); term_def p; is_base_year_def p (kinds_of p) (term p) t; usual_green_def p t;
  same_value p.green t; period_is p t)

let rec (base_is @ total) (p : ready) (t : {t : int | 0 <= t && t <= p.years}) :
    {u : unit | let c = base_count p (kinds_of p) (term p) t in let s = base_sum p (kinds_of p) (term p) t in let n = if t < p.start then p.start else t + 1 in
      0 <= c && c <= t && 0 <= s && s <= 1_000_000 * t && usual_years p p.start = Bigint.add (Bigint.of_int c) (usual_years p n) && usual_sum p p.start = Bigint.add (Bigint.of_int s) (usual_sum p n)} = ghost_ (
  gone_is (); ranges p; let k = kinds_of p in let r = term p in
  base_count_def p k r t; base_sum_def p k r t; usual_years_def p t; usual_sum_def p t; usual_years_def p (t + 1); usual_sum_def p (t + 1);
  if 1 <= t then begin base_is p (t - 1); base_year_is p t; same_value p.green t; value_good 0 1_000_000 p.green t; usual_green_def p t end else ())
[@@decreases let t : int = t in t]

let[@def] norm (p : pixel) = base p (kinds_of p) (term p)

let (norm_is @ total) (p : ready) :
    {u : unit | let b = norm p in Bigint.of_int b.c = usual_years p p.start && Bigint.of_int b.s = usual_sum p p.start && 0 <= b.c && b.c <= 60 && 0 <= b.s && b.s <= 60_000_000
      && has_base p b = some_base p (usual_years p p.start) (usual_sum p p.start)} = ghost_ (
  ranges p; let b = norm p in norm_def p; base_def p (kinds_of p) (term p); base_is p p.years; usual_years_def p (p.years + 1); usual_sum_def p (p.years + 1);
  has_base_def p b; some_base_def p (usual_years p p.start) (usual_sum p p.start))

(* {1 Step 6} *)

type numerator = {a : int | 0 <= a && a <= 1_000_000_000_000}
type denominator = {b : int | 1 <= b && b <= 1_000_000_000_000}

let (near_is @ total) (a : numerator) (b : denominator) :
    {u : unit | let r = near a b in Exact.nearest (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int r) && 0 <= r && r <= a} = ghost_ (
  near_def a b; let r = Rounding.divide Rounding.Nearest a b in
  Rounding.rounds_def Rounding.Nearest a b r; Rounding.Exact.nearest_def a b r; Exact.nearest_def (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int r);
  Rounding.Exact.between_def 0 a a b; Zscore.larger (Bigint.of_int a) 1Z (Bigint.of_int b); Rounding.stays Rounding.Nearest 0 a a b r)

(* A baseline, and the greenness of a year. *)
type real_base = {b : base | 1 <= b.c && b.c <= 60 && 1 <= b.s && b.s <= 60_000_000}
type green = {g : int | 0 <= g && g <= 1_000_000}

let (times_c @ total) (b : real_base) (g : green) : {u : unit | Bigint.of_int (g * b.c) = Bigint.mul (Bigint.of_int g) (Bigint.of_int b.c) && 0 <= g * b.c && g * b.c <= 60_000_000} = ghost_ (
  let c = Bigint.of_int b.c in
  Zscore.larger c 0Z (Bigint.of_int g); Zscore.larger c (Bigint.of_int g) 1_000_000Z; Product.fits_def g b.c; Product.exact g b.c)

let (hold_is @ total) (b : real_base) (g : green) :
    {u : unit | let v = Bigint.mul (Bigint.of_int g) (Bigint.of_int b.c) in
      Exact.hold_says (Bigint.of_int b.c) (Bigint.of_int b.s) v (Bigint.of_int (resistance b g)) && Exact.hold_class_says (Bigint.of_int b.s) v (Bigint.of_int (resistance_class b g))
      && (resistance_class b g = 1) = (100 * (g * b.c) < 95 * b.s) && 1 <= resistance_class b g && resistance_class b g <= 4} = ghost_ (
  times_c b g; let w = g * b.c in let d = w - b.s in
  let v = Bigint.mul (Bigint.of_int g) (Bigint.of_int b.c) in
  resistance_def b g; resistance_class_def b g; size_def d; sign_def d; larger_def (size d) b.c;
  near_is (1000 * b.s) (larger (size d) b.c);
  Exact.hold_says_def (Bigint.of_int b.c) (Bigint.of_int b.s) v (Bigint.of_int (resistance b g)); Exact.hold_class_says_def (Bigint.of_int b.s) v (Bigint.of_int (resistance_class b g)))

let (again_is @ total) (b : real_base) (g : {g : green | resistance_class b g = 1}) (h : green) :
    {u : unit | let v = Bigint.mul (Bigint.of_int g) (Bigint.of_int b.c) in let w = Bigint.mul (Bigint.of_int h) (Bigint.of_int b.c) in
      Exact.again_says (Bigint.of_int b.c) (Bigint.of_int b.s) v w (Bigint.of_int (resilience b g h)) && Exact.again_class_says (Bigint.of_int b.s) v w (Bigint.of_int (resilience_class b g h))
      && 1 <= resilience_class b g h && resilience_class b g h <= 5} = ghost_ (
  times_c b g; times_c b h; hold_is b g; let x = g * b.c in let y = h * b.c in let d = x - b.s in let u = y - b.s in
  let v = Bigint.mul (Bigint.of_int g) (Bigint.of_int b.c) in let w = Bigint.mul (Bigint.of_int h) (Bigint.of_int b.c) in
  resilience_def b g h; resilience_class_def b g h; size_def d; sign_def u; size_def u; larger_def (size d) b.c; larger_def (size u) b.c;
  near_is (1000 * larger (size d) b.c) (larger (size u) b.c);
  (if h <= g then Zscore.larger (Bigint.of_int b.c) (Bigint.of_int h) (Bigint.of_int g) else Zscore.strictly (Bigint.of_int b.c) (Bigint.of_int g) (Bigint.of_int h));
  Exact.again_says_def (Bigint.of_int b.c) (Bigint.of_int b.s) v w (Bigint.of_int (resilience b g h)); Exact.again_class_says_def (Bigint.of_int b.s) v w (Bigint.of_int (resilience_class b g h)))

(* {1 Step 5} *)

let[@def] score_of (p : pixel) (t : int) = score p (kinds_of p) (term p) (norm p) t

let (score_is @ total) (p : ready) (t : {t : int | 1 <= t && t <= p.last}) :
    {u : unit | score_says p t (score_of p t) && (let s = score_of p t in s.state <> 4 || (1 <= s.hold && s.hold <= 4 && 0 <= s.again && s.again <= 5 && (s.again = 0) = (s.hold <> 1)))} = ghost_ (
  gone_is (); ranges p; let k = kinds_of p in let r = term p in let b = norm p in let s = score_of p t in
  let g = value p.green t in let h = value p.green (t + 1) in
  score_of_def p t; score_def p k r b t; state_def p k r b t; term_def p; period_is p t; kind_at p t; same_kind_def (year k t) (year_is p (value p.index t));
  same_value p.green t; same_value p.green (t + 1); value_good 0 1_000_000 p.green t; value_good 0 1_000_000 p.green (t + 1);
  norm_is p; has_base_def p b; score_says_def p t s; all_missing_def s;
  if s.state = 4 then begin
    hold_is b g; (if resistance_class b g = 1 then again_is b g h else ());
    figures_say_def g h (usual_years p p.start) (usual_sum p p.start) s
  end else ())

(* {1 Step 7} *)

type class_ = {k : int | 1 <= k && k <= 5}

(* The scores of [n] years, each with classes that go with its state. *)
let[@def] rec tidy (l : score list) (n : int) =
  match l with
  | [] -> n = 0
  | s :: later ->
    0 < n && tidy later (n - 1)
    && (if s.state = 4 then 1 <= s.hold && s.hold <= 4 && 0 <= s.again && s.again <= 5 else missing s.hold && missing s.again)

let rec (totals @ total) (l : score list) (n : {n : few | tidy l n}) :
    {u : unit | Bigint.of_int (events l) = Means.held_years l && Bigint.of_int (holds l) = Means.hold_sum l && Bigint.of_int (losses l) = Means.lost_years l && Bigint.of_int (returns l) = Means.again_sum l
      && 0 <= events l && events l <= n && 0 <= holds l && holds l <= 4 * n && 0 <= losses l && losses l <= events l && 0 <= returns l && returns l <= 5 * n} = ghost_ (
  tidy_def l n; events_def l; holds_def l; losses_def l; returns_def l; Means.held_years_def l; Means.hold_sum_def l; Means.lost_years_def l; Means.again_sum_def l;
  let each (k : int) : {u : unit | with_hold l k = (match l with [] -> 0Z | s :: later -> Bigint.add (if s.hold = k then 1Z else 0Z) (with_hold later k))
      && with_again l k = (match l with [] -> 0Z | s :: later -> Bigint.add (if s.again = k then 1Z else 0Z) (with_again later k))} = with_hold_def l k; with_again_def l k in
  each 1; each 2; each 3; each 4; each 5;
  match l with
  | [] -> ()
  | s :: later -> totals later (n - 1); Means.held_years_def later; Means.hold_sum_def later; Means.lost_years_def later; Means.again_sum_def later)

let (means_are @ total) (l : score list) (n : {n : few | tidy l n}) : {u : unit | Means.hold_says l (mean_hold l) && Means.again_says l (mean_again l)} = ghost_ (
  gone_is (); totals l n; mean_hold_def l; mean_again_def l; Means.hold_says_def l (mean_hold l); Means.again_says_def l (mean_again l);
  (if 0 < events l then near_is (holds l) (events l) else ());
  if 0 < losses l then near_is (returns l) (losses l) else ())
