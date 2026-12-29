(* What a reader of the figures expects. The laws speak of the answer to a question that is not refused, [is_asked]. *)
open Bigint
open Word_spec
open Frac_spec
open Line_spec
open Asked_spec
open Series_spec
open Fits_spec
open Plain_line
open Plain_series

(* No reason for a refusal holds, by the second statement. *)
let[@def] is_asked (n : question) : bool = Common_plain.first_reason (Rule_plain.checks_of n) = 0Z
let (asked_is @ total) (n : question) : {u : unit | is_asked n === (refusal_of n = 0Z) && (not (is_asked n) || (answer n === Some 0Z :: figures n && Answer_laws.is_sound n))} = is_asked_def n; Answer_laws.refused_is n; answer_def n

(* {1 The median}  At most half of the numbers are smaller, and at most half are larger. *)

let[@def] rec many_smaller (v : frac) (l : frac list) : t = match l with [] -> 0Z | w :: r -> (if Best_line_laws.less w v then 1Z else 0Z) + many_smaller v r
let[@def] rec many_larger (v : frac) (l : frac list) : t = match l with [] -> 0Z | w :: r -> (if Best_line_laws.less v w then 1Z else 0Z) + many_larger v r
let rec (not_before @ total) (v : frac) (l : frac list) : {u : unit | many_smaller v l <= Order_laws.before_many v l && many_larger v l <= Order_laws.behind_many v l} =
  many_smaller_def v l; many_larger_def v l; Order_laws.before_many_def v l; Order_laws.behind_many_def v l; match l with [] -> () | w :: r -> not_before v r; Best_line_laws.less_def w v; Best_line_laws.less_def v w; before_def w v; before_def v w
(* The mean of x and y lies between them. *)
let (mean_between @ total) (x : {x : frac | 0Z < x.low}) (y : {y : frac | 0Z < y.low && x.top * y.low <= y.top * x.low}) : {u : unit | let m = mean_of x y in 0Z < m.low && x.top * m.low <= m.top * x.low && m.top * y.low <= y.top * m.low} =
  mean_of_def x y; Quotient_laws.product_up x.low y.low; let g = x.top * y.low in let h = y.top * x.low in
  let _ : {u : unit | x.top * (2Z * (x.low * y.low)) = 2Z * (g * x.low) && (g + h) * x.low = g * x.low + h * x.low && y.top * (2Z * (x.low * y.low)) = 2Z * (h * y.low) && (g + h) * y.low = g * y.low + h * y.low} = () in
  Quotient_laws.order_kept h g x.low; Quotient_laws.order_kept h g y.low
let (less_through @ total) (a : {a : frac | 0Z < a.low}) (b : {b : frac | 0Z < b.low}) (c : {c : frac | 0Z < c.low && a.top * b.low < b.top * a.low && b.top * c.low <= c.top * b.low}) : {u : unit | a.top * c.low < c.top * a.low} =
  let _ : {u : unit | (a.top * b.low) * c.low = (a.top * c.low) * b.low && (b.top * a.low) * c.low = (b.top * c.low) * a.low && (c.top * b.low) * a.low = (c.top * a.low) * b.low} = () in
  Quotient_laws.order_kept (a.top * b.low) (b.top * a.low) c.low; Quotient_laws.order_kept (c.top * b.low) (b.top * c.low) a.low; Quotient_laws.order_kept (a.top * c.low) (c.top * a.low) b.low
let (less_through_2 @ total) (a : {a : frac | 0Z < a.low}) (b : {b : frac | 0Z < b.low}) (c : {c : frac | 0Z < c.low && a.top * b.low <= b.top * a.low && b.top * c.low < c.top * b.low}) : {u : unit | a.top * c.low < c.top * a.low} =
  let _ : {u : unit | (a.top * b.low) * c.low = (a.top * c.low) * b.low && (b.top * a.low) * c.low = (b.top * c.low) * a.low && (c.top * b.low) * a.low = (c.top * a.low) * b.low} = () in
  Quotient_laws.order_kept (b.top * a.low) (a.top * b.low) c.low; Quotient_laws.order_kept (b.top * c.low) (c.top * b.low) a.low; Quotient_laws.order_kept (a.top * c.low) (c.top * a.low) b.low
(* What is smaller than a number between [x] and [y] stands before [y], and what is larger stands behind [x]. *)
let rec (below_mean @ total) (x : {x : frac | 0Z < x.low}) (y : {y : frac | 0Z < y.low}) (m : {m : frac | 0Z < m.low && m.top * y.low <= y.top * m.low && x.top * m.low <= m.top * x.low}) (l : {l : frac list | Order_laws.all_up l}) :
    {u : unit | many_smaller m l <= Order_laws.before_many y l && many_larger m l <= Order_laws.behind_many x l} =
  many_smaller_def m l; many_larger_def m l; Order_laws.before_many_def y l; Order_laws.behind_many_def x l; Order_laws.all_up_def l;
  match l with [] -> () | w :: r -> below_mean x y m r; Order_laws.is_up_def w; Best_line_laws.less_def w m; Best_line_laws.less_def m w; before_def w y; before_def x w; (if Best_line_laws.less w m then less_through w m y else ()); if Best_line_laws.less m w then less_through_2 x m w else ()
let (median_halves @ total) (l : {l : frac list | Order_laws.all_up l && (match l with [] -> false | _ :: _ -> true)}) : {u : unit | let k = many l in let m = middle l in 2Z * many_smaller m l <= k && 2Z * many_larger m l <= k} =
  let k = many l in let h = k / 2Z in let s = in_order l in middle_def l; middle_in_def s k; Order_laws.many_up l; let m = middle l in
  Order_laws.place_is_rank l (h + 1Z - (if k mod 2Z = 1Z then 0Z else 1Z)); let x = number s (if k mod 2Z = 1Z then h + 1Z else h) in Order_laws.is_up_def x;
  if k mod 2Z = 1Z then begin not_before x l; Order_laws.ranked_def l (h + 1Z) x end
  else begin
    Order_laws.place_is_rank l (h + 1Z); let y = number s (h + 1Z) in Order_laws.is_up_def y; Order_laws.ranked_def l h x; Order_laws.ranked_def l (h + 1Z) y; (if before y x then Order_laws.across y x l else ()); before_def y x; mean_between x y; below_mean x y m l end

(* {1 A filled series} *)

(* The four values of date number [i] in an answer, the first is 0. *)
let[@def] rec from_place (a : t option list) (i : t) : t option list = if i <= 0Z then a else match a with _ :: _ :: _ :: _ :: r -> from_place r (i - 1Z) | _ -> []
[@@decreases if i <= 0Z then 0Z else i]
let[@def] date_part (a : t option list) (i : t) : t option list = match a with _ :: _ :: _ :: _ :: _ :: r -> (match from_place r i with v :: way :: mark :: count :: _ -> [ v; way; mark; count ] | _ -> []) | _ -> []
let (figures_four @ total) (q : series) (s : sums) (e : date) (l : t option list) : {u : unit | match date_figures q s e with [ v; w; m; c ] -> four (date_figures q s e) l === v :: w :: m :: c :: l | _ -> false} =
  date_figures_def q s e; match date_figures q s e with [ v; w; m; c ] -> Series_laws.four_are v w m c l | _ -> ()
let rec (date_found @ total) (q : {q : series | 0Z < q.step}) (s : sums) (d : t) (i : {i : t | 0Z <= i && d + i * q.step <= q.last}) :
    {u : unit | match from_place (dates_figures q s (dates_from q d)) i, date_figures q s (date_of q (d + i * q.step)) with v :: w :: m :: c :: _, [ v'; w'; m'; c' ] -> v === v' && w === w' && m === m' && c === c' | _ -> false} =
  let l = dates_from q d in let a = dates_figures q s l in dates_from_def q d; dates_figures_def q s l; from_place_def a i; let r = dates_figures q s (dates_from q (d + q.step)) in figures_four q s (date_of q d) r;
  let _ : {u : unit | d + q.step + (i - 1Z) * q.step = d + i * q.step} = () in (if i <= 0Z then () else Quotient_laws.product_up i q.step); if i <= 0Z then () else date_found q s (d + q.step) (i - 1Z)
[@@decreases i]
(* The line of a series, from the pairs of its dates. *)
let[@def] line_of (q : series) : sums = sums_of (used q q.first)
let (part_is @ total) (q : {q : series | is_asked (Series q)}) (i : {i : t | 0Z <= i && q.first + i * q.step <= q.last}) : {u : unit | date_part (answer (Series q)) i === date_figures q (line_of q) (date_of q (q.first + i * q.step)) && 0Z < q.step} =
  asked_is (Series q); figures_def (Series q); let l = dates_from q q.first in Series_laws.pairs_are q q.first; line_of_def q; let s = sums_of (pairs_of q.fit_to l) in series_figures_def q l; let a = answer (Series q) in date_part_def a i;
  refusal_of_def (Series q); series_refusal_def q (many_shots q.shots) (many_seens q.seens); in__def 1Z q.step 366Z; line_figures_def q.least s; let rest = dates_figures q s l in date_found q s q.first i;
  (match line_figures q.least s with [ n; why; sign; sq ] -> Series_laws.four_are n why sign sq rest | _ -> ()); date_figures_def q s (date_of q (q.first + i * q.step))
(* A date with an own value keeps it: the value is the median of its images, way 0, mark 10. *)
let (own_value_kept @ total) (q : {q : series | is_asked (Series q)}) (i : {i : t | 0Z <= i && q.first + i * q.step <= q.last && not (none_in (own_values q (q.first + i * q.step)))}) :
    {u : unit | let l = own_values q (q.first + i * q.step) in date_part (answer (Series q)) i === [ Some (rounded (Plain_middle.centre l) q.series_scale); Some 0Z; Some 10Z; Some (Plain_middle.size_of l) ]} =
  part_is q i; let d = q.first + i * q.step in Series_laws.date_is q d; date_figures_def q (line_of q) (date_of q d)
(* A filled value is that of the line at the value of MODIS. The line is the one with the least sum of squares over the pairs, by best_line_laws.ml. *)
let (filled_on_line @ total) (q : {q : series | is_asked (Series q)}) (i : {i : t | 0Z <= i && q.first + i * q.step <= q.last && (match date_part (answer (Series q)) i with _ :: Some way :: _ -> way = 1Z | _ -> false)}) :
    {u : unit | let d = q.first + i * q.step in let s = line_of q in none_in (own_values q d) && not (none_in (seen_values q d)) && e_of s <> 0Z && q.least <= s.n && 0Z < (slope s).low && 0Z < (offset s).low
      && (match date_part (answer (Series q)) i with v :: _ -> v === Some (rounded (sum_of (product_of (slope s) (Plain_middle.centre (seen_values q d))) (offset s)) q.series_scale) | _ -> false)} =
  part_is q i; let d = q.first + i * q.step in let s = line_of q in Series_laws.date_is q d; let e = date_of q d in date_figures_def q s e; because_def q.least s; Series_laws.pairs_are q q.first; line_of_def q; Least_laws.e_up (used q q.first);
  Series_laws.fit_told (used q q.first) q.least; Series_laws.is_fit_def s (fit_of (used q q.first)); slope_def s; offset_def s; (if e_of s = 0Z then () else begin Quotient_laws.product_up (e_of s) s.y_low; Quotient_laws.product_up s.n (e_of s * s.y_low) end);
  match e.own, e.seen with None, Some x -> on_line_def s x | _ -> ()
(* It takes no part in the line: a date without an own value is no pair. *)
let (filled_no_part @ total) (q : series) (d : {d : t | none_in (own_values q d)}) : {u : unit | not (is_pair q d)} = is_pair_def q d
(* The square lies from 0 to 1,000,000 millionths. *)
let (square_millionths @ total) (s : {s : sums | 0Z < e_of s && 0Z < f_of s && c_of s * c_of s <= e_of s * f_of s}) : {u : unit | let v = rounded (square s) { a = 1_000_000Z; b = 1Z } in 0Z <= v && v <= 1_000_000Z} =
  let z = { a = 1_000_000Z; b = 1Z } in square_def s; let p = c_of s * c_of s in let q = e_of s * f_of s in rounded_def (square s) z; Quotient_laws.product_up (e_of s) (f_of s); Line_laws.square_up (c_of s); Cell_spec.nearest_def (p * 1_000_000Z) (q * 1Z)
let (square_of_series @ total) (q : {q : series | is_asked (Series q)}) : {u : unit | match answer (Series q) with _ :: _ :: _ :: _ :: Some v :: _ -> 0Z <= v && v <= 1_000_000Z | _ -> true} =
  asked_is (Series q); figures_def (Series q); let l = dates_from q q.first in Series_laws.pairs_are q q.first; let v = used q q.first in let s = sums_of v in series_figures_def q l; line_figures_def q.least s; let rest = dates_figures q s l in
  Least_laws.e_up v; because_def q.least s; (match line_figures q.least s with [ n; why; sign; sq ] -> Series_laws.four_are n why sign sq rest | _ -> ());
  if because q.least s <> 0Z || f_of s = 0Z then () else begin Best_line_laws.square_in v; square_def s; square_millionths s end
(* The value of an image in millionths is the difference that native/images works out. *)
let (as_in_images @ total) (zeroed : bool) (s : shot) : {u : unit | (match shot_value zeroed s with None -> None | Some v -> Some (rounded v { a = 1_000_000Z; b = 1Z })) === Value_spec.difference (if zeroed then 1Z else 0Z) s.near s.red} =
  shot_value_def zeroed s; whole_def 0Z; Value_spec.difference_def (if zeroed then 1Z else 0Z) s.near s.red;
  match s.near, s.red with Some p, Some q -> let v = { top = p - q; low = p + q } in rounded_def v { a = 1_000_000Z; b = 1Z }; rounded_def (whole 0Z) { a = 1_000_000Z; b = 1Z }; Cell_spec.nearest_def 0Z 1Z | _ -> ()

(* {1 A profile over rings} *)

(* The slope of a piece is that of section 2 for the pairs (0, a), (1, b), (2, c) and (3, d), and of the first three or two of them. *)
let[@def] step_pair (i : t) (v : t) : pair = { x = whole i; y = whole v }
let[@def] is_slope (l : pair list) (ten : t) : bool = let v = slope (sums_of l) in e_of (sums_of l) <> 0Z && 0Z < v.low && 10Z * v.top = ten * v.low
(* The sums with one more pair in front, when all lower numbers are 1. *)
let (one_step @ total) (i : t) (v : t) (l : pair list) (s : {s : sums | s === sums_of l && s.x_low = 1Z && s.y_low = 1Z}) :
    {u : unit | let r = sums_of (step_pair i v :: l) in r.n = 1Z + s.n && r.x_low = 1Z && r.y_low = 1Z && r.sx = i + s.sx && r.sy = v + s.sy && r.sxx = i * i + s.sxx && r.sxy = i * v + s.sxy} =
  let p = step_pair i v in step_pair_def i v; whole_def i; whole_def v; sums_of_def (p :: l); with_pair_def p s
let (is_slope_of @ total) (l : pair list) (n : t) (sx : t) (sy : t) (sxx : t) (sxy : t) (ten : t) (s : {s : sums | s === sums_of l && s.x_low = 1Z && s.y_low = 1Z && s.n = n && s.sx = sx && s.sy = sy && s.sxx = sxx && s.sxy = sxy})
    (e : {e : t | 0Z < e && e = n * sxx - sx * sx}) (c : {c : t | c = n * sxy - sx * sy && 10Z * c = ten * e}) : {u : unit | is_slope l ten} =
  is_slope_def l ten; slope_def s; e_of_def s; c_of_def s; let v = slope s in Products.both_same s.n n s.sxx sxx; Products.both_same s.n n s.sxy sxy; Products.both_same s.sx sx s.sx sx; Products.both_same s.sx sx s.sy sy; Products.times_same v.low e ten
let (no_step @ total) (u : unit) : {u : unit | let s = sums_of [] in s.n = 0Z && s.x_low = 1Z && s.y_low = 1Z && s.sx = 0Z && s.sy = 0Z && s.sxx = 0Z && s.sxy = 0Z} = no_sums_def (); sums_of_def []
let (slope_of_two @ total) (a : t) (b : t) : {u : unit | is_slope [ step_pair 0Z a; step_pair 1Z b ] (10Z * (b - a))} =
  no_step (); one_step 1Z b [] (sums_of []); let l = [ step_pair 1Z b ] in one_step 0Z a l (sums_of l); let m = step_pair 0Z a :: l in is_slope_of m 2Z 1Z (a + b) 1Z b (10Z * (b - a)) (sums_of m) 1Z (b - a)
let (slope_of_three @ total) (a : t) (b : t) (c : t) : {u : unit | is_slope [ step_pair 0Z a; step_pair 1Z b; step_pair 2Z c ] (5Z * (c - a))} =
  no_step (); one_step 2Z c [] (sums_of []); let l = [ step_pair 2Z c ] in one_step 1Z b l (sums_of l); let m = step_pair 1Z b :: l in one_step 0Z a m (sums_of m); let k = step_pair 0Z a :: m in
  is_slope_of k 3Z 3Z (a + b + c) 5Z (b + 2Z * c) (5Z * (c - a)) (sums_of k) 6Z (3Z * (c - a))
let (slope_of_four @ total) (a : t) (b : t) (c : t) (d : t) : {u : unit | is_slope [ step_pair 0Z a; step_pair 1Z b; step_pair 2Z c; step_pair 3Z d ] (3Z * d + c - b - 3Z * a)} =
  no_step (); one_step 3Z d [] (sums_of []); let l = [ step_pair 3Z d ] in one_step 2Z c l (sums_of l); let m = step_pair 2Z c :: l in one_step 1Z b m (sums_of m); let k = step_pair 1Z b :: m in one_step 0Z a k (sums_of k); let o = step_pair 0Z a :: k in
  is_slope_of o 4Z 6Z (a + b + c + d) 14Z (b + 2Z * c + 3Z * d) (3Z * d + c - b - 3Z * a) (sums_of o) 20Z (2Z * (3Z * d + c - b - 3Z * a))
let (piece_slopes @ total) (a : t) (b : t) (c : t) (d : t) :
    {u : unit | let p = step_pair 0Z a in let q = step_pair 1Z b in let r = step_pair 2Z c in let s = step_pair 3Z d in is_slope [ p; q; r; s ] (3Z * d + c - b - 3Z * a) && is_slope [ p; q; r ] (5Z * (c - a)) && is_slope [ p; q ] (10Z * (b - a))} =
  slope_of_four a b c d; slope_of_three a b c; slope_of_two a b
(* A profile that is itself a polynomial of degree at most g, w times ring i being q(i), is smoothed to itself: under times ring i is best(i). *)
let (profile_kept @ total) (rings : {l : t list | match l with [] -> false | _ -> true}) (g : {g : t | 0Z <= g && g < Curve_spec.long rings}) (q : {q : t list | Curve_spec.long q <= g + 1Z}) (w : {w : t | 0Z < w && Best_laws.follows rings q w 0Z}) :
    {u : unit | let s = Curve_spec.stage rings (Curve_spec.long rings) g in Best_laws.follows rings s.Curve_spec.best s.Curve_spec.under 0Z} =
  let s = Curve_spec.stage rings (Curve_spec.long rings) g in Best_laws.stage_is_best rings g; Best_laws.unchanged rings g s.Curve_spec.best s.Curve_spec.under q w

(* The distance of an answer, held against any start [l] and any piece [m] that is looked at: there are pieces [k_] to [j_] that reach the threshold and give the distance, and
   those from [l] to [m] do not go before them. When there is no distance, the score of [l] to [m] is below the threshold. *)
type held = { found : bool; pieces_ : Rings_laws.pieces_ }
let (best_distance @ total) (q : {q : rings | is_asked (Rings q) && not (Plain_rings.one_missing q.profile)}) (l : {l : t | Plain_rings.is_start q.start l}) (m : {m : t | l <= m && m <= Plain_rings.pieces (many_rings q.profile) - 2Z}) :
    {r : held | let n = many_rings q.profile in let c = Rings_laws.fitted q in let p = c.Curve_spec.best in let bar = q.threshold * (10Z * c.Curve_spec.under) in let k = r.pieces_.Rings_laws.k_ in let j = r.pieces_.Rings_laws.j_ in
      match answer (Rings q) with
      | [ _; distance; reason; _; _ ] ->
        if r.found then reason === Some 0Z && Plain_rings.is_start q.start k && k <= j && j <= Plain_rings.pieces n - 2Z && bar <= Plain_rings.score_at p n k j && distance === Some (q.inner + 3Z * q.width * (j + 1Z))
          && not (Plain_rings.goes_before (Plain_rings.score_at p n l m) l m (Plain_rings.score_at p n k j) k j)
        else reason === Some 2Z && distance === None && Plain_rings.score_at p n l m < bar
      | _ -> false} @ ghost =
  ghost_ (asked_is (Rings q); figures_def (Rings q); Answer_laws.is_sound_def (Rings q); Rings_laws.rings_told q; Rings_laws.rings_are q.profile; Rings_laws.is_sound_def q; Rings_laws.fitted_def q; let a = answer (Rings q) in Plain_rings.says_rings_def q a;
  let n = many_rings q.profile in let c = Rings_laws.fitted q in let p = c.Curve_spec.best in let low = 10Z * c.Curve_spec.under in let bar = q.threshold * low in
  match a with
  | [ _; distance; reason; _; score ] ->
    Near_laws.is_that reason 0Z; Near_laws.is_that reason 2Z; Near_laws.gone_is distance; Plain_rings.any_reached_def p n bar q.start; Plain_rings.is_start_def q.start l; Plain_rings.is_start_def q.start 0Z; Plain_rings.is_start_def q.start 1Z; Plain_rings.is_start_def q.start 2Z;
    if Plain_rings.any_reached p n bar q.start then begin
      let r = Rings_laws.which_start q p n low distance score in let k = r.Rings_laws.k_ in let j = r.Rings_laws.j_ in Plain_rings.says_taken_def q p n low k j distance score; Plain_rings.is_taken_def p n bar q.start k j; Plain_rings.beaten_def p n bar q.start k j;
      Near_laws.is_that distance (q.inner + 3Z * q.width * (j + 1Z)); let s = Plain_rings.score_at p n l m in let v = Plain_rings.score_at p n k j in Rings_laws.goes_def_2 s l m v k j;
      (if Plain_rings.goes_before s l m v k j then Rings_laws.beats p n bar k j l m l else ()); { found = true; pieces_ = r } end
    else begin (if bar <= Plain_rings.score_at p n l m then Rings_laws.reached_by p n bar l m l else ()); { found = false; pieces_ = { Rings_laws.k_ = 0Z; j_ = 0Z } } end
  | _ -> { found = false; pieces_ = { Rings_laws.k_ = 0Z; j_ = 0Z } })

(* The flag, in both directions. Two pieces [k] and [j] are looked at when [k] is one of the first three, [j] lies two to five pieces behind it, and piece [j] is there: it begins
   at ring 3 j, so there is a ring behind that one. With the flag 1 there are two such pieces with a score that reaches the threshold; with 0 the score of any two such pieces is below it. *)
let[@def] looked_at (n : t) (k : t) (j : t) : bool = (k = 0Z || k = 1Z || k = 2Z) && (j - k = 2Z || j - k = 3Z || j - k = 4Z || j - k = 5Z) && 3Z * j + 1Z < n
let (flag_both_ways @ total) (q : {q : rings | is_asked (Rings q) && not (Plain_rings.one_missing q.profile)}) (l : t) (m : t) :
    {r : held | let n = many_rings q.profile in let c = Rings_laws.fitted q in let p = c.Curve_spec.best in let bar = q.threshold * (10Z * c.Curve_spec.under) in let k = r.pieces_.Rings_laws.k_ in let j = r.pieces_.Rings_laws.j_ in
      match answer (Rings q) with
      | [ _; _; _; flag; _ ] ->
        if r.found then flag === Some 1Z && looked_at n k j && bar <= Plain_rings.score_at p n k j else flag === Some 0Z && (not (looked_at n l m) || Plain_rings.score_at p n l m < bar)
      | _ -> false} @ ghost =
  ghost_ (asked_is (Rings q); figures_def (Rings q); Answer_laws.is_sound_def (Rings q); Rings_laws.rings_told q; Rings_laws.rings_are q.profile; Rings_laws.is_sound_def q; Rings_laws.fitted_def q; let a = answer (Rings q) in Plain_rings.says_rings_def q a;
  let n = many_rings q.profile in let c = Rings_laws.fitted q in let p = c.Curve_spec.best in let bar = q.threshold * (10Z * c.Curve_spec.under) in
  let hit (k : t) (j : t) : {b : bool | b === Plain_rings.falls_by p n bar k j && b === (3Z * j + 1Z < n && bar <= Plain_rings.score_at p n k j)} = (Plain_rings.falls_by_def p n bar k j; Rings_laws.pieces_are n j; Plain_rings.falls_by p n bar k j) in
  let some (k : t) : {j : t | if Plain_rings.has_impact p n bar k then k + 2Z <= j && j <= k + 5Z && Plain_rings.falls_by p n bar k j else not (Plain_rings.falls_by p n bar k (k + 2Z)) && not (Plain_rings.falls_by p n bar k (k + 3Z)) && not (Plain_rings.falls_by p n bar k (k + 4Z)) && not (Plain_rings.falls_by p n bar k (k + 5Z))} =
    (Plain_rings.has_impact_def p n bar k; if Plain_rings.falls_by p n bar k (k + 2Z) then k + 2Z else if Plain_rings.falls_by p n bar k (k + 3Z) then k + 3Z else if Plain_rings.falls_by p n bar k (k + 4Z) then k + 4Z else k + 5Z) in
  let yes (k : {k : t | (k = 0Z || k = 1Z || k = 2Z) && Plain_rings.has_impact p n bar k}) : {r : held | let i = r.pieces_.Rings_laws.k_ in let j = r.pieces_.Rings_laws.j_ in r.found && looked_at n i j && bar <= Plain_rings.score_at p n i j} =
    (let j = some k in let _ = hit k j in looked_at_def n k j; { found = true; pieces_ = { Rings_laws.k_ = k; j_ = j } }) in
  match a with
  | [ _; _; _; flag; _ ] ->
    Near_laws.is_that flag 1Z; Near_laws.is_that flag 0Z;
    if Plain_rings.has_impact p n bar 0Z then yes 0Z else if Plain_rings.has_impact p n bar 1Z then yes 1Z else if Plain_rings.has_impact p n bar 2Z then yes 2Z
    else begin let _ = some 0Z in let _ = some 1Z in let _ = some 2Z in let _ = hit l m in looked_at_def n l m; { found = false; pieces_ = { Rings_laws.k_ = 0Z; j_ = 0Z } } end
  | _ -> { found = false; pieces_ = { Rings_laws.k_ = 0Z; j_ = 0Z } })

(* {1 Two columns} *)

(* The error is a median by [median_halves]: at most half of the cells are off by less and at most half by more. *)
let (error_halves @ total) (q : {q : cells | is_asked (Cells q)}) : {u : unit | let l = Cells_spec.errors q.pairs in let m = middle l in 2Z * many_smaller m l <= many_cells q.pairs && 2Z * many_larger m l <= many_cells q.pairs} =
  asked_is (Cells q); Answer_laws.is_sound_def (Cells q); Cells_laws.is_sound_def q; Up_laws.cells_up q.pairs; Order_laws.many_up (Cells_spec.errors q.pairs); median_halves (Cells_spec.errors q.pairs)

(* {1 Lines}  The answer to the words of a question is that to the question. *)

let[@def] reply_to (n : question) : t option list = Question_spec.reply (written n)
let (replied @ total) (n : question) : {u : unit | reply_to n === answer n} = reply_to_def n; Reading_laws.written_is_read n; Rule_laws.with_question (written n) n []
