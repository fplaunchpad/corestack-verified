(* Section 6b, months: the answers of months_spec.ml are right by months_plain.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Month_spec
open Months_spec
open Plain
open Common_plain
open Figures_plain
open Months_plain
open Common_laws
open Months_laws

(* {1 Each window is one} *)

let[@def] rec are_windows (ws : window list) : bool = match ws with [] -> true | w :: rest -> is_window w && are_windows rest
let rec (months_are_windows @ total) (k : {k : t | 23_640Z <= k}) (n : {n : t | n <= 0Z || month_start (k + n) <= 84_005Z}) : {u : unit | are_windows (months_from k n)} =
  months_from_def k n; are_windows_def (months_from k n);
  if n <= 0Z then () else begin
    let w = month_window k (k + 1Z) in month_window_def k (k + 1Z); is_window_def w; is_day_def w.from; is_day_def w.behind; from_to_def 0Z w.from 84_005Z; from_to_def 0Z w.behind 84_005Z; Common_laws.first_is k; months_rise 23_640Z k; Common_laws.first_is 23_640Z; month_first_def 23_640Z; month_longer k; months_rise (k + 1Z) (k + n);
    months_are_windows (k + 1Z) (n - 1Z) end
[@@decreases if n < 0Z then 0Z else n]
let rec (steps_are_windows @ total) (s : {s : steps | 1Z <= s.step && 1Z <= s.length && s.last <= 84_005Z && 0Z <= s.how && s.how <= 2Z}) (at_ : {at_ : t | 0Z <= at_ && (s.how <> 1Z || not (Window_plain.some_late at_ s.last s.step s.length))}) : {u : unit | are_windows (steps_from s at_)} =
  let ws = steps_from s at_ in steps_from_def s at_; are_windows_def ws; Window_plain.some_late_def at_ s.last s.step s.length;
  if s.last < at_ then () else begin
    steps_are_windows s (at_ + s.step); let stop = at_ + s.length in let w = { from = at_; behind = (if s.how = 0Z && s.last < stop then s.last else stop) } in is_window_def w; is_day_def w.from; is_day_def w.behind; from_to_def 0Z w.from 84_005Z; from_to_def 0Z w.behind 84_005Z end
[@@decreases if s.last < at_ then 0Z else s.last - at_ + 1Z]
let (ways_are_windows @ total) (l : word list) (x : {x : ways | Window_laws.same_ways l x && not (bad_ways x)}) : {u : unit | are_windows (windows_of x)} =
  Window_laws.same_ways_def l x; Window_laws.ways_window l x; bad_ways_def x; windows_of_def x; let ws = windows_of x in are_windows_def ws; are_windows_def [];
  match x with
  | One _ -> ()
  | Months (y, m, n) -> from_to_def 1_970Z y 2_199Z; from_to_def 1Z m 12Z; count_of_def y m; months_are_windows (count_of y m) n
  | Year y -> from_to_def 1_970Z y 2_199Z; let w = year_window y in year_window_def y; count_of_def y 7Z; count_of_def (y + 1Z) 7Z; month_window_def (count_of y 7Z) (count_of (y + 1Z) 7Z); let k = 12Z * y + 6Z in months_rise 23_640Z k; months_rise k (k + 12Z); Common_laws.first_is 23_640Z; month_first_def 23_640Z;
    is_window_def w; is_day_def w.from; is_day_def w.behind; from_to_def 0Z w.from 84_005Z; from_to_def 0Z w.behind 84_005Z
  | Steps s -> let w = { from = s.first; behind = s.last } in is_window_def w; is_day_def w.from; is_day_def w.behind; from_to_def 0Z w.from 84_005Z; from_to_def 0Z w.behind 84_005Z; from_to_def 1Z s.step 366Z; from_to_def 1Z s.length 366Z; Window_plain.windows_window_def l; steps_are_windows s s.first

(* {1 The line about a pixel} *)

let rec (sums_there @ total) (x : validity) (l : word list) (i : t) (j : t) (n : {n : t | 0Z <= n}) :
    {u : unit | let s = sums_at x l i j n in sums_many s = n && sums_fine s === dates_fine (dates_at l i n) && (not (numbers_fine (stored_at l j n)) || sums_within s)} =
  let s = sums_at x l i j n in sums_at_def x l i j n; dates_at_def l i n; stored_at_def l j n; sums_many_def s; sums_fine_def s; sums_within_def s; dates_fine_def (dates_at l i n); numbers_fine_def (stored_at l j n);
  if n = 0Z then () else begin
    sums_there x l (i + 2Z) (j + 1Z) (n - 1Z); sums_at_def x l (i + 2Z) (j + 1Z) (n - 1Z); dates_at_def l (i + 2Z) (n - 1Z);
    let v = (match word_at l j with Word v -> v | Odd -> None) in taken_as_def x v; Value_spec.valid_def x.low x.high v; Value_spec.is_up_to_def 1_000_000Z v end
[@@decreases n]
let (valid_is @ total) (l : word list) (v : t option) : {u : unit | taken_as (validity_at l) v === valid_word l v} =
  let x = validity_at l in validity_at_def l; taken_as_def x v; valid_word_def l v; Value_spec.valid_def x.low x.high v; match v with Some v -> outside_def x.low v x.high | None -> ()
let rec (braided_is @ total) (l : word list) (i : {i : t | 0Z <= i}) (j : {j : t | 0Z <= j}) (n : {n : t | 0Z <= n && all_numbers l i (2Z * n) && all_words l j n}) :
    {u : unit | let w = braided l (words_from l i) (words_from l j) n in are_sums w && sums_of w === sums_at (validity_at l) l i j n} =
  let w = braided l (words_from l i) (words_from l j) n in braided_def l (words_from l i) (words_from l j) n; sums_at_def (validity_at l) l i j n; are_sums_def w; sums_of_def w; all_numbers_def l i (2Z * n); all_words_def l j n;
  if n = 0Z then () else begin
    all_numbers_def l (i + 1Z) (2Z * n - 1Z); step_on l i; step_on l (i + 1Z); word_told l i; word_told l (i + 1Z); step_on l j; a_word l j; (match word_at l j with Word v -> valid_is l v | Odd -> ()); braided_is l (i + 2Z) (j + 1Z) (n - 1Z) end
[@@decreases n]
(* What a line has to be so that nothing in it is refused, as far as the pixels need it. *)
let[@def] fine_month (l : word list) : bool =
  let g = month_asked_at l in let n = number_at l 18Z in
  is_month_group g && 0Z <= n && n <= 1_000Z && all_numbers l 19Z (2Z * n) && dates_fine (dates_at l 19Z n) && from_to 1Z g.least_ 366Z && is_factor g.a_month && is_factor g.b_month && is_factor (number_at l 15Z) && is_factor (number_at l 16Z)
let (pixel_told @ total) (l : {l : word list | fine_month l}) (w : {w : window | is_window w}) (o : {o : t | 0Z <= o && all_words l (o + 1Z) (number_at l 18Z) && numbers_fine (stored_at l (o + 1Z) (number_at l 18Z))}) :
    {u : unit | Month_plain.month_right (pixel_line l w.from w.behind o) (Some 0Z :: month_answer (asked_of (month_asked_at l) w) (sums_at (validity_at l) l 19Z (o + 1Z) (number_at l 18Z)))} =
  let n = number_at l 18Z in let g = month_asked_at l in fine_month_def l; month_asked_at_def l; is_month_group_def g; let line = pixel_line l w.from w.behind o in pixel_line_def l w.from w.behind o; braided_is l 19Z (o + 1Z) n; sums_there (validity_at l) l 19Z (o + 1Z) n;
  copied_def l 10Z; copied_def l 11Z; copied_def l 12Z; copied_def l 13Z; copied_def l 14Z; copied_def l 18Z; Month_laws.month_told line; month_reply_def line; is_choice_def 0Z; from_to_def 0Z 0Z 1Z; month_ways_def 0Z w.from w.behind; asked_of_def g w;
  let q = asked_of g w in let s = sums_at (validity_at l) l 19Z (o + 1Z) n in month_refusal_def q s; bad_ways_def (One w)

(* {1 The mean of a cell} *)

(* Products in another order. *)
let (grouped @ total) (a : t) (b : t) (c : t) : {u : unit | a * (b * c) = a * b * c} = ()
let (last_two @ total) (a : t) (b : t) (c : t) : {u : unit | a * b * c = a * c * b} = ()
let (turned @ total) (a : t) (b : t) (c : t) : {u : unit | a * b * c = a * c * b && a * (b * c) = a * b * c} = grouped a b c; last_two a b c
let (crossed @ total) (a : t) (b : t) (c : t) (d : t) : {u : unit | a * b * (c * d) = a * c * (b * d)} =
  let p = a * b in let q = a * c in let _ : {u : unit | p * (c * d) = p * c * d} = grouped p c d in let _ : {u : unit | q * (b * d) = q * b * d} = grouped q b d in let _ : {u : unit | p * c = q * b} = last_two a b c in ()
let (half_worth @ total) (b : t) (n : t) (y : t) (u_ : {u_ : t | b * n = y * u_}) (s : t) : {u : unit | b * (n * s) = y * s * u_} = turned b n s; turned y u_ s
let (same_over @ total) (parts : t) (above : t) (below : {b : t | parts * b = above * 840Z}) (over : t) : {u : unit | parts * (below * over) = above * over * 840Z} = half_worth parts below above 840Z over
(* The number that stands under the figure, without the 840. *)
let[@def] under_of (by : t) (what : t) (f : found) : t = if what = 0Z then 1Z else if by = 1Z then f.days else 8Z * f.number_
let (figure_worth @ total) (by : t) (what : t) (f : {f : found | 1Z <= f.number_ && 1Z <= f.days}) (above : t) (below : {b : t | 1Z <= b && f.parts * b = 840Z * above}) :
    {u : unit | let e = month_figure by what f in let over = under_of by what f in 1Z <= e.under && 1Z <= below * over && e.over_ * (below * over) = above * e.under} =
  month_figure_def by what f; under_of_def by what f; let over = under_of by what f in Quotient_laws.product_up below over; same_over f.parts above below over
(* The figure of the definition and the fraction of the second statement have the same worth. *)
let (figure_is @ total) (l : {l : word list | fine_month l}) (w : {w : window | is_window w}) (o : {o : t | 0Z <= o && all_words l (o + 1Z) (number_at l 18Z)}) :
    {u : unit | let g = month_asked_at l in let f = found_in g.by_ w (sums_at (validity_at l) l 19Z (o + 1Z) (number_at l 18Z)) in let e = month_figure g.by_ g.what_by f in
      let p = true_figure l w.from w.behind (braided l (words_from l 19Z) (words_from l (o + 1Z)) (number_at l 18Z)) in
      month_reason g.by_ g.least_ f <> 0Z || (1Z <= e.under && 1Z <= p.Month_plain.below_ && e.over_ * p.Month_plain.below_ = p.Month_plain.above_ * e.under)} =
  let n = number_at l 18Z in let g = month_asked_at l in fine_month_def l; month_asked_at_def l; is_month_group_def g; Figures_laws.choice_said g.what_by; Figures_laws.choice_said g.by_; braided_is l 19Z (o + 1Z) n; sums_there (validity_at l) l 19Z (o + 1Z) n; let b = braided l (words_from l 19Z) (words_from l (o + 1Z)) n in
  Month_laws.threes_are b; Month_laws.fine_is b; let x = { Month_plain.by_days = number_at l 10Z = 1Z; start = w.from; stop = w.behind } in Month_laws.same_frame_def x g.by_ w; Month_laws.sums_are x g.by_ w b; true_figure_def l w.from w.behind b;
  let f = found_in g.by_ w (sums_of b) in let s = Month_plain.sum_of_shares x b in month_reason_def g.by_ g.least_ f;
  if month_reason g.by_ g.least_ f <> 0Z then () else begin
    under_of_def g.by_ g.what_by f; figure_worth g.by_ g.what_by f s.Month_plain.above_ s.Month_plain.below_ end
(* Equal quotients stay equal when both sides get a factor. *)
let (both_times @ total) (x : t) (n : t) (y : t) (u_ : {u_ : t | x * n = y * u_}) (g : t) (s : t) : {u : unit | g * x * (s * n) = g * y * s * u_} =
  crossed g x s n; crossed g y s u_; turned (g * y) s u_; let _ : {u : unit | g * s * (x * n) = g * s * (y * u_)} = () in ()
let (sum_times @ total) (a : t) (b : t) (k : t) : {u : unit | (a + b) * k = a * k + b * k} = ()
(* [a/u] and [c/k] have one worth, and so have [b/v] and [d/k]: so have the sums. *)
let (same_under @ total) (a : t) (b : t) (k : t) (c : t) (d : t) (u_ : {u_ : t | a * k = c * u_ && b * k = d * u_}) : {u : unit | (a + b) * k = (c + d) * u_} = sum_times a b k; sum_times c d u_
let (half_under @ total) (a : t) (k : t) (c : t) (u_ : {u_ : t | a * k = c * u_}) (v_ : t) : {u : unit | a * v_ * k = c * (u_ * v_)} = turned a v_ k; turned c u_ v_
let (other_under @ total) (a : t) (b : t) (k : t) (c : t) (d : t) (u_ : {u_ : t | a * k = c * u_}) (v_ : {v_ : t | b * k = d * v_}) : {u : unit | (a * v_ + b * u_) * k = (c + d) * (u_ * v_)} =
  half_under a k c u_ v_; half_under b k d v_ u_; let _ : {u : unit | v_ * u_ = u_ * v_} = () in sum_times (a * v_) (b * u_) k; sum_times c d (u_ * v_)
let (plus_worth @ total) (e : {e : exact | 1Z <= e.under}) (p : {p : exact | 1Z <= p.under}) (k : t) (c : {c : t | e.over_ * k = c * e.under}) (d : {d : t | p.over_ * k = d * p.under}) : {u : unit | let r = plus e p in 1Z <= r.under && r.over_ * k = (c + d) * r.under} =
  plus_def e p;
  if e.under = p.under then same_under e.over_ p.over_ k c d e.under
  else begin
    let _ : {u : unit | 1Z <= e.under * p.under} = Quotient_laws.product_up e.under p.under in
    let _ : {u : unit | (e.over_ * p.under + p.over_ * e.under) * k = (c + d) * (e.under * p.under)} = other_under e.over_ p.over_ k c d e.under p.under in () end
let (part_added @ total) (g : t) (e : {e : exact | 1Z <= e.under}) (p : {p : exact | 1Z <= p.under}) (fa : t) (fb : {fb : t | 1Z <= fb && e.over_ * fb = fa * e.under}) (sa : t) (sb : {sb : t | 1Z <= sb && p.over_ * sb = sa * p.under}) :
    {u : unit | let r = plus { over_ = g * e.over_; under = e.under } p in 1Z <= r.under && 1Z <= sb * fb && r.over_ * (sb * fb) = (sa * fb + g * fa * sb) * r.under} =
  Quotient_laws.product_up sb fb; both_times e.over_ fb fa e.under g sb; half_worth p.over_ sb sa p.under fb; plus_worth { over_ = g * e.over_; under = e.under } p (sb * fb) (g * fa * sb) (sa * fb)

(* {1 The pixels of one window} *)

(* Four values in front of [more], and a number of values that is four more. *)
let (four_more @ total) (v : t option) (why : t option) (n : t option) (days : t option) (more : t option list) (k : {k : t | 0Z <= k}) :
    {u : unit | let a = v :: why :: n :: days :: more in size a = size more + 4Z && back_of a (k + 4Z) === back_of more k} =
  let d = days :: more in let c = n :: d in let b = why :: c in let a = v :: b in size_def a; size_def b; size_def c; size_def d; back_of_def a (k + 4Z); back_of_def b (k + 3Z); back_of_def c (k + 2Z); back_of_def d (k + 1Z)
(* The sums of the definition and those of the second statement say the same. *)
let[@def] same_sums (g : gathered) (s : together) : bool =
  s.known_ = g.number_of && s.heavy = g.weighed && 0Z <= g.number_of && g.number_of <= g.weighed && 1Z <= g.product.under && 1Z <= s.share.Month_plain.below_
  && g.product.over_ * s.share.Month_plain.below_ = s.share.Month_plain.above_ * g.product.under
(* One more pixel, of weight [g], with the figure [e] in the definition and [f] in the second statement. *)
let (one_more @ total) (g : {g : t | 1Z <= g}) (e : {e : exact | 1Z <= e.under}) (f : {f : Month_plain.fraction | 1Z <= f.Month_plain.below_ && e.over_ * f.Month_plain.below_ = f.Month_plain.above_ * e.under}) (r : gathered) (s : {s : together | same_sums r s}) :
    {u : unit | let z = s.share in
      same_sums { number_of = r.number_of + 1Z; weighed = r.weighed + g; product = plus { over_ = g * e.over_; under = e.under } r.product }
        { known_ = s.known_ + 1Z; heavy = s.heavy + g; share = { Month_plain.above_ = z.Month_plain.above_ * f.Month_plain.below_ + g * f.Month_plain.above_ * z.Month_plain.below_; below_ = z.Month_plain.below_ * f.Month_plain.below_ } }} =
  same_sums_def r s; let z = s.share in let p2 = plus { over_ = g * e.over_; under = e.under } r.product in
  same_sums_def { number_of = r.number_of + 1Z; weighed = r.weighed + g; product = p2 }
    { known_ = s.known_ + 1Z; heavy = s.heavy + g; share = { Month_plain.above_ = z.Month_plain.above_ * f.Month_plain.below_ + g * f.Month_plain.above_ * z.Month_plain.below_; below_ = z.Month_plain.below_ * f.Month_plain.below_ } };
  part_added g e r.product f.Month_plain.above_ f.Month_plain.below_ z.Month_plain.above_ z.Month_plain.below_
(* The four values of one pixel, and the worth of its figure. *)
let (one_pixel @ total) (l : {l : word list | fine_month l}) (w : {w : window | is_window w}) (o : {o : t | 0Z <= o && all_words l (o + 1Z) (number_at l 18Z) && numbers_fine (stored_at l (o + 1Z) (number_at l 18Z))}) :
    {u : unit | let g = month_asked_at l in let sums = sums_at (validity_at l) l 19Z (o + 1Z) (number_at l 18Z) in let f = found_in g.by_ w sums in let e = month_figure g.by_ g.what_by f in
      let p = true_figure l w.from w.behind (braided l (words_from l 19Z) (words_from l (o + 1Z)) (number_at l 18Z)) in
      match month_answer (asked_of g w) sums with
      | [ v; why; number; days ] ->
        Month_plain.month_right (pixel_line l w.from w.behind o) [ Some 0Z; v; why; number; days ] && Figure_plain.is_value why 0Z === (month_reason g.by_ g.least_ f = 0Z)
        && (month_reason g.by_ g.least_ f <> 0Z || (1Z <= e.under && 1Z <= p.Month_plain.below_ && e.over_ * p.Month_plain.below_ = p.Month_plain.above_ * e.under))
      | _ -> false} =
  let g = month_asked_at l in let q = asked_of g w in let sums = sums_at (validity_at l) l 19Z (o + 1Z) (number_at l 18Z) in pixel_told l w o; figure_is l w o; month_answer_def q sums; asked_of_def g w; window_in_def q.ways; windows_of_def (One w);
  Figure_plain.is_value_def (Some (month_reason g.by_ g.least_ (found_in g.by_ w sums))) 0Z
let rec (pixels_told @ total) (l : {l : word list | fine_month l}) (w : {w : window | is_window w}) (o : {o : t | 0Z <= o}) (m : {m : t | 0Z <= m && are_pixels l o m (number_at l 18Z)})
    (r : {r : t option list | let p = pixels_there (validity_at l) l o m (number_at l 18Z) in pixels_fine p && weights_fine p}) :
    {u : unit | let g = month_asked_at l in let p = pixels_there (validity_at l) l o m (number_at l 18Z) in let a = each_pixel g w p r in
      pixels_right l w.from w.behind o m a && 4Z * m <= size a && back_of a (4Z * m) === r && same_sums (gathered_in g w p) (together_of l w.from w.behind o m a)} =
  let n = number_at l 18Z in let g = month_asked_at l in let x = validity_at l in let p = pixels_there x l o m n in let a = each_pixel g w p r in fine_month_def l; pixels_there_def x l o m n; are_pixels_def l o m n; pixels_fine_def p; weights_fine_def p; each_pixel_def g w p r;
  gathered_in_def g w p; pixels_right_def l w.from w.behind o m a; together_of_def l w.from w.behind o m a;
  if m = 0Z then begin same_sums_def (gathered_in g w p) (together_of l w.from w.behind o m a); back_of_def a 0Z; values_up a end
  else begin
    let o2 = o + 1Z + n in let more = pixels_there x l o2 (m - 1Z) n in pixels_told l w o2 (m - 1Z) r; let q = asked_of g w in let sums = sums_at x l 19Z (o + 1Z) n in one_pixel l w o;
    let later = each_pixel g w more r in let s2 = together_of l w.from w.behind o2 (m - 1Z) later in let e2 = gathered_in g w more in let f = found_in g.by_ w sums in let why = month_reason g.by_ g.least_ f in
    (match month_answer q sums with [ v; why; number; days ] -> four_more v why number days later (4Z * (m - 1Z)) | _ -> ());
    from_to_def 1Z (number_at l o) 1_000_000_000_000Z;
    if why <> 0Z then () else begin
      let t_ = true_figure l w.from w.behind (braided l (words_from l 19Z) (words_from l (o + 1Z)) n) in
      one_more (number_at l o) (month_figure g.by_ g.what_by f) t_ e2 s2 end end
[@@decreases m]

(* {1 The cell in one window, and all windows} *)

(* The pixels of a line that is not refused. *)
let[@def] fine_cell (l : word list) : bool =
  let p = all_pixels l in let m = number_at l 17Z in fine_month l && 0Z <= m && are_pixels l (pixels_at l) m (number_at l 18Z) && pixels_fine p && weights_fine p
let (fraction_times @ total) (over : t) (below : {b : t | 1Z <= b}) (above : t) (under : {u_ : t | 1Z <= u_ && over * below = above * u_}) (a : t) (k : {k : t | 1Z <= k}) : {u : unit | 1Z <= under * k && 1Z <= below * k && over * a * (below * k) = above * a * (under * k)} =
  Quotient_laws.product_up under k; Quotient_laws.product_up below k; crossed over a below k; crossed above a under k
let (cell_told @ total) (l : {l : word list | fine_month l}) (g : gathered) (s : {s : together | same_sums g s}) :
    {u : unit | (match cell_values (cell_asked_at l) g with [ v; why; n; weighed ] -> cell_right l s v why n weighed | _ -> false) && (g.number_of = 0Z || 1Z <= s.share.Month_plain.below_ * (s.heavy * number_at l 16Z))} =
  let c = cell_asked_at l in cell_asked_at_def l; fine_month_def l; same_sums_def g s; cell_values_def c g; is_factor_def (number_at l 16Z); from_to_def 1Z (number_at l 16Z) 100_000Z;
  let why = if g.number_of = 0Z then 1Z else 0Z in Figure_plain.is_value_def (Some why) why; Figure_plain.is_value_def (Some g.number_of) g.number_of; Figure_plain.is_value_def (Some g.weighed) g.weighed;
  match cell_values c g with
  | [ v; w; n; h ] ->
    cell_right_def l s v w n h;
    if g.number_of = 0Z then () else begin
      let k = g.weighed * number_at l 16Z in let a = number_at l 15Z in let z = s.share in let p = g.product in Quotient_laws.product_up g.weighed (number_at l 16Z); fraction_times p.over_ z.Month_plain.below_ z.Month_plain.above_ p.under a k;
      let r = nearest (p.over_ * a) (p.under * k) in Place_laws.nearest_is (p.over_ * a) (p.under * k); Quotient_laws.same_worth (p.over_ * a) (p.under * k) (z.Month_plain.above_ * a) (z.Month_plain.below_ * k) r end
  | _ -> ()
let rec (cells_told @ total) (l : {l : word list | fine_cell l}) (q : {q : cell_asked | q.month_in === month_asked_at l && q.cell_in === cell_asked_at l}) (ws : {ws : window list | are_windows ws}) : {u : unit | cells_right l (days_of ws) (cells_for q (all_pixels l) ws)} =
  let p = all_pixels l in let r = cells_for q p ws in fine_cell_def l; all_pixels_def l; are_windows_def ws; days_of_def ws; cells_for_def q p ws; cells_right_def l (days_of ws) r;
  match ws with
  | [] -> ()
  | w :: rest ->
    let m = number_at l 17Z in let o = pixels_at l in pixels_at_def l; let g = month_asked_at l in cells_told l q rest; let next = cells_for q p rest in fine_month_def l; pixels_told l w o m next; let later = each_pixel g w p next in
    let e = gathered_in g w p in let s = together_of l w.from w.behind o m later in cell_told l e s

(* {1 No other answer} *)

let rec (pixels_one @ total) (l : {l : word list | fine_month l}) (w : {w : window | is_window w}) (o : {o : t | 0Z <= o}) (m : {m : t | 0Z <= m && are_pixels l o m (number_at l 18Z) && pixels_fine (pixels_there (validity_at l) l o m (number_at l 18Z))})
    (a : {a : t option list | pixels_right l w.from w.behind o m a}) : {u : unit | a === each_pixel (month_asked_at l) w (pixels_there (validity_at l) l o m (number_at l 18Z)) (back_of a (4Z * m))} =
  let n = number_at l 18Z in let x = validity_at l in let g = month_asked_at l in let p = pixels_there x l o m n in let r = back_of a (4Z * m) in fine_month_def l; pixels_there_def x l o m n; are_pixels_def l o m n; pixels_fine_def p; each_pixel_def g w p r; pixels_right_def l w.from w.behind o m a;
  if m = 0Z then back_of_def a 0Z
  else begin
    let q = asked_of g w in let sums = sums_at x l 19Z (o + 1Z) n in one_pixel l w o;
    match a, month_answer q sums with
    | v :: why :: number :: days :: more, [ v'; why'; number'; days' ] ->
      four_more v why number days more (4Z * (m - 1Z)); Month_laws.month_one (pixel_line l w.from w.behind o) [ Some 0Z; v; why; number; days ] [ Some 0Z; v'; why'; number'; days' ]; pixels_one l w (o + 1Z + n) (m - 1Z) more
    | _ -> () end
[@@decreases m]
let (cell_one @ total) (l : word list) (s : {s : together | s.known_ = 0Z || 1Z <= s.share.Month_plain.below_ * (s.heavy * number_at l 16Z)}) (v : t option) (why : t option) (n : t option) (h : {h : t option | cell_right l s v why n h})
    (v' : t option) (why' : t option) (n' : t option) (h' : {h' : t option | cell_right l s v' why' n' h'}) : {u : unit | v === v' && why === why' && n === n' && h === h'} =
  cell_right_def l s v why n h; cell_right_def l s v' why' n' h'; Figure_laws.value_same why why' (if s.known_ = 0Z then 1Z else 0Z); Figure_laws.value_same n n' s.known_; Figure_laws.value_same h h' s.heavy;
  match v, v' with Some r, Some r' -> Place_laws.nearest_one (s.share.Month_plain.above_ * number_at l 15Z) (s.share.Month_plain.below_ * (s.heavy * number_at l 16Z)) r r' | _ -> ()
let rec (cells_one @ total) (l : {l : word list | fine_cell l}) (q : {q : cell_asked | q.month_in === month_asked_at l && q.cell_in === cell_asked_at l}) (ws : {ws : window list | are_windows ws}) (a : {a : t option list | cells_right l (days_of ws) a}) :
    {u : unit | a === cells_for q (all_pixels l) ws} =
  let p = all_pixels l in fine_cell_def l; all_pixels_def l; are_windows_def ws; days_of_def ws; cells_for_def q p ws; cells_right_def l (days_of ws) a;
  match ws, a with
  | w :: rest, v :: why :: n :: h :: later ->
    let m = number_at l 17Z in let o = pixels_at l in pixels_at_def l; let g = month_asked_at l in fine_month_def l; let next = back_of later (4Z * m) in cells_one l q rest next; pixels_one l w o m later; pixels_told l w o m next;
    let e = gathered_in g w p in let s = together_of l w.from w.behind o m later in cell_told l e s; same_sums_def e s;
    (match cell_values (cell_asked_at l) e with [ v'; why'; n'; h' ] -> cell_one l s v why n h v' why' n' h' | _ -> ())
  | _ -> ()

(* {1 The whole line} *)

(* A line with no refusal: its pixels are fine, its windows are windows, and the answer about the windows is right. *)
let (not_refused @ total) (l : {l : word list | months_question l && first_reason (months_checks l) = 0Z}) (x : {x : ways | Figures_laws.ways_asked l === Some x}) :
    {u : unit | let ws = windows_of x in fine_cell l && are_windows ws && Window_plain.windows_right (zoneless_line l) (Some 0Z :: Some (amount_of ws) :: days_of ws)} =
  let q = cell_question l x in let n = number_at l 18Z in cell_refused l x; cell_question_def l x; cell_refusal_def q (dates_at l 19Z n) (all_pixels l); months_question_def l; month_asked_at_def l; cell_asked_at_def l; fine_cell_def l; fine_month_def l; group_is l; from_to_def 1Z (number_at l 17Z) 1_000Z;
  let p1 = number_at l 1Z in let p2 = number_at l 2Z in let p3 = number_at l 3Z in let p4 = number_at l 4Z in let p5 = number_at l 5Z in let p6 = number_at l 6Z in Figures_laws.ways_asked_def l; zoneless_is l; zone_is 0Z; no_zone_def 0Z; Figures_laws.windows_right_there p1 p2 p3 p4 p5 p6 0Z;
  let z = zoneless_line l in Figures_laws.windows_places p1 p2 p3 p4 p5 p6 0Z; Figures_laws.windows_read p1 p2 p3 p4 p5 p6 0Z; way_of_def p1 p2 p3 p4 p5 p6; Window_laws.same_ways_def z x; from_to_def 0Z p6 2Z; ways_are_windows z x
let (months_told @ total) (l : word list) : {u : unit | months_right l (cell_reply l)} =
  let a = cell_reply l in months_right_def l a; cell_reply_def l; cell_read_is l; ends_right_def (months_question l) (months_checks l) (Window_plain.windows_right (zoneless_line l) (windows_part a) && cells_right l (back_of (windows_part a) 2Z) (figures_part a)) a; alone_told 2Z;
  match cell_read l, Figures_laws.ways_asked l with
  | Some r, Some x ->
    let q = cell_question l x in cell_question_def l x; let p = all_pixels l in cell_refused l x; let why = cell_refusal q (dates_at l 19Z (number_at l 18Z)) p in alone_told why;
    if why <> 0Z then () else begin
      not_refused l x; let ws = windows_of x in let c = cells_for q p ws in cells_told l q ws; Figures_laws.parts_are ws c; begins_told (Some (amount_of ws) :: Figures_spec.joined (days_of ws) c) end
  | _ -> ()
let (months_one @ total) (l : word list) (a : {a : t option list | months_right l a}) (b : {b : t option list | months_right l b}) : {u : unit | a === b} =
  months_right_def l a; months_right_def l b;
  ends_one (months_question l) (months_checks l) a b (Window_plain.windows_right (zoneless_line l) (windows_part a) && cells_right l (back_of (windows_part a) 2Z) (figures_part a))
    (Window_plain.windows_right (zoneless_line l) (windows_part b) && cells_right l (back_of (windows_part b) 2Z) (figures_part b)) (fun _ ->
    cell_read_is l;
    match Figures_laws.ways_asked l with
    | None -> ()
    | Some x ->
      not_refused l x; let q = cell_question l x in cell_question_def l x; let ws = windows_of x in let z = zoneless_line l in months_checks_def l; months_question_def l; zoneless_is l;
      Figures_laws.windows_places (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) 0Z; no_zone_def 0Z; first_reason_def (months_checks l); (match months_checks l with _ :: r -> first_reason_def r | [] -> ());
      let f = Some 0Z :: Some (amount_of ws) :: days_of ws in Figures_laws.parts_are ws []; Window_laws.windows_one z (windows_part a) f; back_of_def f 2Z; let g = Some (amount_of ws) :: days_of ws in back_of_def g 1Z; back_of_def (days_of ws) 0Z;
      Figures_laws.same_windows z a b; cells_one l q ws (figures_part a); cells_one l q ws (figures_part b))
