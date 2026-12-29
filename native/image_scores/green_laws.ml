(* The condition of the vegetation of section 3 is right by the second statement, and no other answer is. *)
open Bigint
open Word_spec
open Asked_spec
open Range_spec
open Green_spec
open Reading_laws
open Plain
open Plain_range
open Plain_green
open Range_laws
open Part_laws

(* {1 One image} *)

let rec (span_is @ total) (w : window) (f : t) (n : {n : t | 0Z <= n}) : {u : unit | let x = earlier w.behind (f + n) - later w.from f in days_inside w f n = (if x < 0Z then 0Z else x)} =
  days_inside_def w f n; earlier_def w.behind (f + n); later_def w.from f; if n = 0Z then () else begin span_is w f (n - 1Z); earlier_def w.behind (f + n - 1Z); off_def w.from (f + n - 1Z) (w.behind - 1Z) end
[@@decreases n]
let (belongs_is @ total) (i : {i : inside | inside_in i}) (w : window) (f : t) : {u : unit | belongs i w f === takes i w f} =
  inside_in_def i; belongs_def i w f; takes_def i w f; off_def w.from f (w.behind - 1Z); span_is w f 8Z; match i with Start -> () | Days n -> in__def 1Z n 8Z
let (ratio_is @ total) (g : green_asked) (u : t option) (v : t option) : {ok : unit | maybe (index g u v) === ratio g u v && maybe_up (ratio g u v)} =
  let f = index g u v in index_def g u v; ratio_def g u v; maybe_def f; maybe_up_def (ratio g u v); (match f with Some p -> part_of_def p; is_up_def (part_of p) | None -> ());
  match u, v with Some u, Some v -> is_usable_def g u; is_usable_def g v; off_def g.lo u g.hi; off_def g.lo v g.hi | _ -> ()
let[@def] which_of (second : bool) : which = if second then Second else First
let (value_is @ total) (g : green_asked) (second : bool) (s : shot) : {ok : unit | maybe (index_of g second s) === value_at g (which_of second) s && maybe_up (value_at g (which_of second) s)} =
  index_of_def g second s; which_of_def second; value_at_def g (which_of second) s; ratio_is g s.near s.red; ratio_is g s.third s.near; ratio_is g s.near s.third
let (clear_is @ total) (quality : t option) : {ok : unit | is_clear quality === looks_clear quality} =
  is_clear_def quality; looks_clear_def quality;
  match quality with
  | None -> ()
  | Some v ->
    digit_is_1_def v 1Z; digit_is_1_def v 2Z; digit_is_1_def v 4Z; digit_is_1_def v 1_024Z;
    let _ : {ok : unit | (v / 4Z mod 2Z = 1Z) === not (v mod 8Z < 4Z)} = () in let _ : {ok : unit | (v / 1_024Z mod 2Z = 1Z) === not (v mod 2_048Z < 1_024Z)} = () in
    let _ : {ok : unit | v mod 4Z = 2Z * (v / 2Z mod 2Z) + v / 1Z mod 2Z} = () in ()

(* {1 The value of a window} *)

let[@def] fraction_of (p : part) : fraction = { top = p.over_; low = p.under_ }
let (there_and_back @ total) (p : fraction) : {ok : unit | fraction_of (part_of p) === p} = part_of_def p; fraction_of_def (part_of p)
let[@def] rec filled (mean : bool) (p : pool) (l : part list) : pool = match l with [] -> p | v :: r -> filled mean (with_value mean p (fraction_of v)) r
let rec (poured_is @ total) (g : {g : green_asked | inside_in g.inside}) (second : bool) (w : window) (starts : t list) (l : shot list) (p : pools) :
    {ok : unit | let x = which_of second in poured g w (looks g second starts l) p === { of_clear = filled g.mean p.of_clear (taken g x w true starts l); of_all = filled g.mean p.of_all (taken g x w false starts l) }
      && all_up (taken g x w true starts l) && all_up (taken g x w false starts l)} =
  let x = which_of second in let k = looks g second starts l in let good = taken g x w true starts l in let every = taken g x w false starts l in
  looks_def g second starts l; poured_def g w k p; taken_def g x w true starts l; taken_def g x w false starts l; all_up_def good; all_up_def every; filled_def g.mean p.of_clear good; filled_def g.mean p.of_all every;
  match starts, l with
  | f :: later_, s :: r ->
    belongs_is g.inside w f; clear_is s.quality; value_is g second s; let v = index_of g second s in maybe_def v; maybe_up_def (value_at g x s); (match v with Some v -> there_and_back v | None -> ());
    let q = if belongs g.inside w f then (match v with Some v -> { of_clear = (if is_clear s.quality then with_value g.mean p.of_clear v else p.of_clear); of_all = with_value g.mean p.of_all v } | None -> p) else p in
    poured_is g second w later_ r q
  | _ -> ()
let (sum_on @ total) (a : t) (b : t) (c : t) (d : t) (s : t) (u : t) : {ok : unit | (a * d + c * b) * u + b * d * s = a * (d * u) + b * (c * u + d * s) && b * d * u = b * (d * u)} = ()
let rec (added_is @ total) (p : {p : pool | 1Z <= p.held}) (l : part list) :
    {ok : unit | let q = filled true p l in q.held = p.held + amount_of l && q.all.top = p.all.top * sum_under l + p.all.low * sum_over l && q.all.low = p.all.low * sum_under l} =
  filled_def true p l; amount_of_def l; sum_under_def l; sum_over_def l;
  match l with [] -> () | v :: r -> let f = fraction_of v in fraction_of_def v; with_value_def true p f; plus__def p.all f; added_is (with_value true p f) r; amount_is r; sum_on p.all.top p.all.low v.over_ v.under_ (sum_over r) (sum_under r)
let rec (raised_is @ total) (p : {p : pool | 1Z <= p.held && is_up (part_of p.all)}) (l : {l : part list | all_up l}) :
    {ok : unit | let q = filled false p l in q.held = p.held + amount_of l && part_of q.all === larger_one (part_of p.all) (largest_in l)} =
  filled_def false p l; amount_of_def l; all_up_def l; larger_one_def (part_of p.all) (largest_in l); largest_in_def l;
  match l with
  | [] -> ()
  | v :: r -> let f = fraction_of v in fraction_of_def v; part_of_def f; with_value_def false p f; less_is p.all f; larger_one_def (part_of p.all) (Some v); amount_is r; raised_is (with_value false p f) r; largest_on (part_of p.all) v r
let rec (sums_up @ total) (l : {l : part list | all_up l}) : {ok : unit | 0Z < sum_under l} = all_up_def l; sum_under_def l; match l with [] -> () | v :: r -> is_up_def v; sums_up r; up_product v.under_ (sum_under r)
let (level_is @ total) (g : green_asked) (l : {l : part list | all_up l}) :
    {ok : unit | let p = filled g.mean (empty ()) l in maybe (level g.mean p) === figure_of g l && maybe_up (figure_of g l) && (p.held <> 0Z) === not (is_none_in l) && (figure_of g l === None) === is_none_in l} =
  let e = empty () in let p = filled g.mean e l in empty_def (); filled_def g.mean e l; figure_of_def g l; is_none_in_def l; maybe_up_def (figure_of g l); all_up_def l; let y = level g.mean p in level_def g.mean p; maybe_def y;
  (match y with Some f -> part_of_def f; is_up_def (part_of f) | None -> ());
  match l with
  | [] -> ()
  | v :: r ->
    let f = fraction_of v in let q = with_value g.mean e f in with_value_def g.mean e f; fraction_of_def v; part_of_def f; part_of_def p.all; amount_is r; amount_of_def l;
    if g.mean then begin added_is q r; sum_over_def l; sum_under_def l; sums_up l; up_product (sum_under l) (amount_of l) end
    else begin raised_is q r; largest_in_def l; larger_one_def v (largest_in r); largest_up l; maybe_up_def (largest_in l) end
let (found_is @ total) (g : {g : green_asked | inside_in g.inside}) (second : bool) (w : window) (l : shot list) :
    {ok : unit | let x = which_of second in let f = found_in g w (looks g second g.starts l) in maybe f.level_ === window_value g x w l && f.cloudy === is_cloudy g x w l && maybe_up (window_value g x w l)} =
  let x = which_of second in found_in_def g w (looks g second g.starts l); window_value_def g x w l; is_cloudy_def g x w l; let e = empty () in poured_is g second w g.starts l { of_clear = e; of_all = e };
  let good = taken g x w true g.starts l in let every = taken g x w false g.starts l in level_is g good; level_is g every; let none = (None : fraction option) in maybe_def none; match g.clouds with Last | Never | All -> ()

(* {1 The condition} *)

let[@def] rec ranged (r : range) (l : part list) : range = match l with [] -> r | v :: rest -> ranged (widened r (fraction_of v)) rest
let rec (range_is @ total) (g : {g : green_asked | inside_in g.inside}) (second : bool) (windows : window list) (l : shot list) (r : range) :
    {ok : unit | let x = which_of second in range_over g (looks g second g.starts l) windows r === ranged r (range_values g x windows l) && all_up (range_values g x windows l)} =
  let x = which_of second in let k = looks g second g.starts l in let y = range_values g x windows l in range_over_def g k windows r; range_values_def g x windows l; ranged_def r y; all_up_def y;
  match windows with
  | [] -> ()
  | w :: rest ->
    found_is g second w l; let f = found_in g w k in maybe_def f.level_; maybe_up_def (window_value g x w l); (match f.level_ with Some v -> there_and_back v | None -> ());
    range_is g second rest l (match f.level_ with Some v -> if g.leaves && f.cloudy then r else widened r v | None -> r)
let rec (widest_is @ total) (r : {r : range | 1Z <= r.counted && is_up (part_of r.smallest) && is_up (part_of r.largest)}) (l : {l : part list | all_up l}) :
    {ok : unit | let q = ranged r l in q.counted = r.counted + amount_of l && part_of q.smallest === smaller_one (part_of r.smallest) (smallest_in l) && part_of q.largest === larger_one (part_of r.largest) (largest_in l)} =
  ranged_def r l; amount_of_def l; all_up_def l; larger_one_def (part_of r.largest) (largest_in l); smaller_one_def (part_of r.smallest) (smallest_in l); largest_in_def l; smallest_in_def l;
  match l with
  | [] -> ()
  | v :: rest ->
    let f = fraction_of v in fraction_of_def v; part_of_def f; widened_def r f; less_is f r.smallest; less_is r.largest f; larger_one_def (part_of r.largest) (Some v); smaller_one_def (part_of r.smallest) (Some v); amount_is rest;
    widest_is (widened r f) rest; largest_on (part_of r.largest) v rest; smallest_on (part_of r.smallest) v rest
let (whole_range @ total) (l : {l : part list | all_up l}) :
    {ok : unit | let q = ranged (no_range ()) l in q.counted = amount_of l && (match l with [] -> true | _ :: _ -> smallest_in l === Some (part_of q.smallest) && largest_in l === Some (part_of q.largest) && is_up (part_of q.smallest) && is_up (part_of q.largest))} =
  let e = no_range () in no_range_def (); ranged_def e l; amount_of_def l; all_up_def l; smallest_in_def l; largest_in_def l;
  match l with
  | [] -> ()
  | v :: rest ->
    let f = fraction_of v in fraction_of_def v; part_of_def f; widened_def e f; amount_is rest; widest_is (widened e f) rest; larger_one_def v (largest_in rest); smaller_one_def v (smallest_in rest); largest_up l; smallest_up l;
    maybe_up_def (largest_in l); maybe_up_def (smallest_in l)
(* With v = a / b, low = c / d and high = e / f: the difference is below 0 when v < low, and above that of the ends when high < v. *)
let (cut_is @ total) (a : t) (b : {b : t | 0Z < b}) (c : t) (d : {d : t | 0Z < d}) (e : t) (f : {f : t | 0Z < f}) :
    {ok : unit | (a * d < c * b) === ((a * d - c * b) * f < 0Z) && (e * b < a * f) === (b * (e * d - c * f) < (a * d - c * b) * f)} =
  times_order (a * d - c * b) 0Z f; times_order (e * b) (a * f) d; let _ : {ok : unit | b * (e * d - c * f) - (a * d - c * b) * f = e * b * d - a * f * d} = () in ()
let (parts_cut @ total) (a : {p : part | is_up p}) (c : {p : part | is_up p}) (e : {p : part | is_up p}) :
    {ok : unit | (a.over_ * c.under_ < c.over_ * a.under_) === ((a.over_ * c.under_ - c.over_ * a.under_) * e.under_ < 0Z)
      && (e.over_ * a.under_ < a.over_ * e.under_) === (a.under_ * (e.over_ * c.under_ - c.over_ * e.under_) < (a.over_ * c.under_ - c.over_ * a.under_) * e.under_)} =
  is_up_def a; is_up_def c; is_up_def e; cut_is a.over_ a.under_ c.over_ c.under_ e.over_ e.under_
let (place_up @ total) (v : {v : part | is_up v}) (low : {p : part | is_up p}) (high : {p : part | is_up p && low.over_ * p.under_ < p.over_ * low.under_}) :
    {ok : unit | 0Z < v.under_ * (high.over_ * low.under_ - low.over_ * high.under_)} =
  is_up_def v; up_product v.under_ (high.over_ * low.under_ - low.over_ * high.under_)
let (smaller_told @ total) (p : fraction) (q : fraction) : {ok : unit | smaller p q === ((part_of p).over_ * (part_of q).under_ < (part_of q).over_ * (part_of p).under_)} = smaller_def p q; part_of_def p; part_of_def q
let (fields_same @ total) (v : fraction) (low : fraction) (high : fraction) :
    {ok : unit | let a = part_of v in let c = part_of low in let e = part_of high in
      (a.over_ * c.under_ - c.over_ * a.under_) * e.under_ = (v.top * low.low - low.top * v.low) * high.low && a.under_ * (e.over_ * c.under_ - c.over_ * e.under_) = v.low * (high.top * low.low - low.top * high.low)} =
  part_of_def v; part_of_def low; part_of_def high
let (place_told @ total) (v : fraction) (r : range) :
    {ok : unit | let low = r.smallest in let high = r.largest in part_of (place v r) === (if smaller v low then { over_ = 0Z; under_ = 1Z } else if smaller high v then { over_ = 1Z; under_ = 1Z }
      else { over_ = (v.top * low.low - low.top * v.low) * high.low; under_ = v.low * (high.top * low.low - low.top * high.low) })} =
  place_def v r; part_of_def (place v r)
let (between_told @ total) (a : {p : part | is_up p}) (c : {p : part | is_up p}) (e : {p : part | is_up p}) :
    {ok : unit | between_ a c e === (if a.over_ * c.under_ < c.over_ * a.under_ then { over_ = 0Z; under_ = 1Z } else if e.over_ * a.under_ < a.over_ * e.under_ then { over_ = 1Z; under_ = 1Z }
      else { over_ = (a.over_ * c.under_ - c.over_ * a.under_) * e.under_; under_ = a.under_ * (e.over_ * c.under_ - c.over_ * e.under_) })} =
  between__def a c e; cut_def { over_ = (a.over_ * c.under_ - c.over_ * a.under_) * e.under_; under_ = a.under_ * (e.over_ * c.under_ - c.over_ * e.under_) }; parts_cut a c e
let (place_is @ total) (v : {v : fraction | is_up (part_of v)}) (r : {r : range | is_up (part_of r.smallest) && is_up (part_of r.largest) && smaller r.smallest r.largest}) :
    {ok : unit | part_of (place v r) === between_ (part_of v) (part_of r.smallest) (part_of r.largest) && is_up (part_of (place v r))} =
  let a = part_of v in let c = part_of r.smallest in let e = part_of r.largest in place_told v r; between_told a c e; smaller_told v r.smallest; smaller_told r.largest v; fields_same v r.smallest r.largest; is_up_def (part_of (place v r));
  smaller_told r.smallest r.largest; place_up a c e
let rec (last_is @ total) (l : window list) : {ok : unit | season_of l === last_window l} = season_of_def l; last_window_def l; match l with [] -> () | _ :: r -> last_is r
let (nothing @ total) (u : unit) : {ok : unit | let z = { top = 0Z; low = 1Z } in part_of z === { over_ = 0Z; under_ = 1Z } && is_up (part_of z)} = let z = { top = 0Z; low = 1Z } in part_of_def z; is_up_def (part_of z)
let (condition_is @ total) (g : {g : green_asked | is_sound_green g}) (second : bool) (l : shot list) :
    {ok : unit | let x = which_of second in let c = condition_of g (looks g second g.starts l) in maybe c.share === index_condition g x l && c.by_clouds === is_cloudy g x (last_window g.windows) l && maybe_up (index_condition g x l)} =
  is_sound_green_def g; let x = which_of second in let k = looks g second g.starts l in let c = condition_of g k in condition_of_def g k; index_condition_def g x l; last_is g.windows; found_is g second (last_window g.windows) l;
  let e = no_range () in range_is g second g.windows l e; let values = range_values g x g.windows l in whole_range values; amount_of_def values; let f = found_in g (last_window g.windows) k in
  maybe_def f.level_; maybe_def c.share; maybe_up_def (index_condition g x l); maybe_up_def (window_value g x (last_window g.windows) l); nothing ();
  match f.level_ with
  | None -> ()
  | Some v -> let r = ranged e values in less_is r.smallest r.largest; if amount_of values < g.least_values then () else if smaller r.smallest r.largest then place_is v r else ()
let (share_is @ total) (g : {g : green_asked | is_sound_green g}) (p : pixel) :
    {ok : unit | let c = pixel_condition g p in maybe c.share === pixel_share g p.shots && c.by_clouds === cloudy_season g p.shots && maybe_up (pixel_share g p.shots)} =
  pixel_condition_def g p; pixel_share_def g p.shots; cloudy_season_def g p.shots; condition_is g false p.shots; condition_is g true p.shots; which_of_def false; which_of_def true;
  let c = condition_of g (looks g false g.starts p.shots) in let d = condition_of g (looks g true g.starts p.shots) in let s = lower_one g c.share d.share in
  lower_one_def g c.share d.share; maybe_def c.share; maybe_def d.share; maybe_def s; maybe_up_def (pixel_share g p.shots); maybe_up_def (index_condition g First p.shots); maybe_up_def (index_condition g Second p.shots);
  match c.share, d.share with Some p, Some q -> less_is q p | _ -> ()

(* {1 The area} *)

let (sum_times @ total) (x : t) (y : t) (k : t) : {ok : unit | (x + y) * k = x * k + y * k} = ()
let (times_sum_of @ total) (k : t) (x : t) (y : t) : {ok : unit | k * (x + y) = k * x + k * y} = ()
let (one_by_one @ total) (x : t) (y : t) (z : t) : {ok : unit | x * y * z = x * (y * z)} = ()
let (last_first @ total) (x : t) (y : t) (z : t) : {ok : unit | x * y * z = y * (x * z)} = ()
let (shares_on @ total) (a : t) (b : t) (w : t) (c : t) (d : t) (s : t) (u : t) : {ok : unit | (a * d + w * c * b) * u + b * d * s = a * (d * u) + b * (w * c * u + d * s) && b * d * u = b * (d * u)} =
  sum_times (a * d) (w * c * b) u; one_by_one a d u; last_first (w * c) b u; one_by_one b d s; one_by_one b d u; times_sum_of b (w * c * u) (d * s)
let (pixel_on @ total) (y : area) (w : t) (c : condition) (v : {v : fraction | c.share === Some v}) (s : t) (u : t) (m : {m : t | m = v.low * u}) (n : {n : t | n = w * v.top * u + v.low * s}) :
    {ok : unit | let z = with_pixel y w c in z.sum_.top * u + z.sum_.low * s = y.sum_.top * m + y.sum_.low * n && z.sum_.low * u = y.sum_.low * m} =
  with_pixel_def y w c; shares_on y.sum_.top y.sum_.low w v.top v.low s u
let (shares_first @ total) (g : {g : green_asked | is_sound_green g}) (p : pixel) (r : pixel list) (v : {v : fraction | (pixel_condition g p).share === Some v}) :
    {ok : unit | shares_under g (p :: r) = v.low * shares_under g r && shares_over g (p :: r) = p.weight * v.top * shares_under g r + v.low * shares_over g r} =
  share_is g p; maybe_def (pixel_condition g p).share; part_of_def v; shares_under_def g (p :: r); shares_over_def g (p :: r)
let (sums_on @ total) (g : {g : green_asked | is_sound_green g}) (p : pixel) (r : pixel list) (y : area) :
    {ok : unit | let z = with_pixel y p.weight (pixel_condition g p) in let l = p :: r in
      z.sum_.top * shares_under g r + z.sum_.low * shares_over g r = y.sum_.top * shares_under g l + y.sum_.low * shares_over g l && z.sum_.low * shares_under g r = y.sum_.low * shares_under g l} =
  let c = pixel_condition g p in
  match c.share with
  | Some v -> shares_first g p r v; pixel_on y p.weight c v (shares_over g r) (shares_under g r) (shares_under g (p :: r)) (shares_over g (p :: r))
  | None -> share_is g p; maybe_def c.share; shares_under_def g (p :: r); shares_over_def g (p :: r); with_pixel_def y p.weight c
let (weights_on @ total) (g : {g : green_asked | is_sound_green g}) (p : pixel) (r : pixel list) (y : area) :
    {ok : unit | let z = with_pixel y p.weight (pixel_condition g p) in let l = p :: r in
      z.known_ + weight_known g r = y.known_ + weight_known g l && z.clouded + weight_clouded g r = y.clouded + weight_clouded g l && z.whole + weight_all r = y.whole + weight_all l} =
  let c = pixel_condition g p in share_is g p; maybe_def c.share; with_pixel_def y p.weight c; weight_known_def g (p :: r); weight_clouded_def g (p :: r); weight_all_def (p :: r)
let rec (area_is @ total) (g : {g : green_asked | is_sound_green g}) (l : pixel list) (y : area) :
    {ok : unit | let z = over_area g l y in z.sum_.top = y.sum_.top * shares_under g l + y.sum_.low * shares_over g l && z.sum_.low = y.sum_.low * shares_under g l && z.known_ = y.known_ + weight_known g l
      && z.clouded = y.clouded + weight_clouded g l && z.whole = y.whole + weight_all l} =
  over_area_def g l y;
  match l with
  | [] -> shares_under_def g l; shares_over_def g l; weight_known_def g l; weight_clouded_def g l; weight_all_def l
  | p :: r -> area_is g r (with_pixel y p.weight (pixel_condition g p)); sums_on g p r y; weights_on g p r y
let rec (area_up @ total) (g : {g : green_asked | is_sound_green g}) (l : {l : pixel list | pixels_weigh l}) : {ok : unit | 0Z < shares_under g l && 0Z <= weight_known g l && weight_known g l <= weight_all l} =
  shares_under_def g l; weight_known_def g l; weight_all_def l; pixels_weigh_def l;
  match l with [] -> () | p :: r -> in__def 1Z p.weight 1_000_000_000Z; area_up g r; share_is g p; maybe_up_def (pixel_share g p.shots); (match pixel_share g p.shots with Some v -> is_up_def v; up_product v.under_ (shares_under g r) | None -> ())
let (down_is_right @ total) (p : t) (q : {q : t | 0Z < q}) : {ok : unit | (p / q) * q <= p && p < (p / q + 1Z) * q} = ()
let (rounded_right @ total) (half_up : bool) (p : t) (q : {q : t | 0Z < q}) : {ok : unit | is_rounded half_up p q (rounded half_up p q)} =
  let k = rounded half_up p q in rounded_def half_up p q; is_rounded_def half_up p q k; if half_up then begin Cell_spec.nearest_def p q; is_nearest_def p q k; down_is_right (2Z * p + q) (2Z * q) end else down_is_right p q
let (whole_one @ total) (q : {q : t | 0Z < q}) (k : t) (m : {m : t | k < m}) : {ok : unit | (k + 1Z) * q <= m * q} = let _ : {ok : unit | 0Z <= (m - k - 1Z) * q} = () in ()
let (rounded_one @ total) (half_up : bool) (p : t) (q : {q : t | 0Z < q}) (k : {k : t | is_rounded half_up p q k}) (m : {m : t | is_rounded half_up p q m}) : {ok : unit | k = m} =
  is_rounded_def half_up p q k; is_rounded_def half_up p q m; is_nearest_def p q k; is_nearest_def p q m; if k < m then whole_one q k m else if m < k then whole_one q m k else ()

(* {1 The answer} *)

let (under_all @ total) (g : {g : green_asked | is_sound_green g && weight_known g g.pixels <> 0Z}) :
    {ok : unit | 0Z < shares_under g g.pixels * (if g.gone_zero then weight_all g.pixels else weight_known g g.pixels) * g.green_scale.b} =
  is_sound_green_def g; area_up g g.pixels; let w = if g.gone_zero then weight_all g.pixels else weight_known g g.pixels in up_product (shares_under g g.pixels) w; up_product (shares_under g g.pixels * w) g.green_scale.b
let (green_right @ total) (g : {g : green_asked | is_sound_green g}) : {ok : unit | says_green g (Some 0Z :: green_figures g)} =
  let a = Some 0Z :: green_figures g in green_figures_def g; says_green_def g a; let y = { sum_ = { top = 0Z; low = 1Z }; known_ = 0Z; clouded = 0Z; whole = 0Z } in area_is g g.pixels y;
  if weight_known g g.pixels = 0Z then () else begin under_all g; let w = if g.gone_zero then weight_all g.pixels else weight_known g g.pixels in
    rounded_right g.half_up (100Z * shares_over g g.pixels * g.green_scale.a) (shares_under g g.pixels * w * g.green_scale.b) end
let (green_one @ total) (g : {g : green_asked | is_sound_green g}) (a : {a : t option list | gives a 0Z 0Z && says_green g a}) (b : {b : t option list | gives b 0Z 0Z && says_green g b}) : {ok : unit | a === b} =
  says_green_def g a; says_green_def g b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z;
  if weight_known g g.pixels = 0Z then ()
  else begin
    under_all g; let w = if g.gone_zero then weight_all g.pixels else weight_known g g.pixels in
    match a, b with [ _; Some k; _; _; _ ], [ _; Some m; _; _; _ ] -> rounded_one g.half_up (100Z * shares_over g g.pixels * g.green_scale.a) (shares_under g g.pixels * w * g.green_scale.b) k m | _ -> () end
