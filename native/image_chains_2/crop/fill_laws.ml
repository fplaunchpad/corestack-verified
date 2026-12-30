(* The gaps: what native/images makes of the kept values, whole numbers in one unit, is what plain_crop.ml finds by going from a gap to the dates beside it. *)
open Bigint
open Frac_spec
open Crop_form
open Crop_spec
open Plain_crop
open Date_laws
open Unit_laws
open Products

(* {1 The dates one after the other}  [day] is [d], or d + S, or d + 2S, ... *)

let[@def] rec reaches (q : crop) (d : t) (day : t) : bool = d = day || (0Z < q.step && d < day && reaches q (d + q.step) day)
[@@decreases if day < d then 0Z else day - d + 1Z]
let rec (one_step_on @ total) (q : {q : crop | 0Z < q.step}) (d : t) (day : {day : t | reaches q d day}) : {u : unit | reaches q d (day + q.step) && d <= day} =
  reaches_def q d day; reaches_def q d (day + q.step); reaches_def q (day + q.step) (day + q.step); if d = day then () else one_step_on q (d + q.step) day
[@@decreases if day < d then 0Z else day - d + 1Z]
let rec (one_step_back @ total) (q : {q : crop | 0Z < q.step}) (d : t) (day : {day : t | reaches q d day && d <> day}) : {u : unit | reaches q d (day - q.step) && d <= day - q.step} =
  reaches_def q d day; reaches_def q d (day - q.step); reaches_def q (d + q.step) day; if d + q.step = day then () else one_step_back q (d + q.step) day
[@@decreases if day < d then 0Z else day - d + 1Z]

(* {1 The points}  Those of the dates from [d] on, in the unit 1 / [w]. *)

let[@def] dated_at (q : crop) (w : t) (d : t) : Gap_spec.dated = let v = told_at q d in { Gap_spec.day = d; worth = maybe_in_unit w v.value; mark = (match v.mark_is with Some m -> m | None -> 0Z) }
let[@def] points_at (q : crop) (w : t) (d : t) : Gap_spec.point list = Gap_spec.points_of (gaps_of q) (dated_from q w d (told_from q d))
let[@def] kept_whole (q : crop) (w : t) (d : t) : t option = Gap_spec.kept_value (gaps_of q) (dated_at q w d)
let (points_step @ total) (q : {q : crop | 0Z < q.step}) (w : t) (d : t) :
    {u : unit | points_at q w d === (if q.last < d then [] else match kept_whole q w d with Some v_ -> { Gap_spec.on = d; v_ } :: points_at q w (d + q.step) | None -> points_at q w (d + q.step))} =
  points_at_def q w d; points_at_def q w (d + q.step); told_from_def q d; dated_from_def q w d (told_from q d); Gap_spec.points_of_def (gaps_of q) (dated_from q w d (told_from q d)); kept_whole_def q w d; dated_at_def q w d

let rec (none_early @ total) (q : {q : crop | 0Z < q.step}) (w : t) (low : t) (x : t) (d : {d : t | x <= d}) : {u : unit | Gap_spec.latest_before low x (points_at q w d) === None} =
  points_step q w d; Gap_spec.latest_before_def low x (points_at q w d); if q.last < d then () else none_early q w low x (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (none_between @ total) (low : t) (x : {x : t | x <= low}) (l : Gap_spec.point list) : {u : unit | Gap_spec.latest_before low x l === None} = Gap_spec.latest_before_def low x l; match l with [] -> () | _ :: r -> none_between low x r
(* The latest before the date behind [v] is that of [v], or the latest before [v]. *)
let rec (latest_step @ total) (q : {q : crop | 0Z < q.step}) (w : t) (low : t) (v : {v : t | v <= q.last}) (d : {d : t | reaches q d v}) :
    {u : unit | Gap_spec.latest_before low (v + q.step) (points_at q w d) === (match kept_whole q w v with Some v_ when low <= v -> Some { Gap_spec.on = v; v_ } | _ -> Gap_spec.latest_before low v (points_at q w d))} =
  one_step_on q d v; reaches_def q d v; points_step q w d; let l = points_at q w d in Gap_spec.latest_before_def low (v + q.step) l; Gap_spec.latest_before_def low v l;
  if d = v then begin none_early q w low (v + q.step) (v + q.step); none_early q w low v (v + q.step) end else latest_step q w low v (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

let rec (none_late @ total) (q : {q : crop | 0Z < q.step}) (w : t) (day : t) (high : t) (d : {d : t | high < d}) : {u : unit | Gap_spec.earliest_after day high (points_at q w d) === None} =
  points_step q w d; Gap_spec.earliest_after_def day high (points_at q w d); if q.last < d then () else none_late q w day high (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (not_before @ total) (q : {q : crop | 0Z < q.step}) (w : t) (day : t) (high : t) (d : t) : {u : unit | match Gap_spec.earliest_after day high (points_at q w d) with None -> true | Some p -> d <= p.Gap_spec.on} =
  points_step q w d; Gap_spec.earliest_after_def day high (points_at q w d); if q.last < d then () else not_before q w day high (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (skipped @ total) (q : {q : crop | 0Z < q.step}) (w : t) (high : t) (day : {day : t | day <= q.last}) (d : {d : t | reaches q d day}) : {u : unit | Gap_spec.earliest_after day high (points_at q w d) === Gap_spec.earliest_after day high (points_at q w (day + q.step))} =
  one_step_on q d day; reaches_def q d day; points_step q w d; Gap_spec.earliest_after_def day high (points_at q w d); if d = day then () else skipped q w high day (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

(* {1 The kept values}  [w] is a unit for all first values. *)

let[@def] is_unit (q : crop) (w : t) : bool = 0Z < w && all_fit w (values_told (told_from q q.first))
let rec (fits_there @ total) (q : {q : crop | 0Z < q.step}) (w : t) (v : {v : t | v <= q.last}) (d : {d : t | reaches q d v && all_fit w (values_told (told_from q d))}) : {u : unit | fits_in w (told_at q v).value} =
  one_step_on q d v; reaches_def q d v; told_from_def q d; values_told_def (told_from q d); all_fit_def w (values_told (told_from q d)); if d = v then () else fits_there q w v (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (kept_is @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (d : {d : t | reaches q q.first d && d <= q.last}) :
    {u : unit | match kept_whole q w d, kept_at q  (fit_for q) d with None, None -> true | Some p, Some v -> 0Z < v.low && is_whole w p v | _ -> false} =
  is_good_def q; is_unit_def q w; let f = fit_for q in let v = told_at q d in told_is q d; fits_there q w d q.first; kept_whole_def q w d; dated_at_def q w d; let g = gaps_of q in gaps_of_def q; Gap_spec.kept_value_def g (dated_at q w d); kept_at_def q f d; maybe_in_unit_def w v.value;
  way_at_def q f d; value_at_def q f d; mark_at_def q f d; same_worth_def v.value (value_at q f d); match v.value, value_at q f d with Some x, Some y -> whole_is w x; whole_same w (in_unit w x) x y | _ -> ()
let[@def] is_spot (w : t) (p : Gap_spec.point option) (s : kept option) : bool =
  match p, s with None, None -> true | Some p, Some s -> p.Gap_spec.on = s.on_day && 0Z < s.is_worth.low && is_whole w p.Gap_spec.v_ s.is_worth | _ -> false
(* [v] is a date, or the one that would stand in front of the first. *)
let rec (back_is @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (d : t) (v : {v : t | v <= q.last && (v = q.first - q.step || reaches q q.first v)}) :
    {u : unit | is_spot w (Gap_spec.latest_before (d - q.reach) (v + q.step) (points_at q w q.first)) (back_from q  (fit_for q) d v)
      && (match back_from q  (fit_for q) d v with None -> true | Some s -> s.on_day <= v)} =
  is_good_def q; let f = fit_for q in let low = d - q.reach in back_from_def q f d v; let p = Gap_spec.latest_before low (v + q.step) (points_at q w q.first) in is_spot_def w p (back_from q f d v);
  if v = q.first - q.step then none_early q w low q.first q.first
  else begin
    one_step_on q q.first v; latest_step q w low v q.first; kept_is q w v; if q.reach < d - v then none_between low v (points_at q w q.first)
    else match kept_at q f v with Some _ -> () | None -> (if v = q.first then () else one_step_back q q.first v); back_is q w d (v - q.step) end
[@@decreases if v < q.first then 0Z else v - q.first + 1Z]
let rec (on_is @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (d : t) (v : {v : t | d < v && reaches q q.first v}) :
    {u : unit | is_spot w (Gap_spec.earliest_after d (d + q.reach) (points_at q w v)) (on_from q  (fit_for q) d v) && (match on_from q  (fit_for q) d v with None -> true | Some s -> v <= s.on_day)} =
  is_good_def q; let f = fit_for q in let high = d + q.reach in on_from_def q f d v; points_step q w v; let l = points_at q w v in Gap_spec.earliest_after_def d high l; is_spot_def w (Gap_spec.earliest_after d high l) (on_from q f d v);
  if q.last < v then () else if q.reach < v - d then none_late q w d high v else begin kept_is q w v; not_before q w d high (v + q.step); one_step_on q q.first v; on_is q w d (v + q.step) end
[@@decreases if q.last < v then 0Z else q.last - v + 1Z]

(* {1 One date} *)

(* Both are the same line between two values: once from the first value on, and once with a part of each. *)
let (one_part @ total) (p : t) (vl : t) (vt : t) (w : {w : t | p * vl = vt * w}) (a : t) (wl : t) (k : t) : {u : unit | p * a * (vl * wl * k) = vt * wl * a * (k * w)} =
  let m = a * (wl * k) in times_same (p * vl) (vt * w) m; pairs_cross p a vl (wl * k); brackets vl wl k; brackets a wl k; pairs_cross vt w wl (a * k); brackets vt wl a; put_first a wl k; brackets wl a k; put_first w (wl * a) k; pairs_cross vt w (wl * a) k; brackets (vt * (wl * a)) k w; last_two (vt * (wl * a)) w k; brackets (vt * (wl * a)) w k
let (halves_meet @ total) (p : t) (r : t) (a : t) (b : t) : {u : unit | p * (a + b) + (r - p) * b = p * a + r * b} = times_sum a b p; times_less r p b
let (lines_meet @ total) (w : {w : t | 0Z < w}) (p : Gap_spec.point) (r : Gap_spec.point) (s : {s : kept | is_spot w (Some p) (Some s)}) (e : {e : kept | is_spot w (Some r) (Some e)}) (d : {d : t | s.on_day < d && d < e.on_day}) :
    {u : unit | let o = p.Gap_spec.v_ * (r.Gap_spec.on - p.Gap_spec.on) + (r.Gap_spec.v_ - p.Gap_spec.v_) * (d - p.Gap_spec.on) in let l = (r.Gap_spec.on - p.Gap_spec.on) * w in let x = between s e d in same_worth (Some { top = o; low = l }) (Some x)} =
  is_spot_def w (Some p) (Some s); is_spot_def w (Some r) (Some e); let v = s.is_worth in let z = e.is_worth in is_whole_def w p.Gap_spec.v_ v; is_whole_def w r.Gap_spec.v_ z; let a = e.on_day - d in let b = d - s.on_day in let k = a + b in between_def s e d;
  Quotient_laws.product_up k w; Quotient_laws.product_up v.low z.low; Quotient_laws.product_up (v.low * z.low) k;
  let pv = p.Gap_spec.v_ in let rv = r.Gap_spec.v_ in halves_meet pv rv a b;
  let _ : {u : unit | r.Gap_spec.on - p.Gap_spec.on = k && d - p.Gap_spec.on = b} = () in
  let o = pv * (r.Gap_spec.on - p.Gap_spec.on) + (rv - pv) * (d - p.Gap_spec.on) in let _ : {u : unit | o = pv * a + rv * b} = () in
  one_part pv v.low v.top w a z.low k; one_part rv z.low z.top w b v.low k; let m = v.low * z.low * k in let _ : {u : unit | z.low * v.low * k = m} = () in
  times_sum (pv * a) (rv * b) m; times_sum (v.top * z.low * a) (z.top * v.low * b) (k * w);
  let _ : {u : unit | o * m = (v.top * z.low * a + z.top * v.low * b) * (k * w)} = () in
  let x = between s e d in let _ : {u : unit | x.top = v.top * z.low * a + z.top * v.low * b && x.low = m && 0Z < m && 0Z < k * w} = () in
  let l = (r.Gap_spec.on - p.Gap_spec.on) * w in let _ : {u : unit | l = k * w} = () in let _ : {u : unit | o * x.low = o * m && x.top * l = x.top * (k * w)} = () in
  same_worth_def (Some { top = p.Gap_spec.v_ * (r.Gap_spec.on - p.Gap_spec.on) + (r.Gap_spec.v_ - p.Gap_spec.v_) * (d - p.Gap_spec.on); low = (r.Gap_spec.on - p.Gap_spec.on) * w }) (Some (between s e d))
let[@def] full_told (q : crop) (w : t) (d : t) : full = full_of w (Gap_spec.fill (gaps_of q) (points_at q w q.first) (dated_at q w d))
let (whole_worth @ total) (w : {w : t | 0Z < w}) (p : t) (v : {v : frac | 0Z < v.low && is_whole w p v}) : {u : unit | same_worth (Some { top = p; low = 1Z * w }) (Some v)} = is_whole_def w p v; same_worth_def (Some { top = p; low = 1Z * w }) (Some v)
let (full_is @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (d : {d : t | reaches q q.first d && d <= q.last}) :
    {u : unit | let v = full_told q w d in same_worth v.worth_is (full_at q  (fit_for q) d) && v.how = full_way q  (fit_for q) d} =
  is_good_def q; is_unit_def q w; let f = fit_for q in let g = gaps_of q in let l = points_at q w q.first in let x = dated_at q w d in full_told_def q w d; gaps_of_def q; dated_at_def q w d; Gap_spec.fill_def g l x; Gap_spec.by_line_def g l d; kept_is q w d; kept_whole_def q w d;
  full_at_def q f d; full_way_def q f d; full_of_def w (Gap_spec.fill g l x); Gap_spec.nothing_def 4Z; Gap_spec.nothing_def 5Z; same_worth_def None None; one_step_on q q.first d;
  match kept_whole q w d, kept_at q f d with
  | Some p, Some v -> whole_worth w p v
  | _ ->
    (if d = q.first then () else one_step_back q q.first d); back_is q w d (d - q.step); on_is q w d (d + q.step); skipped q w (d + q.reach) d q.first;
    let p = Gap_spec.latest_before (d - q.reach) d l in let r = Gap_spec.earliest_after d (d + q.reach) l in let s = back_from q f d (d - q.step) in let e = on_from q f d (d + q.step) in is_spot_def w p s; is_spot_def w r e;
    (match p, r, s, e with
      | Some p, Some r, Some s, Some e -> lines_meet w p r s e d
      | Some p, None, Some s, None -> whole_worth w p.Gap_spec.v_ s.is_worth
      | None, Some r, None, Some e -> whole_worth w r.Gap_spec.v_ e.is_worth
      | _ -> ())
