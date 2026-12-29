(* What a reader of the condition of the vegetation expects. The laws speak of the second statement and of the answer to a question that is not refused. *)
open Bigint
open Word_spec
open Asked_spec
open Reading_laws
open Plain
open Plain_range
open Plain_green
open Range_laws
open Part_laws
open Order_laws

(* {1 Answers} *)

(* The value of an answer, its reason, and the numbers behind it. *)
let[@def] value_in (a : t option list) : t option = match a with _ :: v :: _ -> v | _ -> None
let[@def] reason_in (a : t option list) : t = match a with _ :: _ :: Some why :: _ -> why | _ -> -1Z
let[@def] weight_in (a : t option list) : t = match a with [ _; _; _; Some k; _ ] -> k | _ -> -1Z
let[@def] clouded_in (a : t option list) : t = match a with [ _; _; _; _; Some c ] -> c | _ -> -1Z
(* A question that can stand in a line and that is not refused, and what the program gives for its line. *)
let[@def] is_asked (n : question) : bool = is_even n && Common_plain.first_reason (checks_of n) = 0Z
let[@def] reply_to (n : question) : t option list = Question_spec.reply (written n)
let (replied @ total) (n : {n : question | is_even n}) : {u : unit | reply_to n === Question_spec.answer n} = reply_to_def n; written_is_read n; Question_spec.reply_def (written n)
let (asked_is @ total) (n : {n : question | is_asked n}) : {u : unit | is_even n && is_sound n && reply_to n === Some 0Z :: Question_spec.figures n} =
  is_asked_def n; replied n; refused_is n; Question_spec.answer_def n
let (green_asked_is @ total) (g : {g : green_asked | is_asked (Green g)}) : {u : unit | is_sound_green g && reply_to (Green g) === Some 0Z :: Green_spec.green_figures g && says_green g (reply_to (Green g)) && gives (reply_to (Green g)) 0Z 0Z} =
  let n = Green g in asked_is n; is_sound_def n; Question_spec.figures_def n; Green_laws.green_right g; Common_laws.begins_told (Green_spec.green_figures g)

(* {1 The range}  The smallest and the largest value are values of the range, and no value is beyond them. A value of the range is that of a window that counts. *)

let[@def] rec is_among (v : part) (l : part list) : bool @ ghost = ghost_ (match l with [] -> false | w :: r -> v === w || is_among v r)
let[@def] rec none_outside (low : part) (high : part) (l : part list) : bool = match l with [] -> true | w :: r -> not (is_less w low) && not (is_less high w) && none_outside low high r
let rec (is_up_among @ total) (l : {l : part list | all_up l}) (v : {v : part | is_among v l}) : {u : unit | is_up v} = ghost_ (all_up_def l; is_among_def v l; match l with [] -> () | w :: r -> if v === w then () else is_up_among r v)
let rec (wider @ total) (low : {p : part | is_up p}) (high : {p : part | is_up p}) (a : {p : part | is_up p && not (is_less low p)}) (b : {p : part | is_up p && not (is_less p high)}) (l : {l : part list | all_up l && none_outside low high l}) :
    {u : unit | none_outside a b l} =
  none_outside_def low high l; none_outside_def a b l; all_up_def l; match l with [] -> () | w :: r -> not_less a low w; not_less w high b; wider low high a b r
let rec (ends_told @ total) (l : {l : part list | all_up l && not (l === [])}) :
    {u : unit | match smallest_in l, largest_in l with Some low, Some high -> is_among low l && is_among high l && none_outside low high l && is_up low && is_up high && not (is_less high low) | _ -> false} =
  ghost_ (
    all_up_def l; smallest_in_def l; largest_in_def l; ends_up l; maybe_up_def (smallest_in l); maybe_up_def (largest_in l);
    match l with
    | [] -> ()
    | v :: r ->
      smallest_up l; largest_up l; smallest_in_def []; largest_in_def []; is_less_def v v; none_outside_def v v []; none_outside_def v v l; is_among_def v l;
      match r with
      | [] -> ()
      | _ :: _ ->
        ends_told r;
        match smallest_in r, largest_in r, smallest_in l, largest_in l with
        | Some low, Some high, Some a, Some b ->
          is_among_def low l; is_among_def high l; is_less_def low v; is_less_def v low; is_less_def v high; is_less_def high v; is_less_def low low; is_less_def high high; wider low high a b r; none_outside_def a b l; not_less a v b
        | _ -> ())
let (range_ends @ total) (g : {g : green_asked | is_sound_green g}) (x : which) (l : {l : shot list | not (index_condition g x l === None)}) :
    {u : unit | let r = range_values g x g.windows l in match smallest_in r, largest_in r, window_value g x (last_window g.windows) l with
      | Some low, Some high, Some v ->
        is_among low r && is_among high r && none_outside low high r && g.least_values <= amount_of r
        && (match index_condition g x l with Some c -> if is_less low high then c === between_ v low high else g.flat_zero && c.over_ = 0Z | None -> false)
      | _ -> false} =
  ghost_ (is_sound_green_def g; index_condition_def g x l; let r = range_values g x g.windows l in Green_laws.which_of_def true; Green_laws.which_of_def false;
  Green_laws.range_is g (match x with Second -> true | First -> false) g.windows l (Green_spec.no_range ()); amount_of_def r; match r with [] -> () | _ :: _ -> ends_told r)
let[@def] rec has_window (g : green_asked) (x : which) (windows : window list) (l : shot list) (v : part) : bool @ ghost =
  ghost_ (match windows with [] -> false | w :: r -> (window_value g x w l === Some v && not (g.leaves && is_cloudy g x w l)) || has_window g x r l v)
let rec (from_a_window @ total) (g : green_asked) (x : which) (windows : window list) (l : shot list) (v : part) : {u : unit | is_among v (range_values g x windows l) === has_window g x windows l v} =
  ghost_ (range_values_def g x windows l; has_window_def g x windows l v; is_among_def v (range_values g x windows l); is_among_def v []; match windows with [] -> () | w :: r -> from_a_window g x r l v; is_among_def v (range_values g x r l))

(* {1 The condition at the ends} *)

let (middle_told @ total) (a : t) (b : t) (c : t) (d : t) (e : t) (f : t) : {u : unit | b * (e * d - c * f) - (a * d - c * b) * f = e * b * d - a * f * d} = ()
let (place_told @ total) (v : {v : part | is_up v}) (low : {p : part | is_up p}) (high : {p : part | is_up p && is_less low p}) :
    {u : unit | let c = between_ v low high in is_up c && 0Z <= c.over_ && c.over_ <= c.under_ && (c.over_ = 0Z) === not (is_less low v) && (c.over_ = c.under_) === not (is_less v high)} =
  is_up_def v; is_up_def low; is_up_def high; is_less_def low high; is_less_def low v; is_less_def v high; between__def v low high; let c = between_ v low high in is_up_def c;
  let p = (v.over_ * low.under_ - low.over_ * v.under_) * high.under_ in let q = v.under_ * (high.over_ * low.under_ - low.over_ * high.under_) in cut_def { over_ = p; under_ = q };
  Green_laws.cut_is v.over_ v.under_ low.over_ low.under_ high.over_ high.under_; up_product v.under_ (high.over_ * low.under_ - low.over_ * high.under_);
  times_order 0Z (v.over_ * low.under_ - low.over_ * v.under_) high.under_; times_order (v.over_ * high.under_) (high.over_ * v.under_) low.under_;
  middle_told v.over_ v.under_ low.over_ low.under_ high.over_ high.under_
(* The number of a condition is from 0 to 1, that of a pixel too, and so what the pixels of an area add up to is from 0 to their weight. *)
let[@def] is_share (p : part option) : bool = match p with Some c -> is_up c && 0Z <= c.over_ && c.over_ <= c.under_ | None -> true
let (condition_within @ total) (g : {g : green_asked | is_sound_green g}) (x : which) (l : shot list) : {u : unit | is_share (index_condition g x l)} =
  is_sound_green_def g; let c = index_condition g x l in is_share_def c;
  match c with
  | None -> ()
  | Some p ->
    ghost_ (range_ends g x l); let r = range_values g x g.windows l in Green_laws.which_of_def true; Green_laws.which_of_def false; let second = (match x with Second -> true | First -> false) in Green_laws.condition_is g second l; maybe_up_def c; is_up_def p;
    Green_laws.found_is g second (last_window g.windows) l; let v = window_value g x (last_window g.windows) l in maybe_up_def v; Green_laws.range_is g second g.windows l (Green_spec.no_range ()); ends_up r; maybe_up_def (smallest_in r); maybe_up_def (largest_in r);
    match smallest_in r, largest_in r, v with Some low, Some high, Some v -> if is_less low high then place_told v low high else () | _ -> ()
let (share_within @ total) (g : {g : green_asked | is_sound_green g}) (l : shot list) : {u : unit | is_share (pixel_share g l)} =
  pixel_share_def g l; condition_within g First l; condition_within g Second l; is_share_def (index_condition g First l); is_share_def (index_condition g Second l); is_share_def (pixel_share g l)
let (within_more @ total) (w : {w : t | 0Z <= w}) (c : {c : t | 0Z <= c}) (d : {d : t | 0Z < d && c <= d}) (s : t) (u : {u : t | 0Z < u}) (k : {k : t | 0Z <= s && s <= u * k}) : {o : unit | 0Z <= w * c * u + d * s && w * c * u + d * s <= d * u * (k + w)} =
  let _ : {o : unit | 0Z <= w * c} = () in let _ : {o : unit | 0Z <= w * c * u} = () in let _ : {o : unit | 0Z <= d * s} = () in let _ : {o : unit | 0Z <= w * (d - c)} = () in let _ : {o : unit | 0Z <= w * (d - c) * u} = () in let _ : {o : unit | 0Z <= d * (u * k - s)} = () in ()
let rec (area_within @ total) (g : {g : green_asked | is_sound_green g}) (l : {l : pixel list | Range_spec.pixels_weigh l}) :
    {u : unit | 0Z <= shares_over g l && shares_over g l <= shares_under g l * weight_known g l && 0Z < shares_under g l && 0Z <= weight_clouded g l && weight_clouded g l <= weight_known g l && weight_known g l <= weight_all l} =
  shares_under_def g l; shares_over_def g l; weight_known_def g l; weight_clouded_def g l; weight_all_def l; Range_spec.pixels_weigh_def l;
  match l with
  | [] -> ()
  | p :: r ->
    area_within g r; share_within g p.shots; let c = pixel_share g p.shots in is_share_def c; Range_spec.in__def 0Z p.weight 1_000_000_000Z;
    match c with Some v -> is_up_def v; up_product v.under_ (shares_under g r); within_more p.weight v.over_ v.under_ (shares_over g r) (shares_under g r) (weight_known g r) | None -> ()
let (known_least @ total) (u : {u : t | 0Z < u}) (k : t) (w : {w : t | k <= w}) : {o : unit | u * k <= u * w} = let _ : {o : unit | 0Z <= u * (w - k)} = () in ()
(* A number from 0 to the most, rounded, is from 0 to the most, rounded. *)
let (rounded_within @ total) (half_up : bool) (p : t) (q : {q : t | 0Z < q}) (a : t) (b : {b : t | 0Z < b && 0Z <= p && p * b <= a * q}) (k : {k : t | is_rounded half_up p q k}) (most : {m : t | is_rounded half_up a b m}) : {u : unit | 0Z <= k && k <= most} =
  is_rounded_def half_up p q k; is_rounded_def half_up a b most; is_nearest_def p q k; is_nearest_def a b most;
  (if k < 0Z then (let _ : {u : unit | (0Z - k - 1Z) * q >= 0Z} = () in ()) else ());
  if most < k then begin
    let _ : {u : unit | 0Z <= (k - most - 1Z) * (q * b)} = () in
    if half_up then begin times_order (2Z * p + q) (2Z * (k * q)) b; times_order (2Z * a + b) (2Z * (most * b)) q; let _ : {u : unit | (2Z * (most * b) + b - 2Z * a) * q > 0Z} = () in let _ : {u : unit | (2Z * p + q - 2Z * (k * q)) * b >= 0Z} = () in () end
    else begin let _ : {u : unit | ((most + 1Z) * b - a) * q > 0Z} = () in let _ : {u : unit | (p - k * q) * b >= 0Z} = () in () end end
  else ()
let (within_scaled @ total) (s : {s : t | 0Z <= s}) (d : {d : t | s <= d}) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z <= 100Z * s * a && 100Z * s * a * b <= 100Z * a * (d * b)} =
  let _ : {u : unit | 0Z <= s * a} = () in up_product a b; let _ : {u : unit | 0Z <= (d - s) * (a * b)} = () in ()
let (rounded_none @ total) (half_up : bool) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) (most : {m : t | is_rounded half_up a b m}) : {u : unit | 0Z <= most} =
  is_rounded_def half_up a b most; is_nearest_def a b most; if most < 0Z then (let _ : {u : unit | 0Z <= (0Z - most - 1Z) * b} = () in ()) else ()
let (score_within @ total) (g : {g : green_asked | is_asked (Green g) && reason_in (reply_to (Green g)) = 0Z}) (most : {m : t | is_rounded g.half_up (100Z * g.green_scale.a) g.green_scale.b m}) :
    {u : unit | let a = reply_to (Green g) in 0Z <= clouded_in a && clouded_in a <= weight_in a && (match value_in a with Some v -> 0Z <= v && v <= most && (1Z <= weight_in a || (g.gone === Always && v = 0Z)) | None -> false)} =
  green_asked_is g; is_sound_green_def g; let a = reply_to (Green g) in says_green_def g a; reason_in_def a; value_in_def a; weight_in_def a; clouded_in_def a; area_within g g.pixels;
  let s = shares_over g g.pixels in let u = shares_under g g.pixels in let known = weight_known g g.pixels in
  if known = 0Z then begin rounded_none g.half_up (100Z * g.green_scale.a) g.green_scale.b most; match value_in a with Some _ -> () | None -> () end
  else begin
  Green_laws.under_all g; under_all_of_def g; let w = under_all_of g in known_least u known w;
  let sa = g.green_scale.a in let sb = g.green_scale.b in within_scaled s (u * w) sa sb;
  match value_in a with Some v -> rounded_within g.half_up (100Z * s * sa) (u * w * sb) (100Z * sa) sb v most | None -> () end
(* When the answer is a number without any pixel behind it. *)
let (none_behind @ total) (g : {g : green_asked | is_asked (Green g) && weight_in (reply_to (Green g)) = 0Z}) :
    {u : unit | let a = reply_to (Green g) in value_in a === (match g.gone with Always -> Some 0Z | Leave | Zero -> None) && reason_in a = (match g.gone with Always -> 0Z | Leave | Zero -> 1Z)} =
  green_asked_is g; let a = reply_to (Green g) in says_green_def g a; reason_in_def a; value_in_def a; weight_in_def a
