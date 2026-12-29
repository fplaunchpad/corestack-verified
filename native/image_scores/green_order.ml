(* The order of the images, of the pixels and of the past years changes no answer, an image outside all windows changes none, and cloudy images do not count beside a
   clear one. *)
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
open Green_heart

(* {1 The arguments alone}  What is said of one image needs the arguments of a question, and not its lists. *)

let[@def] same_arguments (g : green_asked) (h : green_asked) : bool @ ghost = ghost_ (h === { g with windows = h.windows; starts = h.starts; pixels = h.pixels })
let (value_kept @ total) (g : green_asked) (h : {h : green_asked | same_arguments g h}) (x : which) (s : shot) : {u : unit | value_at h x s === value_at g x s} =
  same_arguments_def g h; value_at_def g x s; value_at_def h x s; ratio_def g s.near s.red; ratio_def h s.near s.red; ratio_def g s.third s.near; ratio_def h s.third s.near; ratio_def g s.near s.third; ratio_def h s.near s.third
let rec (taken_kept @ total) (g : green_asked) (h : {h : green_asked | same_arguments g h}) (x : which) (w : window) (clear_only : bool) (starts : t list) (l : shot list) : {u : unit | taken h x w clear_only starts l === taken g x w clear_only starts l} =
  same_arguments_def g h; taken_def g x w clear_only starts l; taken_def h x w clear_only starts l; match starts, l with _ :: a, s :: r -> value_kept g h x s; taken_kept g h x w clear_only a r | _ -> ()

(* {1 Images in another order} *)

let (put_first @ total) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) (i : {i : t | i <= 0Z}) : {u : unit | put_at i v l === v :: l} = put_at_def i v l
(* What is taken of one image, in front of what is taken of the others. *)
let[@def] in_front (g : green_asked) (x : which) (w : window) (clear_only : bool) (f : t) (s : shot) (l : part list) : part list =
  if takes g.inside w f && (not clear_only || looks_clear s.quality) then (match value_at g x s with Some v -> v :: l | None -> l) else l
let (taken_one @ total) (g : green_asked) (x : which) (w : window) (c : bool) (f : t) (s : shot) (a : t list) (l : shot list) : {u : unit | taken g x w c (f :: a) (s :: l) === in_front g x w c f s (taken g x w c a l)} =
  taken_def g x w c (f :: a) (s :: l); in_front_def g x w c f s (taken g x w c a l)
let (front_up @ total) (g : green_asked) (x : which) (w : window) (c : bool) (f : t) (s : shot) (l : {l : part list | all_up l}) : {u : unit | all_up (in_front g x w c f s l)} =
  in_front_def g x w c f s l; Green_laws.which_of_def true; Green_laws.which_of_def false; Green_laws.value_is g (match x with Second -> true | First -> false) s; maybe_up_def (value_at g x s); all_up_def (in_front g x w c f s l)
let rec (taken_up @ total) (g : green_asked) (x : which) (w : window) (c : bool) (a : t list) (l : shot list) : {u : unit | all_up (taken g x w c a l)} =
  taken_def g x w c a l; match a, l with f :: b, s :: r -> taken_up g x w c b r; taken_one g x w c f s b r; front_up g x w c f s (taken g x w c b r) | _ -> all_up_def []
let (front_alike @ total) (g : green_asked) (x : which) (w : window) (c : bool) (f : t) (s : shot) (l : {l : part list | all_up l}) (m : {m : part list | all_up m && alike l m}) : {u : unit | alike (in_front g x w c f s l) (in_front g x w c f s m)} =
  in_front_def g x w c f s l; in_front_def g x w c f s m; all_up_def []; front_up g x w c f s []; in_front_def g x w c f s []; all_up_def (in_front g x w c f s []);
  if takes g.inside w f && (not c || looks_clear s.quality) then (match value_at g x s with Some v -> alike_more v l m | None -> ()) else ()
let (front_swap @ total) (g : green_asked) (x : which) (w : window) (c : bool) (f : t) (s : shot) (e : t) (r : shot) (l : {l : part list | all_up l}) :
    {u : unit | alike (in_front g x w c e r (in_front g x w c f s l)) (in_front g x w c f s (in_front g x w c e r l))} =
  let a = in_front g x w c f s l in let b = in_front g x w c e r l in in_front_def g x w c f s l; in_front_def g x w c e r l; in_front_def g x w c e r a; in_front_def g x w c f s b; alike_self a; alike_self b; alike_self l; all_up_def [];
  front_up g x w c f s []; in_front_def g x w c f s []; front_up g x w c e r []; in_front_def g x w c e r []; all_up_def (in_front g x w c f s []); all_up_def (in_front g x w c e r []);
  match a, b with v :: _, u :: _ -> (match value_at g x s, value_at g x r with Some v, Some u -> if takes g.inside w f && (not c || looks_clear s.quality) && takes g.inside w e && (not c || looks_clear r.quality) then alike_swap u v l else () | _ -> ()) | _ -> ()
let rec (taken_put @ total) (g : green_asked) (x : which) (w : window) (c : bool) (i : t) (f : t) (s : shot) (a : t list) (l : {l : shot list | amount_of a = amount_of l}) :
    {u : unit | alike (taken g x w c (put_at i f a) (put_at i s l)) (taken g x w c (f :: a) (s :: l))} =
  put_at_def i f a; put_at_def i s l; amount_of_def a; amount_of_def l; alike_self (taken g x w c (f :: a) (s :: l)); taken_one g x w c f s a l;
  if i <= 0Z then ()
  else match a, l with
    | e :: b, r :: m ->
      let p = put_at (i - 1Z) f b in let q = put_at (i - 1Z) s m in let rest = taken g x w c b m in
      taken_put g x w c (i - 1Z) f s b m; taken_one g x w c e r p q; taken_one g x w c f s b m; taken_one g x w c e r b m; taken_up g x w c p q; taken_up g x w c b m; front_up g x w c f s rest; front_up g x w c e r rest;
      front_alike g x w c e r (taken g x w c p q) (in_front g x w c f s rest); front_swap g x w c f s e r rest; front_up g x w c e r (taken g x w c p q); front_up g x w c e r (in_front g x w c f s rest); front_up g x w c f s (in_front g x w c e r rest);
      alike_on (in_front g x w c e r (taken g x w c p q)) (in_front g x w c e r (in_front g x w c f s rest)) (in_front g x w c f s (in_front g x w c e r rest))
    | [], [] -> ()
    | _ :: b, [] -> amount_is b
    | [], _ :: m -> amount_is m
let rec (taken_arranged @ total) (g : green_asked) (x : which) (w : window) (c : bool) (places : t list) (a : t list) (l : {l : shot list | amount_of a = amount_of l}) :
    {u : unit | alike (taken g x w c (arranged places a) (arranged places l)) (taken g x w c a l)} =
  arranged_def places a; arranged_def places l; amount_of_def a; amount_of_def l; alike_self (taken g x w c a l);
  match a, l with
  | f :: b, s :: m ->
    (match places with
      | [] -> ()
      | i :: later_ ->
        let p = arranged later_ b in let q = arranged later_ m in arranged_amount later_ b; arranged_amount later_ m; taken_arranged g x w c later_ b m; taken_put g x w c i f s p q; taken_one g x w c f s p q; taken_one g x w c f s b m;
        taken_up g x w c p q; taken_up g x w c b m; taken_up g x w c (put_at i f p) (put_at i s q); front_up g x w c f s (taken g x w c p q); front_up g x w c f s (taken g x w c b m); front_alike g x w c f s (taken g x w c p q) (taken g x w c b m);
        alike_on (taken g x w c (put_at i f p) (put_at i s q)) (taken g x w c (f :: p) (s :: q)) (taken g x w c (f :: b) (s :: m)))
  | [], [] -> ()
  | _ :: b, [] -> amount_is b
  | [], _ :: m -> amount_is m

(* {1 Windows with the same values} *)

(* The values of a window, seen by two questions at one pixel each, are the same numbers, and both call it cloudy or neither. *)
let[@def] same_window (g : green_asked) (l : shot list) (h : green_asked) (m : shot list) (x : which) (w : window) : bool = same_maybe (window_value h x w m) (window_value g x w l) && (if is_cloudy g x w l then is_cloudy h x w m else not (is_cloudy h x w m))
let[@def] rec same_windows (g : green_asked) (l : shot list) (h : green_asked) (m : shot list) (x : which) (windows : window list) : bool = match windows with [] -> true | w :: r -> same_window g l h m x w && same_windows g l h m x r
(* Lists with the same ends and of one length. *)
let[@def] level_with (l : part list) (m : part list) : bool = amount_of l = amount_of m && same_maybe (largest_in l) (largest_in m) && same_maybe (smallest_in l) (smallest_in m)
let (value_up @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (x : which) (w : window) (l : shot list) : {u : unit | maybe_up (window_value g x w l)} =
  Green_laws.which_of_def true; Green_laws.which_of_def false; Green_laws.found_is g (match x with Second -> true | First -> false) w l
let (values_up @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (x : which) (windows : window list) (l : shot list) : {u : unit | all_up (range_values g x windows l)} =
  Green_laws.which_of_def true; Green_laws.which_of_def false; Green_laws.range_is g (match x with Second -> true | First -> false) windows l (Green_spec.no_range ())
let (level_more @ total) (p : {p : part | is_up p}) (q : {q : part | is_up q && same p q}) (l : {l : part list | all_up l}) (m : {m : part list | all_up m && level_with l m}) : {u : unit | level_with (p :: l) (q :: m)} =
  let a = p :: l in let b = q :: m in level_with_def l m; level_with_def a b; amount_of_def a; amount_of_def b; largest_in_def a; largest_in_def b; smallest_in_def a; smallest_in_def b; ends_up l; ends_up m;
  same_maybe_def (largest_in l) (largest_in m); same_maybe_def (smallest_in l) (smallest_in m); same_maybe_def (largest_in a) (largest_in b); same_maybe_def (smallest_in a) (smallest_in b);
  maybe_up_def (largest_in l); maybe_up_def (largest_in m); maybe_up_def (smallest_in l); maybe_up_def (smallest_in m);
  (match largest_in l, largest_in m with Some u, Some v -> order_kept u v p; order_kept p q v | _ -> ()); match smallest_in l, smallest_in m with Some u, Some v -> order_kept u v p; order_kept p q v | _ -> ()
let rec (range_kept @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (l : shot list) (h : {h : green_asked | same_arguments g h}) (m : shot list) (x : which) (windows : {w : window list | same_windows g l h m x w}) :
    {u : unit | level_with (range_values h x windows m) (range_values g x windows l)} =
  same_arguments_def g h; same_windows_def g l h m x windows; range_values_def g x windows l; range_values_def h x windows m;
  match windows with
  | [] -> level_with_def [] []; same_self (largest_in []); same_self (smallest_in [])
  | w :: r ->
    range_kept g l h m x r; same_window_def g l h m x w; let p = window_value h x w m in let q = window_value g x w l in same_maybe_def p q; value_up g x w l; value_up h x w m; maybe_up_def p; maybe_up_def q; values_up g x r l; values_up h x r m;
    match p, q with Some p, Some q -> level_more p q (range_values h x r m) (range_values g x r l) | _ -> ()

(* {1 The same condition} *)

let (scaled_same @ total) (p : part) (q : part) (k : {k : t | 0Z < k}) (m : {m : t | 0Z < m && p.over_ * k = m * q.over_ && p.under_ * k = m * q.under_}) : {u : unit | same p q} =
  same_def p q; up_product k m; let _ : {u : unit | (p.over_ * k) * (m * q.under_) = (m * q.over_) * (p.under_ * k)} = () in
  let _ : {u : unit | (p.over_ * q.under_) * (k * m) = (q.over_ * p.under_) * (k * m)} = () in cancel (p.over_ * q.under_) (q.over_ * p.under_) (k * m)
let (cut_same @ total) (p : {p : part | is_up p}) (q : {q : part | is_up q && same p q}) : {u : unit | same (cut p) (cut q) && is_up (cut p) && is_up (cut q)} =
  let zero = { over_ = 0Z; under_ = 1Z } in let one = { over_ = 1Z; under_ = 1Z } in cut_def p; cut_def q; is_up_def zero; is_up_def one; order_kept p q zero; order_kept p q one; same_def zero zero; same_def one one;
  is_less_def p zero; is_less_def q zero; is_less_def one p; is_less_def one q
let[@def] raw (v : part) (low : part) (high : part) : part = { over_ = (v.over_ * low.under_ - low.over_ * v.under_) * high.under_; under_ = v.under_ * (high.over_ * low.under_ - low.over_ * high.under_) }
let (raw_up @ total) (v : {v : part | is_up v}) (low : {p : part | is_up p}) (high : {p : part | is_up p && is_less low p}) : {u : unit | is_up (raw v low high)} =
  raw_def v low high; is_up_def v; is_up_def (raw v low high); is_less_def low high; up_product v.under_ (high.over_ * low.under_ - low.over_ * high.under_)
let (first_moved @ total) (a : t) (b : t) (k : t) (m : {m : t | a * m = k * b}) (c : t) (d : t) (e : t) (f : t) : {u : unit | ((a * d - c * b) * f) * m = b * ((k * d - c * m) * f) && (b * (e * d - c * f)) * m = b * (m * (e * d - c * f))} =
  let _ : {u : unit | (a * d - c * b) * m = b * (k * d - c * m)} = () in ()
let (second_moved @ total) (c : t) (d : t) (k : t) (m : {m : t | c * m = k * d}) (a : t) (b : t) (e : t) (f : t) : {u : unit | ((a * d - c * b) * f) * m = d * ((a * m - k * b) * f) && (b * (e * d - c * f)) * m = d * (b * (e * m - k * f))} =
  let _ : {u : unit | (a * d - c * b) * m = d * (a * m - k * b)} = () in let _ : {u : unit | (e * d - c * f) * m = d * (e * m - k * f)} = () in ()
let (third_moved @ total) (e : t) (f : t) (k : t) (m : {m : t | e * m = k * f}) (a : t) (b : t) (c : t) (d : t) : {u : unit | ((a * d - c * b) * f) * m = f * ((a * d - c * b) * m) && (b * (e * d - c * f)) * m = f * (b * (k * d - c * m))} =
  let _ : {u : unit | (e * d - c * f) * m = f * (k * d - c * m)} = () in ()
let (between_same @ total) (v : {p : part | is_up p}) (low : {p : part | is_up p}) (high : {p : part | is_up p && is_less low p})
    (w : {p : part | is_up p && same v p}) (first_ : {p : part | is_up p && same low p}) (last : {p : part | is_up p && same high p && is_less first_ p}) :
    {u : unit | same (between_ v low high) (between_ w first_ last) && is_up (between_ v low high) && is_up (between_ w first_ last)} =
  is_up_def v; is_up_def low; is_up_def high; is_up_def w; is_up_def first_; is_up_def last; same_def v w; same_def low first_; same_def high last; order_kept low first_ high;
  let a = raw v low high in let b = raw w low high in let c = raw w first_ high in let d = raw w first_ last in raw_def v low high; raw_def w low high; raw_def w first_ high; raw_def w first_ last;
  raw_up v low high; raw_up w low high; raw_up w first_ high; raw_up w first_ last;
  first_moved v.over_ v.under_ w.over_ w.under_ low.over_ low.under_ high.over_ high.under_; scaled_same a b w.under_ v.under_;
  second_moved low.over_ low.under_ first_.over_ first_.under_ w.over_ w.under_ high.over_ high.under_; scaled_same b c first_.under_ low.under_;
  third_moved high.over_ high.under_ last.over_ last.under_ w.over_ w.under_ first_.over_ first_.under_; scaled_same c d last.under_ high.under_;
  same_on a b c; same_on a c d; cut_same a d; between__def v low high; between__def w first_ last
let (nothing_up @ total) (u : unit) : {u : unit | let z = { over_ = 0Z; under_ = 1Z } in is_up z && same z z} = let z = { over_ = 0Z; under_ = 1Z } in is_up_def z; same_def z z
let (condition_kept @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (l : shot list) (h : {h : green_asked | same_arguments g h}) (m : shot list) (x : which)
    (level_ : {u : unit | level_with (range_values h x h.windows m) (range_values g x g.windows l) && same_window g l h m x (last_window g.windows) && last_window h.windows === last_window g.windows}) :
    {u : unit | same_maybe (index_condition h x m) (index_condition g x l) && maybe_up (index_condition h x m) && maybe_up (index_condition g x l)} =
  same_arguments_def g h; let w = last_window g.windows in let a = range_values h x h.windows m in let b = range_values g x g.windows l in let v = window_value h x w m in let u = window_value g x w l in
  index_condition_def h x m; index_condition_def g x l; level_with_def a b; same_window_def g l h m x w; same_maybe_def v u; same_maybe_def (largest_in a) (largest_in b); same_maybe_def (smallest_in a) (smallest_in b);
  same_maybe_def (index_condition h x m) (index_condition g x l); maybe_up_def (index_condition h x m); maybe_up_def (index_condition g x l); nothing_up ();
  value_up g x w l; value_up h x w m; values_up g x g.windows l; values_up h x h.windows m; ends_up a; ends_up b; maybe_up_def v; maybe_up_def u; maybe_up_def (largest_in a); maybe_up_def (largest_in b); maybe_up_def (smallest_in a); maybe_up_def (smallest_in b);
  match v, u, smallest_in a, smallest_in b, largest_in a, largest_in b with
  | Some v, Some u, Some c, Some d, Some e, Some f -> order_kept c d e; order_kept e f d; if is_less c e then between_same v c e u d f else ()
  | _ -> ()
let (share_kept @ total) (g : green_asked) (l : shot list) (h : {h : green_asked | same_arguments g h}) (m : shot list)
    (level_ : {u : unit | same_maybe (index_condition h First m) (index_condition g First l) && maybe_up (index_condition h First m) && maybe_up (index_condition g First l)
      && same_maybe (index_condition h Second m) (index_condition g Second l) && maybe_up (index_condition h Second m) && maybe_up (index_condition g Second l)}) :
    {u : unit | same_maybe (pixel_share h m) (pixel_share g l) && maybe_up (pixel_share h m) && maybe_up (pixel_share g l)} =
  same_arguments_def g h; let p = index_condition h First m in let q = index_condition g First l in let r = index_condition h Second m in let s = index_condition g Second l in
  pixel_share_def h m; pixel_share_def g l; same_maybe_def p q; same_maybe_def r s; maybe_up_def p; maybe_up_def q; maybe_up_def r; maybe_up_def s; same_maybe_def (pixel_share h m) (pixel_share g l); maybe_up_def (pixel_share h m); maybe_up_def (pixel_share g l);
  match p, q, r, s with Some p, Some q, Some r, Some s -> order_kept p q r; order_kept r s q | _ -> ()

(* {1 The same area}  Pixel by pixel the same weight, the same condition, and cloudy or not. *)

let[@def] same_pixel (g : green_asked) (p : pixel) (h : green_asked) (q : pixel) : bool =
  p.weight = q.weight && same_maybe (pixel_share h q.shots) (pixel_share g p.shots) && maybe_up (pixel_share h q.shots) && maybe_up (pixel_share g p.shots)
  && (if cloudy_season g p.shots then cloudy_season h q.shots else not (cloudy_season h q.shots))
let[@def] rec same_pixels (g : green_asked) (l : pixel list) (h : green_asked) (m : pixel list) : bool = match l, m with [], [] -> true | p :: r, q :: s -> same_pixel g p h q && same_pixels g r h s | _ -> false
let[@def] same_area (g : green_asked) (l : pixel list) (h : green_asked) (m : pixel list) : bool =
  shares_over h m * shares_under g l = shares_over g l * shares_under h m && 0Z < shares_under g l && 0Z < shares_under h m && weight_known h m = weight_known g l && weight_clouded h m = weight_clouded g l && weight_all m = weight_all l
(* Each step below multiplies few things at a time: equal numbers times one more, the factors in another order, and a sum times a number. *)
let (times_same @ total) (x : t) (y : {y : t | x = y}) (k : t) : {o : unit | x * k = y * k} = ()
let (times_sum @ total) (x : t) (y : t) (k : t) : {o : unit | (x + y) * k = x * k + y * k} = ()
let (pairs_cross @ total) (x : t) (y : t) (z : t) (v : t) : {o : unit | (x * y) * (z * v) = (x * z) * (y * v)} = ()
let (last_two @ total) (x : t) (y : t) (z : t) : {o : unit | x * y * z = y * (x * z)} = ()
let (shares_cross @ total) (w : t) (a : t) (b : t) (c : t) (d : {d : t | c * b = a * d}) (u : t) (q : t) : {o : unit | (w * c * q) * (b * u) = (w * a * u) * (d * q)} =
  last_two w c q; last_two w a u; pairs_cross c (w * q) b u; pairs_cross a (w * u) d q; last_two w q u; last_two w u q; times_same (w * q * u) (w * u * q) (a * d); times_same (c * b) (a * d) (w * q * u)
let (rests_cross @ total) (b : t) (d : t) (s : t) (u : t) (p : t) (q : {q : t | p * u = s * q}) : {o : unit | (d * p) * (b * u) = (b * s) * (d * q)} =
  pairs_cross d p b u; pairs_cross b s d q; times_same (p * u) (s * q) (d * b)
let (sums_same @ total) (w : t) (a : t) (b : t) (c : t) (d : {d : t | c * b = a * d}) (s : t) (u : t) (p : t) (q : {q : t | p * u = s * q}) : {o : unit | (w * c * q + d * p) * (b * u) = (w * a * u + b * s) * (d * q)} =
  shares_cross w a b c d u q; rests_cross b d s u p q; times_sum (w * c * q) (d * p) (b * u); times_sum (w * a * u) (b * s) (d * q)
(* What a pixel in front of the others adds to the sum, and to the number under it. With names of their own a proof about them has no products in it. *)
let[@def] join_over (weight : t) (v : part option) (s : t) (u : t) : t = match v with Some v -> weight * v.over_ * u + v.under_ * s | None -> s
let[@def] join_under (v : part option) (u : t) : t = match v with Some v -> v.under_ * u | None -> u
let (shares_one @ total) (g : green_asked) (p : pixel) (r : pixel list) :
    {o : unit | let v = pixel_share g p.shots in shares_over g (p :: r) = join_over p.weight v (shares_over g r) (shares_under g r) && shares_under g (p :: r) = join_under v (shares_under g r)} =
  let v = pixel_share g p.shots in shares_over_def g (p :: r); shares_under_def g (p :: r); join_over_def p.weight v (shares_over g r) (shares_under g r); join_under_def v (shares_under g r)
let (factors_same @ total) (x : t) (y : {y : t | x = y}) (z : t) (v : {v : t | z = v}) : {o : unit | x * z = y * v} = ()
let (one_kept @ total) (w : t) (c : {c : part option | maybe_up c}) (d : {d : part option | maybe_up d && same_maybe c d}) (s : t) (u : {u : t | 0Z < u}) (p : t) (q : {q : t | 0Z < q && p * u = s * q}) :
    {o : unit | 0Z < join_under c q && 0Z < join_under d u && join_over w c p q * join_under d u = join_over w d s u * join_under c q} =
  same_maybe_def c d; maybe_up_def c; maybe_up_def d; join_under_def c q; join_under_def d u; join_over_def w c p q; join_over_def w d s u;
  match c, d with
  | Some a, Some b ->
    same_def a b; is_up_def a; is_up_def b; up_product a.under_ q; up_product b.under_ u; sums_same w b.over_ b.under_ a.over_ a.under_ s u p q;
    factors_same (join_over w c p q) (w * a.over_ * q + a.under_ * p) (join_under d u) (b.under_ * u); factors_same (join_over w d s u) (w * b.over_ * u + b.under_ * s) (join_under c q) (a.under_ * q)
  | _ -> ()
let rec (area_kept @ total) (g : green_asked) (l : pixel list) (h : green_asked) (m : {m : pixel list | same_pixels g l h m}) : {u : unit | same_area g l h m} =
  same_pixels_def g l h m; same_area_def g l h m; weight_known_def g l; weight_known_def h m; weight_clouded_def g l; weight_clouded_def h m; weight_all_def l; weight_all_def m;
  match l, m with
  | p :: r, q :: s ->
    area_kept g r h s; same_area_def g r h s; same_pixel_def g p h q; let c = pixel_share h q.shots in let d = pixel_share g p.shots in same_maybe_def c d; shares_one g p r; shares_one h q s;
    one_kept p.weight c d (shares_over g r) (shares_under g r) (shares_over h s) (shares_under h s)
  | _ -> shares_over_def g l; shares_over_def h m; shares_under_def g l; shares_under_def h m
(* The nearest whole numbers of equal fractions, and those below them. *)
let (rounded_same @ total) (half_up : bool) (p : t) (q : {q : t | 0Z < q}) (a : t) (b : {b : t | 0Z < b && p * b = a * q}) (k : t) : {u : unit | is_rounded half_up p q k === is_rounded half_up a b k} =
  is_rounded_def half_up p q k; is_rounded_def half_up a b k; is_nearest_def p q k; is_nearest_def a b k;
  if half_up then begin
    let u = 2Z * p + q in let v = 2Z * a + b in let s = 2Z * (k * q) in let t_ = 2Z * (k * b) in times_order u s b; times_order v t_ q; times_order (2Z * p - q) s b; times_order (2Z * a - b) t_ q;
    let _ : {u : unit | (2Z * p + q) * b = (2Z * a + b) * q && (2Z * p - q) * b = (2Z * a - b) * q && 2Z * (k * q) * b = 2Z * (k * b) * q} = () in () end
  else begin times_order p (k * q) b; times_order a (k * b) q; times_order p ((k + 1Z) * q) b; times_order a ((k + 1Z) * b) q; let _ : {u : unit | k * q * b = k * b * q && (k + 1Z) * q * b = (k + 1Z) * b * q} = () in () end
let (hundred_of @ total) (x : t) (y : t) : {o : unit | 100Z * x * y = x * (100Z * y)} = ()
let (first_apart @ total) (x : t) (y : t) (z : t) : {o : unit | x * y * z = x * (y * z)} = ()
let (both_times @ total) (s : t) (u : t) (p : t) (q : {q : t | p * u = s * q}) (k : t) (m : t) : {o : unit | (p * k) * (u * m) = (s * k) * (q * m)} =
  pairs_cross p k u m; pairs_cross s k q m; times_same (p * u) (s * q) (k * m)
let (crossed @ total) (s : t) (u : t) (p : t) (q : {q : t | p * u = s * q}) (a : t) (w : t) (b : t) : {o : unit | (100Z * p * a) * (u * w * b) = (100Z * s * a) * (q * w * b)} =
  hundred_of p a; hundred_of s a; first_apart u w b; first_apart q w b; let k = 100Z * a in let m = w * b in
  both_times s u p q k m; factors_same (100Z * p * a) (p * k) (u * w * b) (u * m); factors_same (100Z * s * a) (s * k) (q * w * b) (q * m)
let (figures_kept @ total) (g : {g : green_asked | is_sound_green g}) (h : {h : green_asked | is_sound_green h && same_arguments g h && same_area g g.pixels h h.pixels}) : {u : unit | Green_spec.green_figures h === Green_spec.green_figures g} =
  same_arguments_def g h; same_area_def g g.pixels h h.pixels; let a = Some 0Z :: Green_spec.green_figures g in let b = Some 0Z :: Green_spec.green_figures h in Green_laws.green_right g; Green_laws.green_right h; Common_laws.begins_told (Green_spec.green_figures g); Common_laws.begins_told (Green_spec.green_figures h);
  says_green_def g a; says_green_def h a; let known = weight_known g g.pixels in
  if known = 0Z then ()
  else begin
    Green_laws.under_all g; Green_laws.under_all h; under_all_of_def g; under_all_of_def h; let w = under_all_of g in let sa = g.green_scale.a in let sb = g.green_scale.b in
    let s = shares_over g g.pixels in let u = shares_under g g.pixels in let p = shares_over h h.pixels in let q = shares_under h h.pixels in crossed s u p q sa w sb;
    match value_in a with Some k -> rounded_same g.half_up (100Z * p * sa) (q * w * sb) (100Z * s * sa) (u * w * sb) k | None -> () end;
  value_in_def a; Green_laws.green_one h a b

(* {1 The laws of order} *)

let[@def] rec shots_moved (places : t list) (l : pixel list) : pixel list = match l with [] -> [] | p :: r -> { weight = p.weight; shots = arranged places p.shots } :: shots_moved places r
(* The images of a question in another order, each with its day and its numbers. *)
let[@def] images_moved (places : t list) (g : green_asked) : green_asked = { g with starts = arranged places g.starts; pixels = shots_moved places g.pixels }
let (window_moved @ total) (places : t list) (g : {g : green_asked | Range_spec.inside_in g.inside}) (h : {h : green_asked | same_arguments g h && h.starts === arranged places g.starts}) (x : which) (w : window) (l : {l : shot list | amount_of g.starts = amount_of l}) :
    {u : unit | same_window g l h (arranged places l) x w} =
  let m = arranged places l in let a = g.starts in same_arguments_def g h; same_window_def g l h m x w; window_value_def g x w l; window_value_def h x w m; is_cloudy_def g x w l; is_cloudy_def h x w m;
  taken_kept g h x w true h.starts m; taken_kept g h x w false h.starts m; taken_arranged g x w true places a l; taken_arranged g x w false places a l;
  let p = taken g x w true h.starts m in let q = taken g x w true a l in let r = taken g x w false h.starts m in let s = taken g x w false a l in taken_up g x w true h.starts m; taken_up g x w true a l; taken_up g x w false h.starts m; taken_up g x w false a l;
  alike_figures g p q; alike_figures g r s; figure_of_def g p; figure_of_def h p; figure_of_def g r; figure_of_def h r; match g.clouds with Last | Never | All -> ()
let rec (windows_moved @ total) (places : t list) (g : {g : green_asked | Range_spec.inside_in g.inside}) (h : {h : green_asked | same_arguments g h && h.starts === arranged places g.starts}) (x : which) (windows : window list) (l : {l : shot list | amount_of g.starts = amount_of l}) :
    {u : unit | same_windows g l h (arranged places l) x windows} =
  same_windows_def g l h (arranged places l) x windows; match windows with [] -> () | w :: r -> window_moved places g h x w l; windows_moved places g h x r l
let rec (pixels_moved @ total) (places : t list) (g : {g : green_asked | is_sound_green g}) (h : {h : green_asked | same_arguments g h && h.starts === arranged places g.starts && h.windows === g.windows}) (l : {l : pixel list | pixels_even (many g.starts) l}) :
    {u : unit | same_pixels g l h (shots_moved places l)} =
  shots_moved_def places l; same_pixels_def g l h (shots_moved places l); pixels_even_def (many g.starts) l; is_sound_green_def g; same_arguments_def g h;
  match l with
  | [] -> ()
  | p :: r ->
    pixels_moved places g h r; let q = { weight = p.weight; shots = arranged places p.shots } in same_pixel_def g p h q; amount_is g.starts; amount_is p.shots; let last = last_window g.windows in
    windows_moved places g h First g.windows p.shots; windows_moved places g h Second g.windows p.shots; range_kept g p.shots h q.shots First g.windows; range_kept g p.shots h q.shots Second g.windows; window_moved places g h First last p.shots; window_moved places g h Second last p.shots;
    condition_kept g p.shots h q.shots First (); condition_kept g p.shots h q.shots Second (); share_kept g p.shots h q.shots (); cloudy_season_def g p.shots; cloudy_season_def h q.shots; same_window_def g p.shots h q.shots First last; same_window_def g p.shots h q.shots Second last
let rec (weights_moved @ total) (places : t list) (l : pixel list) : {u : unit | Range_spec.pixels_weigh (shots_moved places l) === Range_spec.pixels_weigh l} =
  shots_moved_def places l; Range_spec.pixels_weigh_def l; Range_spec.pixels_weigh_def (shots_moved places l); match l with [] -> () | _ :: r -> weights_moved places r
(* A question with its images in another order is refused, as the days do not rise. The figures that are worked out from it are the same. *)
let (order_of_images @ total) (places : t list) (g : {g : green_asked | is_sound_green g && pixels_even (many g.starts) g.pixels}) : {u : unit | Green_spec.green_figures (images_moved places g) === Green_spec.green_figures g} =
  let h = images_moved places g in images_moved_def places g; same_arguments_def g h; pixels_moved places g h g.pixels; area_kept g g.pixels h h.pixels; is_sound_green_def g; is_sound_green_def h; weights_moved places g.pixels; figures_kept g h
