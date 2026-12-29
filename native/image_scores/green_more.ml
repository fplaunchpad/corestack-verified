(* An image outside all windows, the order of the pixels and that of the past years, and cloudy images beside clear ones. *)
open Bigint
open Word_spec
open Common_plain
open Asked_spec
open Reading_laws
open Plain_range
open Plain_green
open Range_laws
open Part_laws
open Order_laws
open Green_heart
open Green_order

(* {1 Whole answers} *)

let (first_same @ total) (g : green_asked) (h : {h : green_asked | green_checks h === green_checks g && is_even (Green g) && is_even (Green h)})
    (figures_ : {u : unit | is_sound_green g && is_sound_green h} -> {u : unit | Green_spec.green_figures h === Green_spec.green_figures g}) : {u : unit | reply_to (Green h) === reply_to (Green g)} =
  let n = Green g in let m = Green h in replied n; replied m; Question_spec.answer_def n; Question_spec.answer_def m; refused_is n; refused_is m; checks_of_def n; checks_of_def m; is_sound_def n; is_sound_def m;
  Question_spec.figures_def n; Question_spec.figures_def m; if Range_spec.refusal_of n = 0Z then figures_ () else ()
let (window_same @ total) (g : green_asked) (h : {h : green_asked | same_arguments g h && h.starts === g.starts}) (x : which) (w : window) (l : shot list) : {u : unit | window_value h x w l === window_value g x w l && is_cloudy h x w l === is_cloudy g x w l} =
  same_arguments_def g h; taken_kept g h x w true g.starts l; taken_kept g h x w false g.starts l; window_value_def g x w l; window_value_def h x w l; is_cloudy_def g x w l; is_cloudy_def h x w l;
  let p = taken g x w true g.starts l in let q = taken g x w false g.starts l in figure_of_def g p; figure_of_def h p; figure_of_def g q; figure_of_def h q
let rec (range_same @ total) (g : green_asked) (h : {h : green_asked | same_arguments g h && h.starts === g.starts}) (x : which) (windows : window list) (l : shot list) : {u : unit | range_values h x windows l === range_values g x windows l} =
  same_arguments_def g h; range_values_def g x windows l; range_values_def h x windows l; match windows with [] -> () | w :: r -> range_same g h x r l; window_same g h x w l
let (share_same @ total) (g : {g : green_asked | is_sound_green g}) (h : {h : green_asked | same_arguments g h && h.starts === g.starts && h.windows === g.windows}) (l : shot list) :
    {u : unit | pixel_share h l === pixel_share g l && cloudy_season h l === cloudy_season g l && maybe_up (pixel_share g l)} =
  same_arguments_def g h; let last = last_window g.windows in Green_laws.share_is g { weight = 0Z; shots = l }; range_same g h First g.windows l; range_same g h Second g.windows l; window_same g h First last l; window_same g h Second last l;
  index_condition_def g First l; index_condition_def h First l; index_condition_def g Second l; index_condition_def h Second l; pixel_share_def g l; pixel_share_def h l; cloudy_season_def g l; cloudy_season_def h l

(* {1 The order of the pixels} *)

let[@def] pixels_in_order (places : t list) (g : green_asked) : green_asked = { g with pixels = arranged places g.pixels }
let (other_first @ total) (x : t) (y : t) (z : t) : {o : unit | x * (y * z) = y * (x * z)} = ()
let (into_sum @ total) (k : t) (x : t) (y : t) : {o : unit | k * (x + y) = k * x + k * y} = ()
let (other_sums @ total) (w : t) (a : t) (b : t) (v : t) (c : t) (d : t) (s : t) (u : t) : {o : unit | w * a * (d * u) + b * (v * c * u + d * s) = v * c * (b * u) + d * (w * a * u + b * s) && b * (d * u) = d * (b * u)} =
  other_first (w * a) d u; other_first (v * c) b u; other_first b d s; other_first b d u; into_sum b (v * c * u) (d * s); into_sum d (w * a * u) (b * s)
let (over_twice @ total) (w : t) (a : part) (v : t) (b : part) (s : t) (u : t) :
    {o : unit | join_over w (Some a) (join_over v (Some b) s u) (join_under (Some b) u) = w * a.over_ * (b.under_ * u) + a.under_ * (v * b.over_ * u + b.under_ * s)} =
  join_over_def v (Some b) s u; join_under_def (Some b) u; join_over_def w (Some a) (v * b.over_ * u + b.under_ * s) (b.under_ * u)
let (under_twice @ total) (a : part) (b : part) (u : t) : {o : unit | join_under (Some a) (join_under (Some b) u) = a.under_ * (b.under_ * u)} =
  join_under_def (Some b) u; join_under_def (Some a) (b.under_ * u)
let (join_swap @ total) (w : t) (p : part option) (v : t) (q : part option) (s : t) (u : t) :
    {o : unit | join_over w p (join_over v q s u) (join_under q u) = join_over v q (join_over w p s u) (join_under p u) && join_under p (join_under q u) = join_under q (join_under p u)} =
  match p, q with
  | Some a, Some b -> over_twice w a v b s u; over_twice v b w a s u; under_twice a b u; under_twice b a u; other_sums w a.over_ a.under_ v b.over_ b.under_ s u
  | _ ->
    join_over_def v q s u; join_over_def w p s u; join_under_def q u; join_under_def p u; join_over_def w p (join_over v q s u) (join_under q u); join_over_def v q (join_over w p s u) (join_under p u); join_under_def p (join_under q u); join_under_def q (join_under p u)
let rec (shares_put @ total) (g : green_asked) (i : t) (p : pixel) (l : pixel list) : {u : unit | let m = put_at i p l in let n = p :: l in shares_over g m = shares_over g n && shares_under g m = shares_under g n} =
  put_at_def i p l;
  if i <= 0Z then ()
  else match l with
    | [] -> ()
    | q :: r ->
      let k = put_at (i - 1Z) p r in shares_put g (i - 1Z) p r; shares_one g q k; shares_one g p l; shares_one g q r; shares_one g p r;
      join_swap q.weight (pixel_share g q.shots) p.weight (pixel_share g p.shots) (shares_over g r) (shares_under g r)
let rec (weights_put @ total) (g : green_asked) (i : t) (p : pixel) (l : pixel list) :
    {u : unit | let m = put_at i p l in let n = p :: l in weight_known g m = weight_known g n && weight_clouded g m = weight_clouded g n && weight_all m = weight_all n} =
  let m = put_at i p l in let n = p :: l in put_at_def i p l; weight_known_def g m; weight_known_def g n; weight_clouded_def g m; weight_clouded_def g n; weight_all_def m; weight_all_def n;
  if i <= 0Z then ()
  else match l with
    | [] -> ()
    | _ :: r -> let k = p :: r in weights_put g (i - 1Z) p r; weight_known_def g l; weight_clouded_def g l; weight_all_def l; weight_known_def g k; weight_clouded_def g k; weight_all_def k
let rec (area_arranged @ total) (g : green_asked) (places : t list) (l : pixel list) :
    {u : unit | let m = arranged places l in shares_over g m = shares_over g l && shares_under g m = shares_under g l && weight_known g m = weight_known g l && weight_clouded g m = weight_clouded g l && weight_all m = weight_all l} =
  arranged_def places l;
  match l with
  | [] -> ()
  | p :: r ->
    (match places with
      | [] -> ()
      | i :: later_ ->
        let q = arranged later_ r in area_arranged g later_ r; shares_put g i p q; weights_put g i p q; let a = p :: q in shares_over_def g a; shares_over_def g l; shares_under_def g a; shares_under_def g l; weight_known_def g a; weight_known_def g l;
        weight_clouded_def g a; weight_clouded_def g l; weight_all_def a; weight_all_def l)
let rec (area_same @ total) (g : {g : green_asked | is_sound_green g}) (h : {h : green_asked | same_arguments g h && h.starts === g.starts && h.windows === g.windows}) (l : pixel list) :
    {u : unit | shares_over h l = shares_over g l && shares_under h l = shares_under g l && weight_known h l = weight_known g l && weight_clouded h l = weight_clouded g l} =
  shares_over_def g l; shares_over_def h l; shares_under_def g l; shares_under_def h l; weight_known_def g l; weight_known_def h l; weight_clouded_def g l; weight_clouded_def h l; match l with [] -> () | p :: r -> share_same g h p.shots; area_same g h r
let (order_of_pixels @ total) (places : t list) (g : {g : green_asked | is_even (Green g)}) : {u : unit | reply_to (Green (pixels_in_order places g)) === reply_to (Green g)} =
  let h = pixels_in_order places g in pixels_in_order_def places g; same_arguments_def g h; is_even_def (Green g); is_even_def (Green h); even_arranged (many g.starts) places g.pixels; green_checks_def g; green_checks_def h; pixels_arranged places g.pixels;
  arranged_amount places g.pixels;
  first_same g h (fun _ -> area_same g h h.pixels; area_arranged g places g.pixels; same_area_def g g.pixels h h.pixels; is_sound_green_def g; area_within g g.pixels; figures_kept g h)

(* {1 Pixels without cropland}  The weight 0. *)

(* An area without cropland: no pixel counts, whatever its conditions are. *)
let (no_cropland @ total) (g : {g : green_asked | is_asked (Green g) && weight_all g.pixels = 0Z}) :
    {u : unit | let a = reply_to (Green g) in weight_in a = 0Z && value_in a === (match g.gone with Always -> Some 0Z | Leave | Zero -> None) && reason_in a = (match g.gone with Always -> 0Z | Leave | Zero -> 1Z)} =
  green_asked_is g; is_sound_green_def g; area_within g g.pixels; let a = reply_to (Green g) in says_green_def g a; weight_in_def a; none_behind g
let (none_joined @ total) (v : part option) (s : t) (u : t) : {o : unit | join_over 0Z v s u * u = s * join_under v u} =
  join_over_def 0Z v s u; join_under_def v u; match v with Some v -> pairs_cross v.under_ s u 1Z; last_two v.under_ s u; let _ : {o : unit | (v.under_ * s) * u = s * (v.under_ * u)} = () in () | None -> ()
let[@def] with_empty (p : pixel) (g : green_asked) : green_asked = { g with pixels = p :: g.pixels }
(* One more pixel without cropland changes no answer. *)
let (empty_pixel @ total) (p : {p : pixel | p.weight = 0Z}) (g : {g : green_asked | is_asked (Green g) && is_asked (Green (with_empty p g))}) : {u : unit | reply_to (Green (with_empty p g)) === reply_to (Green g)} =
  let h = with_empty p g in with_empty_def p g; same_arguments_def g h; green_asked_is g; green_asked_is h; is_sound_green_def g; is_sound_green_def h; let l = g.pixels in let m = p :: l in
  area_same g h m; shares_one g p l; none_joined (pixel_share g p.shots) (shares_over g l) (shares_under g l); area_within g l; area_within h m; weight_known_def g m; weight_clouded_def g m; weight_all_def m; same_area_def g l h m; figures_kept g h

(* {1 The order of the past years} *)

let[@def] rec with_last (past : window list) (season : window) : window list = match past with [] -> [ season ] | w :: r -> w :: with_last r season
let[@def] past_in_order (places : t list) (past : window list) (season : window) (g : green_asked) : green_asked = { g with windows = with_last (arranged places past) season }
let rec (last_told @ total) (past : window list) (s : window) : {u : unit | last_window (with_last past s) === s && some_bad_window (with_last past s) === (some_bad_window past || bad_window s) && amount_of (with_last past s) = amount_of past + 1Z} =
  let l = with_last past s in with_last_def past s; last_window_def l; some_bad_window_def l; some_bad_window_def past; some_bad_window_def []; amount_of_def l; amount_of_def past; amount_of_def ([] : window list);
  match past with [] -> () | w :: r -> last_told r s; with_last_def r s
let[@def] window_front (g : green_asked) (x : which) (w : window) (l : shot list) (rest : part list) : part list = match window_value g x w l with Some v -> if g.leaves && is_cloudy g x w l then rest else v :: rest | None -> rest
let (range_one @ total) (g : green_asked) (x : which) (w : window) (r : window list) (l : shot list) : {u : unit | range_values g x (w :: r) l === window_front g x w l (range_values g x r l)} =
  range_values_def g x (w :: r) l; window_front_def g x w l (range_values g x r l)
let (window_front_up @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (x : which) (w : window) (l : shot list) (r : {r : part list | all_up r}) : {u : unit | all_up (window_front g x w l r)} =
  window_front_def g x w l r; value_up g x w l; maybe_up_def (window_value g x w l); all_up_def (window_front g x w l r)
let (window_front_alike @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (x : which) (w : window) (l : shot list) (r : {r : part list | all_up r}) (s : {s : part list | all_up s && alike r s}) :
    {u : unit | alike (window_front g x w l r) (window_front g x w l s)} =
  window_front_def g x w l r; window_front_def g x w l s; value_up g x w l; maybe_up_def (window_value g x w l); match window_value g x w l with Some v -> alike_more v r s | None -> ()
let (window_front_swap @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (x : which) (v : window) (w : window) (l : shot list) (r : {r : part list | all_up r}) :
    {u : unit | alike (window_front g x v l (window_front g x w l r)) (window_front g x w l (window_front g x v l r))} =
  let a = window_front g x w l r in let b = window_front g x v l r in window_front_def g x w l r; window_front_def g x v l r; window_front_def g x v l a; window_front_def g x w l b; alike_self a; alike_self b; alike_self r;
  value_up g x v l; value_up g x w l; maybe_up_def (window_value g x v l); maybe_up_def (window_value g x w l); match window_value g x v l, window_value g x w l with Some p, Some q -> alike_swap p q r | _ -> ()
let rec (range_put @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (x : which) (i : t) (w : window) (past : window list) (s : window) (l : shot list) :
    {u : unit | alike (range_values g x (with_last (put_at i w past) s) l) (range_values g x (with_last (w :: past) s) l)} =
  put_at_def i w past; with_last_def (w :: past) s; alike_self (range_values g x (with_last (w :: past) s) l); let rest = range_values g x (with_last past s) l in range_one g x w (with_last past s) l;
  if i <= 0Z then ()
  else match past with
    | [] -> with_last_def [ w ] s
    | v :: r ->
      let p = put_at (i - 1Z) w r in range_put g x (i - 1Z) w r s l; with_last_def (v :: p) s; with_last_def (v :: r) s; with_last_def (w :: r) s; let few = range_values g x (with_last r s) l in let many_ = range_values g x (with_last p s) l in
      range_one g x v (with_last p s) l; range_one g x v (with_last r s) l; range_one g x w (with_last r s) l; values_up g x (with_last r s) l; values_up g x (with_last p s) l; window_front_up g x w l few; window_front_up g x v l few;
      window_front_alike g x v l many_ (window_front g x w l few); window_front_swap g x v w l few; window_front_up g x v l many_; window_front_up g x v l (window_front g x w l few); window_front_up g x w l rest;
      alike_on (window_front g x v l many_) (window_front g x v l (window_front g x w l few)) (window_front g x w l rest)
let rec (range_arranged @ total) (g : {g : green_asked | Range_spec.inside_in g.inside}) (x : which) (places : t list) (past : window list) (s : window) (l : shot list) :
    {u : unit | alike (range_values g x (with_last (arranged places past) s) l) (range_values g x (with_last past s) l)} =
  arranged_def places past; alike_self (range_values g x (with_last past s) l);
  match past with
  | [] -> ()
  | w :: r ->
    (match places with
      | [] -> ()
      | i :: later_ ->
        let q = arranged later_ r in range_arranged g x later_ r s l; range_put g x i w q s l; with_last_def (w :: q) s; with_last_def (w :: r) s; range_one g x w (with_last q s) l; range_one g x w (with_last r s) l;
        let a = range_values g x (with_last q s) l in let b = range_values g x (with_last r s) l in values_up g x (with_last q s) l; values_up g x (with_last r s) l; values_up g x (with_last (put_at i w q) s) l; window_front_up g x w l a; window_front_up g x w l b;
        window_front_alike g x w l a b; alike_on (range_values g x (with_last (put_at i w q) s) l) (window_front g x w l a) (window_front g x w l b))
let (condition_past @ total) (places : t list) (past : window list) (s : window) (g : {g : green_asked | is_sound_green g && g.windows === with_last past s}) (x : which) (l : shot list) :
    {u : unit | let h = past_in_order places past s g in same_maybe (index_condition h x l) (index_condition g x l) && maybe_up (index_condition h x l) && maybe_up (index_condition g x l)} =
  let h = past_in_order places past s g in past_in_order_def places past s g; same_arguments_def g h; is_sound_green_def g; last_told past s; last_told (arranged places past) s; range_same g h x h.windows l; range_arranged g x places past s l; window_same g h x s l;
  let a = range_values h x h.windows l in let b = range_values g x g.windows l in alike_def a b; level_with_def a b; same_window_def g l h l x s; same_self (window_value g x s l); condition_kept g l h l x ()
let rec (pixels_past @ total) (places : t list) (past : window list) (s : window) (g : {g : green_asked | is_sound_green g && g.windows === with_last past s}) (l : pixel list) : {u : unit | same_pixels g l (past_in_order places past s g) l} =
  let h = past_in_order places past s g in past_in_order_def places past s g; same_pixels_def g l h l;
  match l with
  | [] -> ()
  | p :: r ->
    pixels_past places past s g r; condition_past places past s g First p.shots; condition_past places past s g Second p.shots; same_arguments_def g h; share_kept g p.shots h p.shots (); same_pixel_def g p h p; cloudy_season_def g p.shots; cloudy_season_def h p.shots;
    last_told past s; last_told (arranged places past) s; window_same g h First s p.shots; window_same g h Second s p.shots
let (order_of_past @ total) (places : t list) (past : window list) (season : window) (g : {g : green_asked | is_even (Green g) && g.windows === with_last past season}) :
    {u : unit | reply_to (Green (past_in_order places past season g)) === reply_to (Green g)} =
  let h = past_in_order places past season g in past_in_order_def places past season g; same_arguments_def g h; is_even_def (Green g); is_even_def (Green h); green_checks_def g; green_checks_def h; last_told past season; last_told (arranged places past) season;
  arranged_amount places past; bad_arranged places past; first_same g h (fun _ -> pixels_past places past season g g.pixels; area_kept g g.pixels h g.pixels; figures_kept g h)

(* {1 An image outside all windows} *)

let[@def] rec shots_put (i : t) (s : shot list) (l : pixel list) : pixel list = match l, s with p :: r, v :: more_ -> { weight = p.weight; shots = put_at i v p.shots } :: shots_put i more_ r | _ -> l
(* The question with one image more, whose first day is [f] and which has the shot [s] at each pixel in its turn. *)
let[@def] image_put (i : t) (f : t) (s : shot list) (g : green_asked) : green_asked = { g with starts = put_at i f g.starts; pixels = shots_put i s g.pixels }
let[@def] rec is_outside (inside : inside) (windows : window list) (f : t) : bool = match windows with [] -> true | w :: r -> not (takes inside w f) && is_outside inside r f
let rec (taken_outside @ total) (g : green_asked) (x : which) (w : window) (c : bool) (i : t) (f : {f : t | not (takes g.inside w f)}) (s : shot) (a : t list) (l : {l : shot list | amount_of a = amount_of l}) :
    {u : unit | taken g x w c (put_at i f a) (put_at i s l) === taken g x w c a l} =
  put_at_def i f a; put_at_def i s l; amount_of_def a; amount_of_def l; let p = put_at i f a in let q = put_at i s l in taken_def g x w c p q; taken_def g x w c a l; taken_def g x w c [] [];
  if i <= 0Z then () else match a, l with _ :: b, _ :: m -> taken_outside g x w c (i - 1Z) f s b m | [], [] -> () | _ :: b, [] -> amount_is b | [], _ :: m -> amount_is m
let (window_outside @ total) (g : green_asked) (h : {h : green_asked | same_arguments g h}) (i : t) (f : {f : t | h.starts === put_at i f g.starts}) (s : shot) (x : which) (w : {w : window | not (takes g.inside w f)}) (l : {l : shot list | amount_of g.starts = amount_of l}) :
    {u : unit | window_value h x w (put_at i s l) === window_value g x w l && is_cloudy h x w (put_at i s l) === is_cloudy g x w l} =
  let m = put_at i s l in same_arguments_def g h; taken_kept g h x w true h.starts m; taken_kept g h x w false h.starts m; taken_outside g x w true i f s g.starts l; taken_outside g x w false i f s g.starts l;
  window_value_def g x w l; window_value_def h x w m; is_cloudy_def g x w l; is_cloudy_def h x w m; let p = taken g x w true g.starts l in let q = taken g x w false g.starts l in figure_of_def g p; figure_of_def h p; figure_of_def g q; figure_of_def h q
let rec (range_outside @ total) (g : green_asked) (h : {h : green_asked | same_arguments g h}) (i : t) (f : {f : t | h.starts === put_at i f g.starts}) (s : shot) (x : which) (windows : {w : window list | is_outside g.inside w f}) (l : {l : shot list | amount_of g.starts = amount_of l}) :
    {u : unit | range_values h x windows (put_at i s l) === range_values g x windows l && (let w = last_window windows in windows === [] || (window_value h x w (put_at i s l) === window_value g x w l && is_cloudy h x w (put_at i s l) === is_cloudy g x w l))} =
  same_arguments_def g h; is_outside_def g.inside windows f; range_values_def g x windows l; range_values_def h x windows (put_at i s l); last_window_def windows; match windows with [] -> () | w :: r -> window_outside g h i f s x w l; range_outside g h i f s x r l
let rec (pixels_outside @ total) (g : {g : green_asked | is_sound_green g && not (g.windows === [])}) (h : {h : green_asked | same_arguments g h && h.windows === g.windows}) (i : t) (f : {f : t | h.starts === put_at i f g.starts && is_outside g.inside g.windows f}) (s : shot list)
    (l : {l : pixel list | pixels_even (many g.starts) l && amount_of s = amount_of l}) : {u : unit | same_pixels g l h (shots_put i s l)} =
  shots_put_def i s l; same_pixels_def g l h (shots_put i s l); pixels_even_def (many g.starts) l; same_arguments_def g h; amount_of_def s; amount_of_def l;
  match l, s with
  | p :: r, v :: more_ ->
    pixels_outside g h i f more_ r; let m = put_at i v p.shots in let q = { weight = p.weight; shots = m } in amount_is g.starts; amount_is p.shots; range_outside g h i f v First g.windows p.shots; range_outside g h i f v Second g.windows p.shots;
    index_condition_def g First p.shots; index_condition_def h First m; index_condition_def g Second p.shots; index_condition_def h Second m; pixel_share_def g p.shots; pixel_share_def h m; cloudy_season_def g p.shots; cloudy_season_def h m; same_pixel_def g p h q;
    same_self (pixel_share g p.shots); Green_laws.share_is g p
  | [], [] -> ()
  | _ :: r, [] -> amount_is r
  | [], _ :: r -> amount_is r
let (outside_counts_nothing @ total) (i : t) (f : t) (s : shot list) (g : {g : green_asked | is_asked (Green g) && amount_of s = amount_of g.pixels && is_outside g.inside g.windows f && is_asked (Green (image_put i f s g))}) :
    {u : unit | reply_to (Green (image_put i f s g)) === reply_to (Green g)} =
  let h = image_put i f s g in image_put_def i f s g; same_arguments_def g h; green_asked_is g; green_asked_is h; is_asked_def (Green g); is_even_def (Green g); checks_of_def (Green g); green_checks_def g; first_reason_def (green_checks g); off_def 1Z (amount_of g.windows) 200Z;
  amount_of_def g.windows; pixels_outside g h i f s g.pixels; area_kept g g.pixels h h.pixels; figures_kept g h

(* {1 Cloudy images beside a clear one} *)

(* The shots without those that are not clear. *)
let[@def] rec clear_alone (l : shot list) : shot list = match l with [] -> [] | s :: r -> (if looks_clear s.quality then s else { red = None; near = None; third = None; quality = s.quality }) :: clear_alone r
let[@def] has_clear (g : green_asked) (x : which) (w : window) (l : shot list) : bool = not (is_none_in (taken g x w true g.starts l))
let rec (clear_taken @ total) (g : green_asked) (x : which) (w : window) (a : t list) (l : shot list) : {u : unit | taken g x w true a (clear_alone l) === taken g x w true a l} =
  clear_alone_def l; taken_def g x w true a l; taken_def g x w true a (clear_alone l); match a, l with _ :: b, s :: r -> clear_taken g x w b r; value_at_def g x s | _ -> ()
let (clear_first @ total) (g : green_asked) (x : which) (w : window) (l : {l : shot list | match g.clouds with All -> false | Never -> true | Last -> has_clear g x w l}) :
    {u : unit | window_value g x w l === window_value g x w (clear_alone l) && window_value g x w l === figure_of g (taken g x w true g.starts l) && not (is_cloudy g x w l)} =
  has_clear_def g x w l; clear_taken g x w g.starts l; window_value_def g x w l; window_value_def g x w (clear_alone l); is_cloudy_def g x w l
let (cloudy_last @ total) (g : green_asked) (x : which) (w : window) (l : {l : shot list | is_cloudy g x w l}) : {u : unit | not (has_clear g x w l) && g.clouds === Last && window_value g x w l === figure_of g (taken g x w false g.starts l) && not (window_value g x w l === None)} =
  has_clear_def g x w l; window_value_def g x w l; is_cloudy_def g x w l; let q = taken g x w false g.starts l in figure_of_def g q; is_none_in_def q; largest_in_def q
(* A question with its images in another order is refused, as the days do not rise. The answer is right for it all the same, but for that refusal. *)
let (images_told @ total) (places : t list) (g : {g : green_asked | is_asked (Green g)}) : {u : unit | says_green (images_moved places g) (reply_to (Green g))} =
  let h = images_moved places g in green_asked_is g; is_asked_def (Green g); is_even_def (Green g); images_moved_def places g; is_sound_green_def g; weights_moved places g.pixels; is_sound_green_def h; order_of_images places g;
  Green_laws.green_right h; Common_laws.begins_told (Green_spec.green_figures h)

(* {1 One index and two} *)

(* With both conditions the pixel has the smaller one. With one of them it has that one, or none when both are needed. With none it has none. *)
let (smaller_told @ total) (g : {g : green_asked | is_sound_green g}) (l : shot list) :
    {u : unit | let c = pixel_share g l in match index_condition g First l, index_condition g Second l, c with
      | Some p, Some q, Some c -> (c === p || c === q) && not (is_less p c) && not (is_less q c)
      | Some p, None, _ -> if g.both_needed then c === None else c === Some p
      | None, Some q, _ -> if g.both_needed then c === None else c === Some q
      | None, None, _ -> c === None
      | Some _, Some _, None -> false} =
  pixel_share_def g l; match index_condition g First l, index_condition g Second l with Some p, Some q -> is_less_def p p; is_less_def q q; is_less_def p q; is_less_def q p | _ -> ()
(* Only [last] takes values of cloudy images beside clear ones, so no weight counts as cloudy without it. *)
let rec (no_clouded @ total) (g : {g : green_asked | not (g.clouds === Last)}) (l : pixel list) : {u : unit | weight_clouded g l = 0Z} =
  weight_clouded_def g l; match l with [] -> () | p :: r -> no_clouded g r; let w = last_window g.windows in cloudy_season_def g p.shots; is_cloudy_def g First w p.shots; is_cloudy_def g Second w p.shots
let (never_clouded @ total) (g : {g : green_asked | is_asked (Green g) && not (g.clouds === Last)}) : {u : unit | clouded_in (reply_to (Green g)) = 0Z} =
  green_asked_is g; no_clouded g g.pixels; let a = reply_to (Green g) in says_green_def g a; clouded_in_def a
