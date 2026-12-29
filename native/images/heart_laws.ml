(* What a reader of the figures expects of the rules, proved of the definition. README.md lists the laws with their limits. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Class_spec
open Month_spec
open Value_spec
open Gap_spec

(* {1 The order of the images changes no figure}  Two neighbours change places at place [i], and then at each place of a list. *)

let[@def] rec swap_values (l : t option list) (i : t) : t option list = match l with x :: later -> (match later with y :: rest -> if i <= 0Z then y :: x :: rest else x :: swap_values later (i - 1Z) | [] -> l) | [] -> l
let[@def] rec swaps_values (l : t option list) (places : t list) : t option list = match places with [] -> l | i :: more -> swaps_values (swap_values l i) more
let[@def] rec swap_images (l : image list) (i : t) : image list = match l with x :: later -> (match later with y :: rest -> if i <= 0Z then y :: x :: rest else x :: swap_images later (i - 1Z) | [] -> l) | [] -> l
let[@def] rec swaps_images (l : image list) (places : t list) : image list = match places with [] -> l | i :: more -> swaps_images (swap_images l i) more
(* Two lists have the same figures. *)
let[@def] alike (a : t list) (b : t list) : bool @ ghost = ghost_ (total a = total b && long_ a = long_ b && largest a = largest b && in_order a === in_order b)
let (more_alike @ total) (v : t) (a : t list) (b : {b : t list | alike a b}) : {u : unit | alike (v :: a) (v :: b)} =
  alike_def a b; alike_def (v :: a) (v :: b); total_def (v :: a); total_def (v :: b); long__def (v :: a); long__def (v :: b); largest_def (v :: a); largest_def (v :: b); in_order_def (v :: a); in_order_def (v :: b); long__def a; long__def b;
  (match a with [] -> () | _ :: r -> Rank_laws.counts_up 0Z r); match b with [] -> () | _ :: r -> Rank_laws.counts_up 0Z r
let (two_alike @ total) (v : t) (w : t) (r : t list) : {u : unit | alike (v :: w :: r) (w :: v :: r)} =
  let a = v :: w :: r in let b = w :: v :: r in alike_def a b; total_def a; total_def b; total_def (v :: r); total_def (w :: r); long__def a; long__def b; long__def (v :: r); long__def (w :: r);
  largest_def a; largest_def b; largest_def (v :: r); largest_def (w :: r); in_order_def a; in_order_def b; in_order_def (v :: r); in_order_def (w :: r); Sorting.insert_swap v w (in_order r)
let (self_alike @ total) (l : t list) : {u : unit | alike l l} = alike_def l l
let[@def] kept_in (x : limit) (l : t option list) : t list = kept_values x (known_values l)
let (kept_first @ total) (x : limit) (v : t option) (l : t option list) : {u : unit | kept_in x (v :: l) === (match v with None -> kept_in x l | Some v -> if is_kept x v then v :: kept_in x l else kept_in x l)} =
  kept_in_def x (v :: l); kept_in_def x l; known_values_def (v :: l); kept_values_def x (known_values (v :: l))
let rec (swap_same @ total) (x : limit) (low : t) (high : t) (l : t option list) (i : t) :
    {u : unit | let m = swap_values l i in alike (kept_in x l) (kept_in x m) && all_of m = all_of l && long_ (known_values m) = long_ (known_values l) && all_within low high (known_values m) === all_within low high (known_values l)} =
  swap_values_def l i; self_alike (kept_in x l);
  match l with
  | v :: later ->
    (match later with
     | w :: rest ->
       let m = swap_values l i in known_values_def l; known_values_def later; known_values_def m; all_of_def l; all_of_def later; all_of_def m; kept_first x v later; kept_first x w rest; long__def (known_values l); long__def (known_values later); long__def (known_values m);
       all_within_def low high (known_values l); all_within_def low high (known_values later); all_within_def low high (known_values m);
       if i <= 0Z then begin
         let o = v :: rest in known_values_def o; all_of_def o; kept_first x w o; kept_first x v rest; long__def (known_values o); all_within_def low high (known_values o); self_alike (kept_in x l);
         match v, w with Some v, Some w -> two_alike v w (kept_in x rest) | _ -> ()
       end else begin
         let n = swap_values later (i - 1Z) in swap_same x low high later (i - 1Z); kept_first x v n; match v with Some v -> more_alike v (kept_in x later) (kept_in x n) | None -> ()
       end
     | [] -> ())
  | [] -> ()
(* The whole answer of a line without its limits of size: refusals, figure, reason and the three numbers. *)
let[@def] figure_values (q : asked) (given : t option list) : t option list =
  let known = known_values given in let images = all_of given in let why = figure_refusal q images known in
  if why <> 0Z then refuse why else let kept = kept_values q.above known in Some 0Z :: figure_put q images (long_ known) kept (sorted_for q kept)
let (swap_figure @ total) (q : asked) (l : t option list) (i : t) : {u : unit | figure_values q (swap_values l i) === figure_values q l} =
  let m = swap_values l i in swap_same q.above (-1_000_000_000Z) 1_000_000_000Z l i; figure_values_def q l; figure_values_def q m; let a = kept_in q.above l in let b = kept_in q.above m in kept_in_def q.above l; kept_in_def q.above m; alike_def a b;
  figure_refusal_def q (all_of l) (known_values l); figure_refusal_def q (all_of m) (known_values m); sorted_for_def q a; sorted_for_def q b; let s = sorted_for q a in figure_put_def q (all_of l) (long_ (known_values l)) a s; figure_put_def q (all_of m) (long_ (known_values m)) b s; figure_of_def q.what q.p a s; figure_of_def q.what q.p b s
let rec (order_figure @ total) (q : asked) (l : t option list) (places : t list) : {u : unit | figure_values q (swaps_values l places) === figure_values q l} =
  swaps_values_def l places; match places with [] -> () | i :: more -> swap_figure q l i; order_figure q (swap_values l i) more
(* The answer to a line is that of its values. *)
let (figure_whole @ total) (l : word list) : {u : unit | figure_reply l === (match figure_read l with None -> refuse 2Z | Some r -> figure_values r.asked r.given)} =
  figure_reply_def l; match figure_read l with None -> () | Some r -> figure_values_def r.asked r.given

(* {1 The order of the images changes no class} *)

let[@def] votes_in (zone : t) (w : window) (l : image list) : vote list = votes_of (inside zone w l)
let (votes_first @ total) (zone : t) (w : window) (x : image) (l : image list) :
    {u : unit | votes_in zone w (x :: l) === (match x.value with Some c -> if is_in zone w x.time then { at = x.time; class_ = c } :: votes_in zone w l else votes_in zone w l | None -> votes_in zone w l)} =
  votes_in_def zone w (x :: l); votes_in_def zone w l; inside_def zone w (x :: l); votes_of_def (inside zone w (x :: l))
let[@def] same_votes (lead : t list) (c : t) (a : vote list) (b : vote list) : bool @ ghost = ghost_ (votes_for c a = votes_for c b && how_many a = how_many b && latest lead a === latest lead b)
let (vote_more @ total) (lead : t list) (c : t) (x : vote) (a : vote list) (b : {b : vote list | same_votes lead c a b}) : {u : unit | same_votes lead c (x :: a) (x :: b)} =
  same_votes_def lead c a b; same_votes_def lead c (x :: a) (x :: b); votes_for_def c (x :: a); votes_for_def c (x :: b); how_many_def (x :: a); how_many_def (x :: b); latest_def lead (x :: a); latest_def lead (x :: b)
let (later_any @ total) (x : vote) (y : vote) (z : vote) : {u : unit | later_of x y === later_of y x && later_of x (later_of y z) === later_of y (later_of x z)} =
  later_of_def x y; later_of_def y x; later_of_def y z; later_of_def x z; later_of_def x (later_of y z); later_of_def y (later_of x z)
let (votes_two @ total) (lead : t list) (c : t) (x : vote) (y : vote) (r : vote list) : {u : unit | same_votes lead c (x :: y :: r) (y :: x :: r)} =
  let a = x :: y :: r in let b = y :: x :: r in same_votes_def lead c a b; votes_for_def c a; votes_for_def c b; votes_for_def c (x :: r); votes_for_def c (y :: r); how_many_def a; how_many_def b; how_many_def (x :: r); how_many_def (y :: r);
  latest_def lead a; latest_def lead b; latest_def lead (x :: r); latest_def lead (y :: r); match latest lead r with Some z -> later_any x y z | None -> later_any x y x
let rec (swap_votes @ total) (zone : t) (w : window) (lead : t list) (c : t) (l : image list) (i : t) :
    {u : unit | let m = swap_images l i in same_votes lead c (votes_in zone w l) (votes_in zone w m) && many m = many l && many (inside zone w m) = many (inside zone w l) && are_times m === are_times l && are_classes m === are_classes l} =
  let m = swap_images l i in swap_images_def l i; same_votes_def lead c (votes_in zone w l) (votes_in zone w l); many_def l; many_def m; are_times_def l; are_times_def m; are_classes_def l; are_classes_def m; inside_def zone w l; inside_def zone w m; many_def (inside zone w l); many_def (inside zone w m);
  match l with
  | x :: later ->
    (match later with
     | y :: rest ->
       many_def later; are_times_def later; are_classes_def later; inside_def zone w later; many_def (inside zone w later); votes_first zone w x later; votes_first zone w y rest;
       if i <= 0Z then begin
         let o = x :: rest in many_def o; are_times_def o; are_classes_def o; inside_def zone w o; many_def (inside zone w o); votes_first zone w y o; votes_first zone w x rest;
         match x.value, y.value with Some c1, Some c2 -> votes_two lead c { at = x.time; class_ = c1 } { at = y.time; class_ = c2 } (votes_in zone w rest) | _ -> ()
       end else begin
         let n = swap_images later (i - 1Z) in swap_votes zone w lead c later (i - 1Z); votes_first zone w x n; match x.value with Some k -> vote_more lead c { at = x.time; class_ = k } (votes_in zone w later) (votes_in zone w n) | None -> ()
       end
     | [] -> ())
  | [] -> ()
let rec (swap_tally @ total) (zone : t) (w : window) (l : image list) (i : t) (c : t) : {u : unit | tally (votes_in zone w (swap_images l i)) c === tally (votes_in zone w l) c} =
  let a = votes_in zone w l in let b = votes_in zone w (swap_images l i) in tally_def a c; tally_def b c; if 255Z < c then () else begin swap_votes zone w [] c l i; same_votes_def [] c a b; swap_tally zone w l i (c + 1Z) end
[@@decreases if 255Z < c then 0Z else 256Z - c]
let (swap_class @ total) (tie : t) (zone : t) (w : window) (l : image list) (i : t) :
    {u : unit | let m = swap_images l i in class_answer tie (inside zone w m) === class_answer tie (inside zone w l) && many m = many l && are_times m === are_times l && are_classes m === are_classes l} =
  let m = swap_images l i in let f = inside zone w l in let g = inside zone w m in let a = votes_in zone w l in let b = votes_in zone w m in votes_in_def zone w l; votes_in_def zone w m; class_answer_def tie f; class_answer_def tie g; swap_tally zone w l i 0Z;
  let lead = leaders (most_votes (tally a 0Z)) (tally a 0Z) in swap_votes zone w lead 0Z l i; same_votes_def lead 0Z a b; winner_def tie lead a; winner_def tie lead b; many_def f; many_def g; how_many_def a; how_many_def b;
  (match f with [] -> () | _ :: r -> Window_laws.many_up r); (match g with [] -> () | _ :: r -> Window_laws.many_up r); (match a with [] -> () | _ :: r -> Class_laws.votes_up 0Z r); (match b with [] -> () | _ :: r -> Class_laws.votes_up 0Z r)
let rec (order_class @ total) (tie : t) (zone : t) (w : window) (l : image list) (places : t list) :
    {u : unit | let m = swaps_images l places in class_answer tie (inside zone w m) === class_answer tie (inside zone w l) && many m = many l && are_times m === are_times l && are_classes m === are_classes l} =
  swaps_images_def l places; match places with [] -> () | i :: more -> swap_class tie zone w l i; order_class tie zone w (swap_images l i) more

(* {1 Whole lines}  The words of images behind the first six of a question about a class. *)

let[@def] rec image_words (l : image list) : word list = match l with [] -> [] | x :: rest -> Word (Some x.time) :: Word x.value :: image_words rest
let rec (words_back @ total) (l : image list) : {u : unit | images_of (image_words l) === l && are_images (image_words l)} =
  let w = image_words l in image_words_def l; images_of_def w; are_images_def w; match l with [] -> () | _ :: rest -> words_back rest
let[@def] class_line (from : t) (behind : t) (zone : t) (tie : t) (l : image list) : word list = Word (Some 4Z) :: Word (Some from) :: Word (Some behind) :: Word (Some zone) :: Word (Some tie) :: Word (Some (many l)) :: image_words l
let (order_class_line @ total) (from : t) (behind : t) (zone : t) (tie : t) (l : image list) (places : t list) : {u : unit | Question_spec.reply (class_line from behind zone tie (swaps_images l places)) === Question_spec.reply (class_line from behind zone tie l)} =
  let m = swaps_images l places in class_line_def from behind zone tie l; class_line_def from behind zone tie m; let a = class_line from behind zone tie l in let b = class_line from behind zone tie m in
  Question_spec.reply_def a; Question_spec.reply_def b; class_reply_def a; class_reply_def b; words_back l; words_back m; order_class tie zone { from; behind } l places
let[@def] rec value_words (l : t option list) : word list = match l with [] -> [] | v :: rest -> Word v :: value_words rest
let rec (values_back @ total) (l : t option list) : {u : unit | values_of (value_words l) === l && are_values (value_words l)} =
  let w = value_words l in value_words_def l; values_of_def w; are_values_def w; match l with [] -> () | _ :: rest -> values_back rest
(* The first eleven words of a question about a figure are numbers but for the limit. *)
type front = { what_is : t; p_is : t; how_is : t; limit_is : t option; why_is : t; image_is : t; value_is : t; kept_is : t; a_is : t; b_is : t }
let[@def] figure_line (f : front) (l : t option list) : word list =
  Word (Some 3Z) :: Word (Some f.what_is) :: Word (Some f.p_is) :: Word (Some f.how_is) :: Word f.limit_is :: Word (Some f.why_is) :: Word (Some f.image_is) :: Word (Some f.value_is) :: Word (Some f.kept_is) :: Word (Some f.a_is) :: Word (Some f.b_is)
  :: Word (Some (all_of l)) :: value_words l
let rec (swaps_many @ total) (l : t option list) (places : t list) : {u : unit | all_of (swaps_values l places) = all_of l} =
  swaps_values_def l places; match places with [] -> () | i :: more -> swap_same Free 0Z 0Z l i; swaps_many (swap_values l i) more
let (order_figure_line @ total) (f : front) (l : t option list) (places : t list) : {u : unit | Question_spec.reply (figure_line f (swaps_values l places)) === Question_spec.reply (figure_line f l)} =
  let m = swaps_values l places in let x = figure_line f l in let y = figure_line f m in figure_line_def f l; figure_line_def f m; Question_spec.reply_def x; Question_spec.reply_def y; figure_whole x; figure_whole y; figure_read_def x; figure_read_def y;
  values_back l; values_back m; swaps_many l places; match limit_of f.how_is f.limit_is f.why_is with None -> () | Some above -> order_figure { what = f.what_is; p = f.p_is; above; no_image = f.image_is; no_value = f.value_is; none_kept = f.kept_is; a = f.a_is; b = f.b_is } l places

(* {1 An image outside the window changes nothing}  It is put into the list at place [i]. *)

let[@def] rec put_image (x : image) (i : t) (l : image list) : image list = match l with [] -> [ x ] | y :: rest -> if i <= 0Z then x :: l else y :: put_image x (i - 1Z) rest
let rec (outside_is_out @ total) (zone : t) (w : window) (x : {x : image | not (is_in zone w x.time)}) (i : t) (l : image list) :
    {u : unit | let m = put_image x i l in inside zone w m === inside zone w l && many m = many l + 1Z && are_times m === (is_time x.time && are_times l)
      && are_classes m === ((match x.value with Some c -> from_to 0Z c 255Z | None -> true) && are_classes l)} =
  let m = put_image x i l in put_image_def x i l; inside_def zone w l; inside_def zone w m; many_def l; many_def m; are_times_def l; are_times_def m; are_classes_def l; are_classes_def m;
  match l with [] -> inside_def zone w []; many_def []; are_times_def []; are_classes_def [] | _ :: rest -> if i <= 0Z then () else outside_is_out zone w x (i - 1Z) rest
(* The limits: the list has room for one more, and time and class of the new image are in their ranges. *)
let (outside_class_line @ total) (from : t) (behind : t) (zone : t) (tie : t) (l : {l : image list | many l < 100_000Z})
    (x : {x : image | not (is_in zone { from; behind } x.time) && is_time x.time && (match x.value with Some c -> from_to 0Z c 255Z | None -> true)}) (i : t) :
    {u : unit | Question_spec.reply (class_line from behind zone tie (put_image x i l)) === Question_spec.reply (class_line from behind zone tie l)} =
  let m = put_image x i l in class_line_def from behind zone tie l; class_line_def from behind zone tie m; let a = class_line from behind zone tie l in let b = class_line from behind zone tie m in
  Question_spec.reply_def a; Question_spec.reply_def b; class_reply_def a; class_reply_def b; words_back l; words_back m; outside_is_out zone { from; behind } x i l
let[@def] images_line (from : t) (behind : t) (zone : t) (l : image list) : word list = Word (Some 2Z) :: Word (Some from) :: Word (Some behind) :: Word (Some zone) :: Word (Some (many l)) :: image_words l
let (outside_images_line @ total) (from : t) (behind : t) (zone : t) (l : {l : image list | many l < 100_000Z}) (x : {x : image | not (is_in zone { from; behind } x.time) && is_time x.time}) (i : t) :
    {u : unit | Question_spec.reply (images_line from behind zone (put_image x i l)) === Question_spec.reply (images_line from behind zone l)} =
  let m = put_image x i l in images_line_def from behind zone l; images_line_def from behind zone m; let a = images_line from behind zone l in let b = images_line from behind zone m in
  Question_spec.reply_def a; Question_spec.reply_def b; images_reply_def a; images_reply_def b; words_back l; words_back m; outside_is_out zone { from; behind } x i l
(* The same for a month: an image without a day that counts. *)
let[@def] rec put_sum (x : sum) (i : t) (l : sum list) : sum list = match l with [] -> [ x ] | y :: rest -> if i <= 0Z then x :: l else y :: put_sum x (i - 1Z) rest
let rec (outside_month @ total) (by : t) (w : window) (x : {x : sum | days_counted by w x = 0Z}) (i : t) (l : sum list) : {u : unit | found_in by w (put_sum x i l) === found_in by w l} =
  let m = put_sum x i l in put_sum_def x i l; found_in_def by w l; found_in_def by w m; match l with [] -> found_in_def by w [] | _ :: rest -> if i <= 0Z then () else outside_month by w x (i - 1Z) rest
(* Two windows side by side hold what one over both holds. *)
let rec (side_by_side @ total) (zone : t) (p : t) (q : {q : t | p <= q}) (r : {r : t | q <= r}) (l : image list) :
    {u : unit | many (inside zone { from = p; behind = q } l) + many (inside zone { from = q; behind = r } l) = many (inside zone { from = p; behind = r } l)} =
  let a = { from = p; behind = q } in let b = { from = q; behind = r } in let c = { from = p; behind = r } in inside_def zone a l; inside_def zone b l; inside_def zone c l; many_def (inside zone a l); many_def (inside zone b l); many_def (inside zone c l);
  match l with [] -> () | x :: rest -> side_by_side zone p q r rest; is_in_def zone a x.time; is_in_def zone b x.time; is_in_def zone c x.time

(* {1 Figures and the values behind them} *)

(* Rounding keeps the order of two fractions: p / q <= s / r. *)
let (nearest_keeps @ total) (p : t) (q : {q : t | 0Z < q}) (s : t) (r : {r : t | 0Z < r && p * r <= s * q}) : {u : unit | nearest p q <= nearest s r} =
  let x = nearest p q in let y = nearest s r in Place_laws.nearest_is p q; Place_laws.nearest_is s r; Plain.is_nearest_def p q x; Plain.is_nearest_def s r y;
  if x <= y then () else begin
    Quotient_laws.product_up q r; let _ : {u : unit | 2Z * (x * q) * r <= (2Z * p + q) * r && (2Z * s - r) * q < 2Z * (y * r) * q} =
      Quotient_laws.order_kept (2Z * (x * q)) (2Z * p + q) r; Quotient_laws.order_kept (2Z * s - r) (2Z * (y * r)) q in
    let _ : {u : unit | (y + 1Z) * (q * r) <= x * (q * r)} = Quotient_laws.order_kept (y + 1Z) x (q * r) in
    let _ : {u : unit | 2Z * (x * q) * r = 2Z * (x * (q * r)) && 2Z * (y * r) * q = 2Z * (y * (q * r)) && (y + 1Z) * (q * r) = y * (q * r) + q * r && (2Z * p + q) * r = 2Z * (p * r) + q * r && (2Z * s - r) * q = 2Z * (s * q) - q * r} = () in () end
let rec (total_between @ total) (low : t) (high : t) (l : {l : t list | all_within low high l}) : {u : unit | low * long_ l <= total l && total l <= high * long_ l} =
  all_within_def low high l; total_def l; long__def l; match l with [] -> () | v :: rest -> from_to_def low v high; total_between low high rest; let _ : {u : unit | low * (1Z + long_ rest) = low + low * long_ rest && high * (1Z + long_ rest) = high + high * long_ rest} = () in ()
let rec (there_between @ total) (low : t) (high : t) (l : {l : t list | all_within low high l}) (y : {y : t | 1Z <= Rank_laws.equal_to y l}) : {u : unit | low <= y && y <= high} =
  all_within_def low high l; Rank_laws.equal_to_def y l; match l with [] -> () | v :: rest -> from_to_def low v high; if v = y then () else there_between low high rest y
let (place_between @ total) (low : t) (high : t) (l : {l : t list | all_within low high l}) (j : {j : t | 1Z <= j && j <= long_ l}) : {u : unit | let y = number_in (in_order l) j in low <= y && y <= high} =
  let y = number_in (in_order l) j in Rank_laws.place_is_rank l j; Rank_laws.ranked_there l j y; there_between low high l y
(* The scale and the rounding keep a fraction between two whole numbers. *)
let (scale_between @ total) (low : t) (high : t) (a : {a : t | 1Z <= a}) (b : {b : t | 1Z <= b}) (e : {e : exact | 1Z <= e.under && low * e.under <= e.over_ && e.over_ <= high * e.under}) : {u : unit | nearest (low * a) b <= scaled a b e && scaled a b e <= nearest (high * a) b} =
  let u = e.under in scaled_def a b e; Figure_laws.above_0 u b; Figure_laws.above_0 a b; Quotient_laws.order_kept (low * u) e.over_ (a * b); Quotient_laws.order_kept e.over_ (high * u) (a * b);
  let _ : {x : unit | low * a * (u * b) = low * u * (a * b) && high * a * (u * b) = high * u * (a * b) && e.over_ * a * b = e.over_ * (a * b)} = () in
  nearest_keeps (low * a) b (e.over_ * a) (u * b); nearest_keeps (e.over_ * a) (u * b) (high * a) b
(* A mean, a largest value and a percentile lie between the least and the largest of the values, before the scale and after it. *)
let (figure_between @ total) (what : {w : t | 2Z <= w && w <= 4Z}) (p : {p : t | 0Z <= p && p <= 100Z}) (low : t) (high : t) (l : {l : t list | all_within low high l && (match l with [] -> false | _ :: _ -> true)}) (a : {a : t | 1Z <= a}) (b : {b : t | 1Z <= b}) :
    {u : unit | let e = figure_of what p l (in_order l) in 1Z <= e.under && low * e.under <= e.over_ && e.over_ <= high * e.under && nearest (low * a) b <= scaled a b e && scaled a b e <= nearest (high * a) b} =
  let s = in_order l in let e = figure_of what p l s in let k = long_ l in figure_of_def what p l s; long__def l; (match l with [] -> () | _ :: r -> Rank_laws.counts_up 0Z r); total_between low high l;
  (if what = 3Z then begin Rank_laws.none_more l 0Z; there_between low high l (largest l) end
   else if what = 4Z then begin
     percentile_def p k s; Figure_laws.ranks_are k p; let q = k * p / 100Z in Figure_plain.lower_rank_def k p; Figure_plain.upper_rank_def k p;
     if k * p mod 100Z = 0Z then begin if p = 0Z then place_between low high l 1Z else if p = 100Z then place_between low high l k else begin place_between low high l q; place_between low high l (q + 1Z) end end else place_between low high l (q + 1Z)
   end else ());
  scale_between low high a b e
(* The sum is the mean times the count, exactly and before anything is rounded. *)
let (sum_is_mean_times_count @ total) (p : t) (l : t list) (s : t list) :
    {u : unit | let sum = figure_of 0Z p l s in let count = figure_of 1Z p l s in let mean = figure_of 2Z p l s in sum.over_ * mean.under = mean.over_ * count.over_ && sum.under = 1Z && count.under = 1Z} =
  figure_of_def 0Z p l s; figure_of_def 1Z p l s; figure_of_def 2Z p l s
(* The days above a limit are at most the days with a value, and these at most all; and a higher limit keeps no more. *)
let rec (fewer_kept @ total) (low : t) (high : {h : t | low <= h}) (l : t option list) :
    {u : unit | long_ (kept_values (Above high) (known_values l)) <= long_ (kept_values (Above low) (known_values l)) && long_ (kept_values (Above low) (known_values l)) <= long_ (known_values l) && long_ (known_values l) <= all_of l} =
  let k = known_values l in known_values_def l; all_of_def l; Figure_laws.known_fewer (Above low) k;
  match l with
  | [] -> kept_values_def (Above high) []; kept_values_def (Above low) []; long__def []
  | v :: rest ->
    fewer_kept low high rest;
    (match v with Some x -> kept_values_def (Above high) k; kept_values_def (Above low) k; is_kept_def (Above high) x; is_kept_def (Above low) x; long__def k; long__def (kept_values (Above high) k); long__def (kept_values (Above low) k) | None -> ())

(* {1 Months}  The days that count are at most those of the window, when no two images overlap. *)

let rec (days_fit @ total) (w : {w : window | w.from <= w.behind}) (l : {l : sum list | sums_fine l}) :
    {u : unit | let c = (found_in 1Z w l).days in 0Z <= c && c <= w.behind - w.from && (match l with [] -> c = 0Z | x :: _ -> c <= larger 0Z (w.behind - x.first_))} =
  sums_fine_def l; found_in_def 1Z w l;
  match l with
  | [] -> ()
  | x :: rest ->
    days_fit w rest; days_counted_def 1Z w x; shared_days_def w x; from_to_def 1Z x.span 8Z; larger_def x.first_ w.from; smaller_def (x.first_ + x.span) w.behind; larger_def 0Z (smaller (x.first_ + x.span) w.behind - larger x.first_ w.from); larger_def 0Z (w.behind - x.first_);
    (match rest with [] -> () | y :: _ -> larger_def 0Z (w.behind - y.first_))

(* {1 Gaps} *)

(* A value that is there and is not dropped stays: only its scale is applied, and at a scale of 1 it is given out as it is. *)
let (known_stays @ total) (q : series) (l : point list) (d : {d : dated | match kept_value q d with Some _ -> true | None -> false}) :
    {u : unit | let f = fill q l d in f.way = 0Z && f.number_of_days = 0Z && (match d.worth with Some v -> result_of q f === Some (nearest (v * q.by_) q.over_by) && (q.by_ <> 1Z || q.over_by <> 1Z || result_of q f === Some v) | None -> false)} =
  let f = fill q l d in fill_def q l d; kept_value_def q d; result_of_def q f; match d.worth with Some v -> let e = { over_ = v; under = 1Z } in scaled_def q.by_ q.over_by e; nearest_def (v * q.by_) q.over_by | None -> ()
let[@def] rec points_within (low : t) (high : t) (l : point list) : bool = match l with [] -> true | p :: rest -> low <= p.v_ && p.v_ <= high && points_within low high rest
let rec (one_before @ total) (from : t) (day : t) (low : t) (high : t) (l : {l : point list | points_within low high l}) : {u : unit | match latest_before from day l with Some p -> low <= p.v_ && p.v_ <= high && p.on < day | None -> true} =
  points_within_def low high l; latest_before_def from day l; match l with [] -> () | _ :: rest -> one_before from day low high rest
let rec (one_after @ total) (day : t) (stop : t) (low : t) (high : t) (l : {l : point list | points_within low high l}) : {u : unit | match earliest_after day stop l with Some p -> low <= p.v_ && p.v_ <= high && day < p.on | None -> true} =
  points_within_def low high l; earliest_after_def day stop l; match l with [] -> () | _ :: rest -> one_after day stop low high rest
let rec (near_between @ total) (from : t) (stop : t) (low : t) (high : t) (l : {l : point list | points_within low high l}) : {u : unit | let k = points_count from stop l in 0Z <= k && low * k <= points_total from stop l && points_total from stop l <= high * k} =
  points_within_def low high l; points_count_def from stop l; points_total_def from stop l;
  match l with [] -> () | _ :: rest -> near_between from stop low high rest; let _ : {u : unit | let k = points_count from stop rest in low * (1Z + k) = low + low * k && high * (1Z + k) = high + high * k} = () in ()
(* A point of a straight line lies between its two ends. *)
let (line_between @ total) (v : t) (w : t) (x : {x : t | 0Z < x}) (y : {y : t | 0Z < y}) (low : {l : t | l <= v && l <= w}) (high : {h : t | v <= h && w <= h}) : {u : unit | let e = v * (x + y) + (w - v) * x in low * (x + y) <= e && e <= high * (x + y)} =
  Quotient_laws.order_kept low v y; Quotient_laws.order_kept low w x; Quotient_laws.order_kept v high y; Quotient_laws.order_kept w high x;
  let _ : {u : unit | v * (x + y) + (w - v) * x = v * y + w * x && low * (x + y) = low * y + low * x && high * (x + y) = high * y + high * x} = () in ()
let rec (before_day @ total) (from : t) (day : t) (l : point list) : {u : unit | match latest_before from day l with Some p -> p.on < day | None -> true} = latest_before_def from day l; match l with [] -> () | _ :: rest -> before_day from day rest
let rec (after_day @ total) (day : t) (stop : t) (l : point list) : {u : unit | match earliest_after day stop l with Some p -> day < p.on | None -> true} = earliest_after_def day stop l; match l with [] -> () | _ :: rest -> after_day day stop rest
(* A value filled by a line from both sides lies between its two neighbours, before the scale and after it. *)
let (line_fill_between @ total) (q : {q : series | q.method_ <> 0Z && 1Z <= q.by_ && 1Z <= q.over_by}) (l : point list) (d : {d : dated | kept_value q d === None}) :
    {u : unit | match latest_before (d.day - q.x) d.day l, earliest_after d.day (d.day + q.x) l, (fill q l d).result with
      | Some p, Some r, Some e -> let low = smaller p.v_ r.v_ in let high = larger p.v_ r.v_ in 1Z <= e.under && low * e.under <= e.over_ && e.over_ <= high * e.under && nearest (low * q.by_) q.over_by <= scaled q.by_ q.over_by e && scaled q.by_ q.over_by e <= nearest (high * q.by_) q.over_by
      | Some _, Some _, None -> false
      | _ -> true} =
  let day = d.day in fill_def q l d; by_line_def q l day;
  match latest_before (day - q.x) day l, earliest_after day (day + q.x) l, (fill q l d).result with
  | Some p, Some r, Some e ->
    before_day (day - q.x) day l; after_day day (day + q.x) l; smaller_def p.v_ r.v_; larger_def p.v_ r.v_; let low = smaller p.v_ r.v_ in let high = larger p.v_ r.v_ in line_between p.v_ r.v_ (day - p.on) (r.on - day) low high; scale_between low high q.by_ q.over_by e
  | _ -> ()
(* A filled value lies between the least and the largest of the known ones, by a line, from one side, or as a mean. *)
let (fill_between @ total) (q : {q : series | 1Z <= q.by_ && 1Z <= q.over_by}) (low : t) (high : t) (l : {l : point list | points_within low high l}) (d : {d : dated | kept_value q d === None}) :
    {u : unit | match (fill q l d).result with None -> true | Some e -> 1Z <= e.under && low * e.under <= e.over_ && e.over_ <= high * e.under && nearest (low * q.by_) q.over_by <= scaled q.by_ q.over_by e && scaled q.by_ q.over_by e <= nearest (high * q.by_) q.over_by} =
  let day = d.day in fill_def q l d; nothing_def 4Z; nothing_def 5Z;
  if q.method_ = 0Z then begin by_mean_def q l day; near_between (day - q.x) (day + q.y) low high l; match (fill q l d).result with Some e -> scale_between low high q.by_ q.over_by e | None -> () end
  else begin
    by_line_def q l day; one_before (day - q.x) day low high l; one_after day (day + q.x) low high l;
    (match latest_before (day - q.x) day l, earliest_after day (day + q.x) l with Some p, Some r -> line_between p.v_ r.v_ (day - p.on) (r.on - day) low high | _ -> ());
    match (fill q l d).result with Some e -> scale_between low high q.by_ q.over_by e | None -> () end

(* {1 One image} *)

(* The speed that is given out is above a whole limit exactly when the true speed is. *)
let (speed_above @ total) (u : {u : t | -500_000_000Z <= u && u <= 500_000_000Z}) (v : {v : t | -500_000_000Z <= v && v <= 500_000_000Z}) (limit : {l : t | 0Z <= l}) :
    {x : unit | match speed (Some u) (Some v) with Some r -> (limit < r) === (limit * limit < u * u + v * v) | None -> false} =
  speed_def (Some u) (Some v); Value_laws.square_small u; Value_laws.square_small v; let s = u * u + v * v in Value_laws.root_is s (-1Z) 1_000_000_000Z; let r = root_between s (-1Z) 1_000_000_000Z in
  if limit < r then Value_laws.squares limit (r - 1Z) else Value_laws.squares r limit
(* A difference lies from -1,000,000 to 1,000,000. *)
let (difference_between @ total) (both : t) (p : t option) (q : t option) : {u : unit | match difference both p q with Some r -> -1_000_000Z <= r && r <= 1_000_000Z | None -> true} =
  difference_def both p q;
  match p, q with
  | Some p, Some q -> if p < 0Z || q < 0Z || p + q = 0Z then () else begin let n = p + q in let z = 1_000_000Z * (p - q) in nearest_def (-1_000_000Z) 1Z; nearest_def 1_000_000Z 1Z; nearest_keeps (-1_000_000Z) 1Z z n; nearest_keeps z n 1_000_000Z 1Z end
  | _ -> ()
