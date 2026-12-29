(* Lists in another order. [arranged places l] puts the first of [l] at the first of the places among the others, which are in another order themselves. So for each
   order of a list there are such places. What is taken over a list is the same for all of them. *)
open Bigint
open Word_spec
open Asked_spec
open Plain_range
open Plain_green
open Range_laws
open Part_laws

let[@def] rec put_at (i : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : 'a list = if i <= 0Z then v :: l else match l with [] -> [ v ] | u :: r -> u :: put_at (i - 1Z) v r
let[@def] rec arranged (places : t list) (l : ('a : immutable_data) list) : 'a list = match l with [] -> [] | v :: r -> (match places with [] -> l | p :: later_ -> put_at p v (arranged later_ r))
let rec (put_amount @ total) (i : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : {u : unit | amount_of (put_at i v l) = amount_of l + 1Z} =
  put_at_def i v l; amount_of_def (put_at i v l); amount_of_def l; amount_of_def ([] : 'a list); if i <= 0Z then () else match l with [] -> () | _ :: r -> put_amount (i - 1Z) v r
let rec (arranged_amount @ total) (places : t list) (l : ('a : immutable_data) list) : {u : unit | amount_of (arranged places l) = amount_of l} =
  arranged_def places l; amount_of_def l; match l with [] -> () | v :: r -> (match places with [] -> () | p :: later_ -> arranged_amount later_ r; put_amount p v (arranged later_ r))

(* {1 Values that are the same number} *)

let[@def] same (p : part) (q : part) : bool = p.over_ * q.under_ = q.over_ * p.under_
let[@def] same_maybe (p : part option) (q : part option) : bool = match p, q with None, None -> true | Some p, Some q -> same p q | _ -> false
let (cancel @ total) (p : t) (q : t) (y : {y : t | 0Z < y}) : {u : unit | (p = q) === (p * y = q * y)} = times_order p q y; times_order q p y
let (same_is @ total) (p : {p : part | is_up p}) (q : {q : part | is_up q}) : {u : unit | same p q === (not (is_less p q) && not (is_less q p))} = same_def p q; is_less_def p q; is_less_def q p
let (same_on @ total) (p : {p : part | is_up p}) (q : {q : part | is_up q && same p q}) (r : {r : part | is_up r && same q r}) : {u : unit | same p r} =
  same_is p q; same_is q r; same_is p r; not_less p q r; not_less r q p
(* A number in the place of the same number changes no order. *)
let (order_kept @ total) (p : {p : part | is_up p}) (q : {q : part | is_up q && same p q}) (r : {r : part | is_up r}) : {u : unit | is_less p r === is_less q r && is_less r p === is_less r q} =
  same_is p q; (if is_less p r then less_on q p r else ()); (if is_less q r then less_on p q r else ()); (if is_less r p then less_on r p q else ()); if is_less r q then less_on r q p else ()
let (same_maybe_on @ total) (p : {p : part option | maybe_up p}) (q : {q : part option | maybe_up q && same_maybe p q}) (r : {r : part option | maybe_up r && same_maybe q r}) : {u : unit | same_maybe p r} =
  maybe_up_def p; maybe_up_def q; maybe_up_def r; same_maybe_def p q; same_maybe_def q r; same_maybe_def p r; match p, q, r with Some p, Some q, Some r -> same_on p q r | _ -> ()

(* {1 Lists of values that lead to the same figures} *)

let[@def] alike (l : part list) (m : part list) : bool =
  amount_of l = amount_of m && sum_under l = sum_under m && sum_over l = sum_over m && same_maybe (largest_in l) (largest_in m) && same_maybe (smallest_in l) (smallest_in m)
let (same_self @ total) (p : part option) : {u : unit | same_maybe p p} = same_maybe_def p p; match p with Some p -> same_def p p | None -> ()
let (alike_self @ total) (l : part list) : {u : unit | alike l l} = alike_def l l; same_self (largest_in l); same_self (smallest_in l)
let (ends_up @ total) (l : {l : part list | all_up l}) : {u : unit | maybe_up (largest_in l) && maybe_up (smallest_in l)} = largest_up l; smallest_up l
let (alike_on @ total) (l : {l : part list | all_up l}) (m : {m : part list | all_up m && alike l m}) (n : {n : part list | all_up n && alike m n}) : {u : unit | alike l n} =
  alike_def l m; alike_def m n; alike_def l n; ends_up l; ends_up m; ends_up n; same_maybe_on (largest_in l) (largest_in m) (largest_in n); same_maybe_on (smallest_in l) (smallest_in m) (smallest_in n)
let (alike_more @ total) (v : {v : part | is_up v}) (l : {l : part list | all_up l}) (m : {m : part list | all_up m && alike l m}) : {u : unit | alike (v :: l) (v :: m)} =
  let a = v :: l in let b = v :: m in alike_def l m; alike_def a b; amount_of_def a; amount_of_def b; sum_under_def a; sum_under_def b; sum_over_def a; sum_over_def b; largest_in_def a; largest_in_def b; smallest_in_def a; smallest_in_def b;
  same_maybe_def (largest_in l) (largest_in m); same_maybe_def (smallest_in l) (smallest_in m); same_maybe_def (largest_in a) (largest_in b); same_maybe_def (smallest_in a) (smallest_in b); same_def v v; ends_up l; ends_up m;
  maybe_up_def (largest_in l); maybe_up_def (largest_in m); maybe_up_def (smallest_in l); maybe_up_def (smallest_in m);
  (match largest_in l, largest_in m with Some p, Some q -> order_kept p q v | _ -> ()); match smallest_in l, smallest_in m with Some p, Some q -> order_kept p q v | _ -> ()
let (swap_sums @ total) (a : t) (b : t) (c : t) (d : t) (s : t) (u : t) : {ok : unit | a * (d * u) + b * (c * u + d * s) = c * (b * u) + d * (a * u + b * s) && b * (d * u) = d * (b * u)} = ()
let (alike_swap @ total) (v : {v : part | is_up v}) (w : {w : part | is_up w}) (l : {l : part list | all_up l}) : {u : unit | alike (v :: w :: l) (w :: v :: l)} =
  let a = w :: l in let b = v :: l in let c = v :: a in let d = w :: b in alike_def c d; amount_of_def a; amount_of_def b; amount_of_def c; amount_of_def d; sum_under_def a; sum_under_def b; sum_under_def c; sum_under_def d;
  sum_over_def a; sum_over_def b; sum_over_def c; sum_over_def d; swap_sums v.over_ v.under_ w.over_ w.under_ (sum_over l) (sum_under l); largest_in_def a; largest_in_def b; largest_in_def c; largest_in_def d;
  smallest_in_def a; smallest_in_def b; smallest_in_def c; smallest_in_def d; same_maybe_def (largest_in c) (largest_in d); same_maybe_def (smallest_in c) (smallest_in d); same_def v v; same_def w w; same_is v w; same_is w v; ends_up l;
  maybe_up_def (largest_in l); maybe_up_def (smallest_in l); is_less_def v w; is_less_def w v;
  (match largest_in l with
    | None -> ()
    | Some u -> same_def u u; is_less_def u v; is_less_def v u; is_less_def u w; is_less_def w u; (if is_less v u then (if is_less w u then () else less_on v u w) else if is_less w u then less_on w u v else ()));
  match smallest_in l with
  | None -> ()
  | Some u -> same_def u u; is_less_def u v; is_less_def v u; is_less_def u w; is_less_def w u; (if is_less u v then (if is_less u w then () else less_on w u v) else if is_less u w then less_on v u w else ())
let rec (alike_put @ total) (i : t) (v : {v : part | is_up v}) (l : {l : part list | all_up l}) : {u : unit | alike (put_at i v l) (v :: l) && all_up (put_at i v l)} =
  let p = put_at i v l in put_at_def i v l; all_up_def p; all_up_def (v :: l); all_up_def l; alike_self (v :: l);
  if i <= 0Z then () else match l with
    | [] -> all_up_def [ v ]
    | w :: r -> let q = put_at (i - 1Z) v r in alike_put (i - 1Z) v r; all_up_def (v :: r); alike_more w q (v :: r); alike_swap w v r; all_up_def (w :: v :: r); alike_on p (w :: v :: r) (v :: l)
(* Alike lists have the same figure and are empty together. *)
let (alike_figures @ total) (g : green_asked) (l : {l : part list | all_up l}) (m : {m : part list | all_up m && alike l m}) : {u : unit | same_maybe (figure_of g l) (figure_of g m) && is_none_in l === is_none_in m} =
  alike_def l m; figure_of_def g l; figure_of_def g m; is_none_in_def l; is_none_in_def m; amount_is l; amount_is m; amount_of_def l; amount_of_def m; same_self (figure_of g l);
  match l, m with [], [] -> () | _ :: r, _ :: s -> amount_is r; amount_is s | _ :: r, [] -> amount_is r | [], _ :: s -> amount_is s

(* {1 Windows and refusals} *)

let rec (bad_put @ total) (i : t) (w : window) (l : window list) : {u : unit | some_bad_window (put_at i w l) === (some_bad_window l || bad_window w)} =
  put_at_def i w l; some_bad_window_def (put_at i w l); some_bad_window_def l; some_bad_window_def []; if i <= 0Z then () else match l with [] -> () | _ :: r -> bad_put (i - 1Z) w r
let rec (bad_arranged @ total) (places : t list) (l : window list) : {u : unit | some_bad_window (arranged places l) === some_bad_window l} =
  arranged_def places l; some_bad_window_def l; match l with [] -> () | w :: r -> (match places with [] -> () | p :: later_ -> bad_arranged later_ r; bad_put p w (arranged later_ r))
let rec (pixel_put @ total) (i : t) (p : pixel) (l : pixel list) :
    {u : unit | let m = put_at i p l in some_bad_band m === (some_bad_band l || bad_band p.shots) && some_bad_quality m === (some_bad_quality l || bad_quality p.shots)
      && bad_weight (weights_of m) === (bad_weight (weights_of l) || off 1Z p.weight 1_000_000_000Z)} =
  let m = put_at i p l in put_at_def i p l; some_bad_band_def m; some_bad_band_def l; some_bad_quality_def m; some_bad_quality_def l; weights_of_def m; weights_of_def l; bad_weight_def (weights_of m); bad_weight_def (weights_of l);
  some_bad_band_def []; some_bad_quality_def []; weights_of_def []; bad_weight_def [];
  if i <= 0Z then () else match l with [] -> () | _ :: r -> pixel_put (i - 1Z) p r
let rec (pixels_arranged @ total) (places : t list) (l : pixel list) :
    {u : unit | let m = arranged places l in some_bad_band m === some_bad_band l && some_bad_quality m === some_bad_quality l && bad_weight (weights_of m) === bad_weight (weights_of l)} =
  arranged_def places l; some_bad_band_def l; some_bad_quality_def l; weights_of_def l; bad_weight_def (weights_of l);
  match l with [] -> () | p :: r -> (match places with [] -> () | i :: later_ -> pixels_arranged later_ r; pixel_put i p (arranged later_ r))
let rec (even_put @ total) (k : t) (i : t) (p : pixel) (l : pixel list) : {u : unit | pixels_even k (put_at i p l) === (pixels_even k l && many p.shots = k)} =
  put_at_def i p l; pixels_even_def k (put_at i p l); pixels_even_def k l; pixels_even_def k []; if i <= 0Z then () else match l with [] -> () | _ :: r -> even_put k (i - 1Z) p r
let rec (even_arranged @ total) (k : t) (places : t list) (l : pixel list) : {u : unit | pixels_even k (arranged places l) === pixels_even k l} =
  arranged_def places l; pixels_even_def k l; match l with [] -> () | p :: r -> (match places with [] -> () | i :: later_ -> even_arranged k later_ r; even_put k i p (arranged later_ r))
