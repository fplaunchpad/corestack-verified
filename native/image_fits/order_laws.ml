(* Fractions in order: [before] is one order of all fractions with a lower number above 0, so a list in order is the same for each order in which its fractions
   come, and number j of it is known by how many stand before and behind it. *)
open Bigint
open Frac_spec

let[@def] is_up (x : frac) : bool = 0Z < x.low
let[@def] rec all_up (l : frac list) : bool = match l with [] -> true | v :: r -> is_up v && all_up r
(* [x] is not behind [y]. *)
let[@def] upto (x : frac) (y : frac) : bool = not (before y x)
let (same_top @ total) (x : t) (y : t) (d : {d : t | 0Z < d && x * d = y * d}) : {u : unit | x = y} = if x < y then (let _ : {u : unit | y * d = x * d + (y - x) * d && 0Z < (y - x) * d} = () in ()) else if y < x then (let _ : {u : unit | x * d = y * d + (x - y) * d && 0Z < (x - y) * d} = () in ()) else ()
let (one_first @ total) (x : {x : frac | is_up x}) (y : {y : frac | is_up y}) : {u : unit | (upto x y || upto y x) && (not (upto x y && upto y x) || x === y) && upto x x} =
  is_up_def x; is_up_def y; upto_def x y; upto_def y x; upto_def x x; before_def x y; before_def y x; before_def x x; if upto x y && upto y x then same_top x.top y.top x.low else ()
let (sign_kept @ total) (v : t) (d : {d : t | 0Z < d}) : {u : unit | (v < 0Z) === (v * d < 0Z) && (v = 0Z) === (v * d = 0Z)} = if v < 0Z then (let _ : {u : unit | 0Z < (0Z - v) * d && (0Z - v) * d = 0Z - v * d} = () in ()) else if v = 0Z then () else (let _ : {u : unit | 0Z < v * d} = () in ())
let (three @ total) (a : t) (b : t) (c : t) (d : t) (e : t) (f : t) : {u : unit | (a * f - e * b) * d = (a * d - c * b) * f + (c * f - e * d) * b} = ()
let (in_a_row @ total) (x : {x : frac | is_up x}) (y : {y : frac | is_up y && upto x y}) (z : {z : frac | is_up z && upto y z}) : {u : unit | upto x z} =
  is_up_def x; is_up_def y; is_up_def z; upto_def x y; upto_def y z; upto_def x z; before_def y x; before_def z y; before_def z x;
  let p = x.top * y.low - y.top * x.low in let q = y.top * z.low - z.top * y.low in let r = x.top * z.low - z.top * x.low in
  three x.top x.low y.top y.low z.top z.low; sign_kept p z.low; sign_kept q x.low; sign_kept r y.low

(* {1 Lists} *)

let[@def] rec from_on (v : frac) (l : frac list) : bool = match l with [] -> true | w :: r -> upto v w && from_on v r
let[@def] rec rising (l : frac list) : bool = match l with [] -> true | v :: r -> from_on v r && rising r
let rec (many_up @ total) (l : frac list) : {u : unit | 0Z <= many l && (many l = 0Z) === (l === [])} = many_def l; match l with [] -> () | _ :: r -> many_up r
let rec (lower_from @ total) (v : {v : frac | is_up v}) (w : {w : frac | is_up w && upto v w}) (l : {l : frac list | all_up l && from_on w l}) : {u : unit | from_on v l} =
  from_on_def w l; from_on_def v l; all_up_def l; match l with [] -> () | x :: r -> in_a_row v w x; lower_from v w r
let rec (put_from @ total) (x : frac) (v : {v : frac | upto x v}) (l : {l : frac list | from_on x l}) : {u : unit | from_on x (put_in v l)} =
  put_in_def v l; from_on_def x l; from_on_def x (put_in v l); from_on_def x []; match l with [] -> () | _ :: r -> put_from x v r
let rec (put_up @ total) (v : {v : frac | is_up v}) (l : {l : frac list | all_up l}) : {u : unit | all_up (put_in v l) && many (put_in v l) = 1Z + many l} =
  put_in_def v l; all_up_def l; all_up_def (put_in v l); all_up_def []; many_def l; many_def (put_in v l); many_def []; match l with [] -> () | _ :: r -> put_up v r; all_up_def (v :: l); many_def (v :: l)
let rec (put_rises @ total) (v : {v : frac | is_up v}) (l : {l : frac list | all_up l && rising l}) : {u : unit | rising (put_in v l)} =
  put_in_def v l; rising_def l; rising_def (put_in v l); all_up_def l; from_on_def v []; from_on_def v l; rising_def [];
  match l with [] -> () | w :: r -> one_first v w; upto_def v w; upto_def w v; if before w v then begin put_rises v r; put_from w v r end else begin lower_from v w r end
let rec (order_told @ total) (l : {l : frac list | all_up l}) : {u : unit | rising (in_order l) && all_up (in_order l) && many (in_order l) = many l} =
  in_order_def l; all_up_def l; many_def l; match l with [] -> rising_def [] | v :: r -> order_told r; put_rises v (in_order r); put_up v (in_order r)
(* Two fractions can be put in in either order. *)
let rec (put_swap @ total) (v : {v : frac | is_up v}) (w : {w : frac | is_up w}) (l : {l : frac list | all_up l}) : {u : unit | put_in v (put_in w l) === put_in w (put_in v l)} =
  put_in_def v l; put_in_def w l; put_in_def v []; put_in_def w []; put_in_def v [ w ]; put_in_def w [ v ]; one_first v w; upto_def v w; upto_def w v; all_up_def l;
  match l with
  | [] -> ()
  | x :: r ->
    put_swap v w r; put_in_def v (w :: l); put_in_def w (v :: l); put_in_def v (x :: put_in w r); put_in_def w (x :: put_in v r); upto_def x v; upto_def x w; upto_def v x; upto_def w x; one_first v x; one_first w x;
    if before x v && not (before x w) then in_a_row w x v else if before x w && not (before x v) then in_a_row v x w else ()

(* {1 Ranks} *)

let[@def] rec before_many (y : frac) (l : frac list) : t = match l with [] -> 0Z | v :: r -> (if before v y then 1Z else 0Z) + before_many y r
let[@def] rec behind_many (y : frac) (l : frac list) : t = match l with [] -> 0Z | v :: r -> (if before y v then 1Z else 0Z) + behind_many y r
let[@def] rec holds (y : frac) (l : frac list) : bool = match l with [] -> false | v :: r -> (v.top = y.top && v.low = y.low) || holds y r
let[@def] ranked (l : frac list) (j : t) (y : frac) : bool = before_many y l < j && behind_many y l <= many l - j
let rec (counts_up @ total) (y : frac) (l : frac list) : {u : unit | 0Z <= before_many y l && 0Z <= behind_many y l} = before_many_def y l; behind_many_def y l; match l with [] -> () | _ :: r -> counts_up y r
let rec (put_counts @ total) (v : frac) (l : frac list) (y : frac) : {u : unit | let r = put_in v l in before_many y r = before_many y (v :: l) && behind_many y r = behind_many y (v :: l)} =
  let r = put_in v l in put_in_def v l; before_many_def y l; before_many_def y r; before_many_def y (v :: l); behind_many_def y l; behind_many_def y r; behind_many_def y (v :: l);
  match l with [] -> () | _ :: s -> put_counts v s y; before_many_def y (v :: s); behind_many_def y (v :: s)
let rec (order_counts @ total) (l : frac list) (y : frac) : {u : unit | let r = in_order l in before_many y r = before_many y l && behind_many y r = behind_many y l} =
  in_order_def l; before_many_def y l; behind_many_def y l; match l with [] -> () | v :: r -> let s = in_order r in order_counts r y; put_counts v s y; before_many_def y (v :: s); behind_many_def y (v :: s)
let rec (put_holds @ total) (v : frac) (l : frac list) (y : frac) : {u : unit | holds y (put_in v l) === (v === y || holds y l)} =
  put_in_def v l; holds_def y l; holds_def y (put_in v l); holds_def y (v :: l); holds_def y []; match l with [] -> () | _ :: r -> put_holds v r y
let rec (order_holds @ total) (l : frac list) (y : frac) : {u : unit | holds y (in_order l) === holds y l} = in_order_def l; holds_def y l; match l with [] -> () | v :: r -> order_holds r y; put_holds v (in_order r) y
let rec (none_before @ total) (y : {y : frac | is_up y}) (l : {l : frac list | from_on y l}) : {u : unit | before_many y l = 0Z} = from_on_def y l; before_many_def y l; match l with [] -> () | v :: r -> upto_def y v; none_before y r
let rec (not_more @ total) (y : frac) (l : frac list) : {u : unit | behind_many y l <= many l} = behind_many_def y l; many_def l; match l with [] -> () | _ :: r -> not_more y r
let rec (behind_first @ total) (v : frac) (l : {l : frac list | from_on v l}) (j : {j : t | 1Z <= j && j <= many l}) : {u : unit | upto v (number l j) && holds (number l j) l} =
  from_on_def v l; number_def l j; many_def l; holds_def (number l j) l; match l with [] -> () | _ :: r -> if j <= 1Z then () else behind_first v r (j - 1Z)
let rec (number_ranked @ total) (l : {l : frac list | rising l && all_up l}) (j : {j : t | 1Z <= j && j <= many l}) : {u : unit | ranked l j (number l j) && holds (number l j) l && is_up (number l j)} =
  let y = number l j in ranked_def l j y; rising_def l; all_up_def l; number_def l j; many_def l; before_many_def y l; behind_many_def y l; holds_def y l;
  match l with
  | [] -> ()
  | v :: r -> if j <= 1Z then begin none_before y r; not_more y r; one_first y y; upto_def y y end else begin number_ranked r (j - 1Z); ranked_def r (j - 1Z) y; behind_first v r (j - 1Z); upto_def v y end
let rec (across @ total) (x : {x : frac | is_up x}) (y : {y : frac | is_up y && before x y}) (l : {l : frac list | all_up l}) : {u : unit | many l <= before_many y l + behind_many x l} =
  many_def l; before_many_def y l; behind_many_def x l; all_up_def l; match l with [] -> () | v :: r -> across x y r; if not (before v y) && not (before x v) then begin upto_def y v; upto_def v x; in_a_row y v x; upto_def y x end else ()
let (one_ranked @ total) (l : {l : frac list | all_up l}) (j : t) (x : {x : frac | is_up x && ranked l j x}) (y : {y : frac | is_up y && ranked l j y}) : {u : unit | x === y} =
  ranked_def l j x; ranked_def l j y; one_first x y; upto_def x y; upto_def y x; if before x y then across x y l else if before y x then across y x l else ()
(* The place in order, without the order. *)
let (place_is_rank @ total) (l : {l : frac list | all_up l}) (j : {j : t | 1Z <= j && j <= many l}) : {u : unit | let y = number (in_order l) j in ranked l j y && holds y l && is_up y} =
  let s = in_order l in let y = number s j in order_told l; number_ranked s j; order_counts l y; order_holds l y; ranked_def s j y; ranked_def l j y
