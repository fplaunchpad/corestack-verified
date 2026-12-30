(* What touch_check.ml finds of the corners of a part. *)
open Bigint
open Edge_spec
open Touch_check

let rec (zipped_kept @ total) (t_ : bool) (x : entry) (k : entry list) (l : entry list) : {u : unit | times_in x (zipped t_ k l) = times_in x k + times_in x l} =
  zipped_def t_ k l; times_in_def x k; times_in_def x l; times_in_def x (zipped t_ k l);
  match k with [] -> () | a :: k_later -> (match l with [] -> () | b :: l_later -> entries_def k; entries_def l; entries_up k_later; entries_up l_later; if goes_before t_ b a then zipped_kept t_ x k l_later else zipped_kept t_ x k_later l)
[@@decreases entries k + entries l]
let rec (by_two_zipped @ total) (t_ : bool) (x : entry) (l : entry list list) : {u : unit | times_in_all x (zipped_by_two t_ l) = times_in_all x l} =
  zipped_by_two_def t_ l; times_in_all_def x l; times_in_all_def x (zipped_by_two t_ l); match l with [] -> () | k :: later -> times_in_all_def x later; (match later with [] -> () | m :: rest -> zipped_kept t_ x k m; by_two_zipped t_ x rest)
let rec (all_zipped_kept @ total) (t_ : bool) (x : entry) (l : entry list list) : {u : unit | times_in x (all_zipped t_ l) = times_in_all x l} =
  all_zipped_def t_ l; times_in_all_def x l; times_in_def x (all_zipped t_ l); match l with [] -> () | k :: later -> all_zipped_kept t_ x later; zipped_kept t_ x k (all_zipped t_ later)
let rec (zipped_in_kept @ total) (t_ : bool) (x : entry) (rounds : t) (l : entry list list) : {u : unit | times_in x (zipped_in t_ rounds l) = times_in_all x l} =
  zipped_in_def t_ rounds l; if 0Z < rounds then (by_two_zipped t_ x l; zipped_in_kept t_ x (rounds - 1Z) (zipped_by_two t_ l)) else all_zipped_kept t_ x l
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (singles_kept @ total) (x : entry) (l : entry list) : {u : unit | times_in_all x (singles l) = times_in x l} =
  singles_def l; times_in_def x l; times_in_all_def x (singles l); match l with [] -> () | a :: later -> let e : entry list = [] in times_in_def x [ a ]; times_in_def x e; singles_kept x later
let (order_kept @ total) (t_ : bool) (x : entry) (l : entry list) : {u : unit | times_in x (put_in_order t_ l) = times_in x l} = put_in_order_def t_ l; singles_kept x l; zipped_in_kept t_ x 32Z (singles l)

(* An entry stands once: a ring passes no corner twice, however its numbers are written. *)
let (one_visit @ total) (l : {l : entry list | few_touch l}) (x : {x : entry | 0Z < times_in x l}) (y : {y : entry | 0Z < times_in y l && x.turn = y.turn && one_spot x.spot y.spot}) : {u : unit | x === y && times_in x l = 1Z} =
  few_touch_def l; let k = put_in_order false l in order_kept false x l; order_kept false y l; each_once false k x; entry_same x y; if same_entry x y then () else (one_first false k x y; goes_before_def false x y; goes_before_def false y x; one_spot_def x.spot y.spot; one_spot_def y.spot x.spot)
(* Two corners [x] and [y] of one ring, each also in a ring before it, are one corner. *)
let (one_touch @ total) (l : {l : entry list | few_touch l}) (x : {x : entry | 0Z < times_in x l}) (y : {y : entry | 0Z < times_in y l && x.turn = y.turn})
    (u : {u : entry | 0Z < times_in u l && u.turn < x.turn && one_spot u.spot x.spot}) (v : {v : entry | 0Z < times_in v l && v.turn < y.turn && one_spot v.spot y.spot}) : {u_ : unit | x === y} =
  few_touch_def l; let k = put_in_order false l in order_kept false x l; order_kept false y l; order_kept false u l; order_kept false v l; again_found k u x; again_found k v y;
  let m = met_again k in let n = put_in_order true m in order_kept true x m; order_kept true y m; entry_same x y; if same_entry x y then () else (one_first true n x y; goes_before_def true x y; goes_before_def true y x)
