(* The means by the sorted list are those over all pairs and all threes, and the list has no curve exactly when all are equal or all but one. *)
open Bigint
open Asked_spec
open Curve_of_spec
open Plain_range
open Plain_curve
open Plain_month

let rec (counted @ total) (k : t) (l : ('a : immutable_data) list) : {u : unit | many_from k l = k + amount_of l && 0Z <= amount_of l} = many_from_def k l; amount_of_def l; match l with [] -> () | _ :: r -> counted (k + 1Z) r
let (many_is @ total) (l : ('a : immutable_data) list) : {u : unit | many l = amount_of l && 0Z <= amount_of l} = many_def l; counted 0Z l

(* {1 Sorting changes no sum over pairs or threes} *)

let (far_apart @ total) (x : t) (y : t) : {u : unit | between x y = (if x < y then y - x else x - y) && between x y = between y x && 0Z <= between x y} = between_def x y; between_def y x; larger_def x y; smaller_def x y; larger_def y x; smaller_def y x
(* What a three is, by its order. *)
let (bent_is @ total) (x : t) (y : t) (z : t) : {u : unit | bend x y z = x + y + z - 3Z * (if x < y then (if y < z then y else if x < z then z else x) else if x < z then x else if y < z then z else y)} =
  bend_def x y z; larger_def y z; smaller_def y z; larger_def x (larger y z); smaller_def x (smaller y z)
let (bend_turns @ total) (x : t) (y : t) (z : t) : {u : unit | bend x y z = bend y x z && bend x y z = bend x z y} = bent_is x y z; bent_is y x z; bent_is x z y
let rec (put_amount @ total) (x : t) (l : t list) : {u : unit | amount_of (put_in x l) = amount_of l + 1Z && sum_all (put_in x l) = x + sum_all l} =
  put_in_def x l; amount_of_def l; amount_of_def (put_in x l); sum_all_def l; sum_all_def (put_in x l); amount_of_def (x :: l); sum_all_def (x :: l); amount_of_def []; sum_all_def [];
  match l with [] -> () | y :: r -> if x <= y then () else put_amount x r
let rec (put_like @ total) (v : t) (x : t) (l : t list) : {u : unit | like v (put_in x l) = like v l + (if x = v then 1Z else 0Z)} =
  put_in_def x l; like_def v l; like_def v (put_in x l); like_def v (x :: l); like_def v []; match l with [] -> () | y :: r -> if x <= y then () else put_like v x r
let rec (put_pairs_with @ total) (y : t) (x : t) (l : t list) : {u : unit | pairs_with y (put_in x l) = between y x + pairs_with y l} =
  put_in_def x l; pairs_with_def y l; pairs_with_def y (put_in x l); pairs_with_def y (x :: l); pairs_with_def y []; match l with [] -> () | z :: r -> if x <= z then () else put_pairs_with y x r
let rec (put_pairs @ total) (x : t) (l : t list) : {u : unit | pairs (put_in x l) = pairs_with x l + pairs l} =
  put_in_def x l; pairs_def l; pairs_def (put_in x l); pairs_def (x :: l); pairs_def []; pairs_with_def x l; match l with [] -> () | y :: r -> if x <= y then () else begin put_pairs x r; put_pairs_with y x r; far_apart x y end
let rec (put_threes_with @ total) (y : t) (z : t) (x : t) (l : t list) : {u : unit | threes_with y z (put_in x l) = bend y z x + threes_with y z l} =
  put_in_def x l; threes_with_def y z l; threes_with_def y z (put_in x l); threes_with_def y z (x :: l); threes_with_def y z []; match l with [] -> () | w :: r -> if x <= w then () else put_threes_with y z x r
let rec (with_turns @ total) (x : t) (y : t) (l : t list) : {u : unit | threes_with x y l = threes_with y x l} = threes_with_def x y l; threes_with_def y x l; match l with [] -> () | z :: r -> bend_turns x y z; with_turns x y r
let rec (put_threes_from @ total) (y : t) (x : t) (l : t list) : {u : unit | threes_from y (put_in x l) = threes_with y x l + threes_from y l} =
  put_in_def x l; threes_from_def y l; threes_from_def y (put_in x l); threes_from_def y (x :: l); threes_from_def y []; threes_with_def y x l;
  match l with [] -> () | z :: r -> if x <= z then () else begin put_threes_from y x r; put_threes_with y z x r; bend_turns y z x end
let rec (put_threes @ total) (x : t) (l : t list) : {u : unit | threes (put_in x l) = threes_from x l + threes l} =
  put_in_def x l; threes_def l; threes_def (put_in x l); threes_def (x :: l); threes_def []; threes_from_def x l;
  match l with [] -> () | y :: r -> if x <= y then () else begin put_threes x r; put_threes_from y x r; with_turns y x r end
let rec (same_threes @ total) (x : t) (y : t) (l : t list) : {u : unit | threes_with x y (sorted l) = threes_with x y l} =
  sorted_def l; threes_with_def x y l; threes_with_def x y []; match l with [] -> () | z :: r -> same_threes x y r; put_threes_with x y z (sorted r)
let rec (same_from @ total) (x : t) (l : t list) : {u : unit | threes_from x (sorted l) = threes_from x l} =
  sorted_def l; threes_from_def x l; threes_from_def x []; match l with [] -> () | y :: r -> same_from x r; put_threes_from x y (sorted r); same_threes x y r
let rec (same_with @ total) (x : t) (l : t list) : {u : unit | pairs_with x (sorted l) = pairs_with x l} =
  sorted_def l; pairs_with_def x l; pairs_with_def x []; match l with [] -> () | y :: r -> same_with x r; put_pairs_with x y (sorted r)
let rec (sorting_keeps @ total) (l : t list) : {u : unit | let s = sorted l in amount_of s = amount_of l && sum_all s = sum_all l && pairs s = pairs l && threes s = threes l} =
  sorted_def l; amount_of_def l; sum_all_def l; pairs_def l; threes_def l;
  match l with [] -> () | x :: r -> sorting_keeps r; let s = sorted r in put_amount x s; put_pairs x s; put_threes x s; same_with x r; same_from x r
let rec (sorted_like @ total) (v : t) (l : t list) : {u : unit | like v (sorted l) = like v l} = sorted_def l; like_def v l; match l with [] -> () | x :: r -> sorted_like v r; put_like v x (sorted r)

(* {1 The sorted list} *)

let rec (put_rises @ total) (x : t) (l : {l : t list | rises l}) : {u : unit | rises (put_in x l) && (match put_in x l with [] -> false | y :: _ -> y = x || (match l with [] -> false | z :: _ -> z = y))} =
  put_in_def x l; rises_def l; rises_def (put_in x l); rises_def (x :: l); rises_def []; match l with [] -> () | y :: r -> if x <= y then () else put_rises x r
let rec (sorted_rises @ total) (l : t list) : {u : unit | rises (sorted l)} = sorted_def l; rises_def []; match l with [] -> () | x :: r -> sorted_rises r; put_rises x (sorted r)

let rec (total_is @ total) (l : t list) : {u : unit | total l = sum_all l} = total_def l; sum_all_def l; match l with [] -> () | _ :: r -> total_is r
let rec (place_moves @ total) (i : t) (l : t list) : {u : unit | by_place (i + 1Z) l = by_place i l + total l} = by_place_def i l; by_place_def (i + 1Z) l; total_def l; match l with [] -> () | _ :: r -> place_moves (i + 1Z) r
let rec (places_move @ total) (i : t) (l : t list) : {u : unit | by_places (i + 1Z) l = by_places i l + 2Z * by_place i l} =
  by_places_def i l; by_places_def (i + 1Z) l; by_place_def i l;
  match l with [] -> () | x :: r -> places_move (i + 1Z) r; let _ : {u : unit | (i + 1Z) * i * x = i * (i - 1Z) * x + 2Z * (i * x)} = () in ()
(* The smaller of each pair. *)
let[@def] rec lesser_with (x : t) (l : t list) : t = match l with [] -> 0Z | y :: r -> smaller x y + lesser_with x r
let[@def] rec lesser (l : t list) : t = match l with [] -> 0Z | x :: r -> lesser_with x r + lesser r
(* All of a rising list are at least its first. *)
let rec (first_least @ total) (x : t) (l : {l : t list | rises l && (match l with [] -> true | y :: _ -> x <= y)}) :
    {u : unit | pairs_with x l = total l - amount_of l * x && lesser_with x l = amount_of l * x} =
  rises_def l; pairs_with_def x l; lesser_with_def x l; total_def l; amount_of_def l; match l with [] -> () | y :: r -> far_apart x y; smaller_def x y; first_least x r
(* [pairs] and [lesser] of a rising list by the places. *)
let rec (pairs_by_place @ total) (l : {l : t list | rises l}) :
    {u : unit | pairs l = apart_of (amount_of l) l && lesser l = (amount_of l - 1Z) * total l - by_place 0Z l} =
  let m = amount_of l in rises_def l; pairs_def l; lesser_def l; total_def l; amount_of_def l; apart_of_def m l; by_place_def 0Z l;
  match l with
  | [] -> ()
  | x :: r ->
    let n = amount_of r in pairs_by_place r; first_least x r; place_moves 0Z r; apart_of_def n r;
    let _ : {u : unit | (n - 1Z) * total r + total r = n * total r && (m - 1Z) * total l = n * x + n * total r} = () in ()
(* The threes with [x] in front of a list of which none is smaller, by its pairs. *)
let rec (threes_with_least @ total) (x : t) (y : {y : t | x <= y}) (l : {l : t list | rises l && (match l with [] -> true | z :: _ -> y <= z)}) :
    {u : unit | threes_with x y l = total l - 2Z * (amount_of l * y) + amount_of l * x} =
  rises_def l; threes_with_def x y l; total_def l; amount_of_def l; match l with [] -> () | z :: r -> bent_is x y z; threes_with_least x y r
let rec (threes_from_least @ total) (x : t) (l : {l : t list | rises l && (match l with [] -> true | y :: _ -> x <= y)}) :
    {u : unit | 2Z * threes_from x l = 2Z * pairs l - 2Z * lesser l + amount_of l * (amount_of l - 1Z) * x} =
  rises_def l; threes_from_def x l; pairs_def l; lesser_def l; amount_of_def l;
  match l with
  | [] -> ()
  | y :: r ->
    first_least y r; threes_with_least x y r; threes_from_least x r;
    let _ : {u : unit | let n = amount_of r in (n + 1Z) * n * x = n * (n - 1Z) * x + 2Z * (n * x)} = () in ()
let rec (threes_by_place @ total) (l : {l : t list | rises l}) : {u : unit | 2Z * threes l = bent_of (amount_of l) l} =
  let m = amount_of l in rises_def l; threes_def l; amount_of_def l; bent_of_def m l; by_place_def 0Z l; by_places_def 0Z l; total_def l;
  match l with
  | [] -> ()
  | x :: r ->
    let n = amount_of r in threes_by_place r; threes_from_least x r; pairs_by_place r; apart_of_def n r; bent_of_def n r; place_moves 0Z r; places_move 0Z r;
    let _ : {u : unit | let b0 = total r in let b1 = by_place 0Z r in 6Z * (n - 1Z) * (b1 + b0) = 6Z * (n - 2Z) * b1 + 6Z * b1 + 6Z * (n - 1Z) * b0} = () in
    let _ : {u : unit | let b0 = total r in n * (n - 1Z) * (x + b0) = n * (n - 1Z) * x + (n - 1Z) * (n - 2Z) * b0 + 2Z * ((n - 1Z) * b0)} = () in ()

(* The second way of the rule, for any rising list with the same sums in it. *)
let rec (places_are @ total) (i : t) (l : t list) : {u : unit | by_place i l = place_sum i l && by_places i l = places_sum i l} = by_place_def i l; by_places_def i l; place_sum_def i l; places_sum_def i l; match l with [] -> () | _ :: r -> places_are (i + 1Z) r
let (by_the_list @ total) (l : {l : t list | rises l}) :
    {u : unit | let m = amount_of l in pairs l = 2Z * place_sum 0Z l - (m - 1Z) * sum_all l && 2Z * threes l = 6Z * places_sum 0Z l - 6Z * (m - 2Z) * place_sum 0Z l + (m - 1Z) * (m - 2Z) * sum_all l} =
  places_are 0Z l; total_is l; pairs_by_place l; threes_by_place l; apart_of_def (amount_of l) l; bent_of_def (amount_of l) l

(* {1 All equal} *)

let rec (like_most @ total) (x : t) (l : t list) : {u : unit | 0Z <= like x l && like x l <= amount_of l} = like_def x l; amount_of_def l; match l with [] -> () | _ :: r -> like_most x r
let rec (none_apart @ total) (x : t) (l : t list) : {u : unit | 0Z <= pairs_with x l && (pairs_with x l = 0Z) === (like x l = amount_of l)} =
  pairs_with_def x l; like_def x l; amount_of_def l; match l with [] -> () | y :: r -> far_apart x y; like_most x r; none_apart x r
let rec (equal_ones @ total) (x : t) (l : {l : t list | like x l = amount_of l}) : {u : unit | pairs l = 0Z} =
  pairs_def l; like_def x l; amount_of_def l; match l with [] -> () | y :: r -> like_most x r; equal_ones x r; none_apart y r
let rec (pairs_up @ total) (l : t list) : {u : unit | 0Z <= pairs l && (pairs l = 0Z) === all_equal l} =
  pairs_def l; all_equal_def l; amount_of_def l;
  match l with [] -> () | x :: r -> like_def x l; pairs_up r; none_apart x r; if like x r = amount_of r then equal_ones x r else ()

(* {1 All but one equal}  For m sums the size of 2 threes is at most (m - 2) pairs. *)

(* The smaller ones of all pairs of a rising list are at least [x] when its first is, and are all [x] only when the first is. *)
let rec (lesser_up @ total) (x : t) (l : {l : t list | rises l && (match l with [] -> true | y :: _ -> x <= y)}) :
    {u : unit | let m = amount_of l in m * (m - 1Z) * x <= 2Z * lesser l && (2Z * lesser l <> m * (m - 1Z) * x || m <= 1Z || (match l with [] -> true | y :: _ -> y = x))} =
  rises_def l; lesser_def l; amount_of_def l;
  match l with
  | [] -> ()
  | y :: r ->
    first_least y r; lesser_up x r; many_is r; (match r with [] -> amount_of_def r | _ :: q -> amount_of_def r; many_is q);
    let _ : {u : unit | let n = amount_of r in (n + 1Z) * n * x = n * (n - 1Z) * x + 2Z * (n * x)} = () in let _ : {u : unit | let n = amount_of r in n * x <= n * y && (n = 0Z || y = x || n * x < n * y)} = () in ()
let rec (least_bent @ total) (l : {l : t list | rises l}) :
    {u : unit | let m = amount_of l in 2Z * threes l <= (m - 2Z) * pairs l && (2Z * threes l <> (m - 2Z) * pairs l || m <= 1Z || (match l with [] -> true | x :: _ -> m - 1Z <= like x l))} =
  rises_def l; threes_def l; pairs_def l; amount_of_def l;
  match l with
  | [] -> ()
  | x :: r ->
    let n = amount_of r in least_bent r; threes_from_least x r; first_least x r; pairs_by_place r; apart_of_def n r; lesser_up x r; like_def x l; like_most x r; many_is r;
    (match r with [] -> amount_of_def r; pairs_def r; threes_def r; lesser_def r; total_def r | _ :: q -> amount_of_def r; many_is q);
    let _ : {u : unit | (n - 1Z) * (pairs_with x r + pairs r) = (n - 2Z) * pairs r + pairs r + (n - 1Z) * total r - n * (n - 1Z) * x} = () in ()
let rec (most_bent @ total) (l : {l : t list | rises l}) :
    {u : unit | let m = amount_of l in 0Z - (m - 2Z) * pairs l <= 2Z * threes l && (2Z * threes l <> 0Z - (m - 2Z) * pairs l || m <= 1Z || (match l with x :: y :: _ -> m - 1Z <= like y l | _ -> true))} =
  rises_def l; threes_def l; pairs_def l; amount_of_def l;
  match l with
  | [] -> ()
  | x :: r ->
    let n = amount_of r in most_bent r; threes_from_least x r; first_least x r; pairs_by_place r; apart_of_def n r; many_is r; pairs_up r; all_equal_def r;
    (match r with [] -> amount_of_def r; pairs_def r; threes_def r; lesser_def r; total_def r | y :: _ -> like_def y l);
    let _ : {u : unit | (n - 1Z) * (pairs_with x r + pairs r) = (n - 2Z) * pairs r + pairs r + (n - 1Z) * total r - n * (n - 1Z) * x} = () in ()

(* What a list is in which [v] stands everywhere, and in which it stands everywhere but once. *)
let rec (threes_with_equal @ total) (x : t) (v : t) (l : {l : t list | like v l = amount_of l}) : {u : unit | threes_with x v l = amount_of l * (x - v)} =
  like_def v l; amount_of_def l; threes_with_def x v l; match l with [] -> () | y :: r -> like_most v r; bent_is x v v; threes_with_equal x v r
let rec (with_equal @ total) (x : t) (v : t) (l : {l : t list | like v l = amount_of l}) :
    {u : unit | pairs_with x l = amount_of l * between x v && 2Z * threes_from x l = amount_of l * (amount_of l - 1Z) * (x - v) && threes l = 0Z} =
  like_def v l; amount_of_def l; pairs_with_def x l; threes_from_def x l; threes_def l;
  match l with
  | [] -> ()
  | y :: r ->
    like_most v r; with_equal x v r; with_equal v v r; threes_with_equal x v r;
    let _ : {u : unit | let n = amount_of r in (n + 1Z) * n * (x - v) = n * (n - 1Z) * (x - v) + 2Z * (n * (x - v))} = () in ()

let[@def] rec odd_one (v : t) (l : t list) : t = match l with [] -> v | y :: r -> if y = v then odd_one v r else y
let rec (pairs_but_one @ total) (v : t) (l : {l : t list | like v l = amount_of l - 1Z}) :
    {u : unit | let w = odd_one v l in w <> v && pairs_with v l = between w v && threes_with v v l = w - v} =
  like_def v l; amount_of_def l; pairs_with_def v l; threes_with_def v v l; odd_one_def v l;
  match l with [] -> () | y :: r -> like_most v r; bent_is v v y; far_apart v y; if y = v then pairs_but_one v r else begin with_equal v v r; threes_with_equal v v r; far_apart v v end
let (threes_with_same @ total) (y : t) (v : t) (l : {l : t list | like v l = amount_of l}) : {u : unit | threes_with v y l = amount_of l * (y - v)} =
  with_turns v y l; threes_with_equal y v l
let rec (threes_but_one @ total) (v : t) (l : {l : t list | like v l = amount_of l - 1Z}) : {u : unit | threes_from v l = (amount_of l - 1Z) * (odd_one v l - v)} =
  like_def v l; amount_of_def l; threes_from_def v l; odd_one_def v l;
  match l with
  | [] -> ()
  | y :: r -> like_most v r; if y = v then begin threes_but_one v r; pairs_but_one v r end else begin with_equal v v r; threes_with_same y v r end
let rec (but_one @ total) (v : t) (l : {l : t list | like v l = amount_of l - 1Z}) :
    {u : unit | let m = amount_of l in let w = odd_one v l in w <> v && pairs l = (m - 1Z) * between w v && 2Z * threes l = (m - 1Z) * (m - 2Z) * (w - v)} =
  like_def v l; amount_of_def l; pairs_def l; threes_def l; odd_one_def v l;
  match l with
  | [] -> ()
  | y :: r ->
    like_most v r;
    if y = v then begin
      but_one v r; pairs_but_one v r; threes_but_one v r;
      let _ : {u : unit | let n = amount_of r in let g = odd_one v r - v in n * (n - 1Z) * g = (n - 1Z) * (n - 2Z) * g + 2Z * ((n - 1Z) * g)} = () in ()
    end else begin equal_ones v r; with_equal y v r end

(* A value that stands in [l] and [n] times in [all], and back. *)
let rec (stands_there @ total) (v : t) (l : {l : t list | 1Z <= like v l}) (all : t list) (n : {n : t | like v all = n}) : {u : unit | some_stands l all n} =
  like_def v l; some_stands_def l all n; match l with [] -> () | y :: r -> if y = v then () else stands_there v r all n
let rec (who_stands @ total) (l : t list) (all : t list) (n : {n : t | some_stands l all n}) : {v : t | like v all = n} =
  some_stands_def l all n; match l with [] -> 0Z | y :: r -> if like y all = n then y else who_stands r all n

let (pairs_same @ total) (v : t) (l : {l : t list | pairs l <> 0Z}) : {u : unit | like v l <> amount_of l} = if like v l = amount_of l then equal_ones v l else ()

(* What the definition works out on the sorted list are the pairs and the threes, and its reason 4 is that all but one are equal. *)
let (means_are @ total) (l : t list) : {u : unit | let s = sorted l in let m = amount_of l in many l = m && total s = sum_all l && apart_of m s = pairs l && bent_of m s = 2Z * threes l} =
  many_is l; sorting_keeps l; sorted_rises l; total_is (sorted l); pairs_by_place (sorted l); threes_by_place (sorted l)
let (never_beyond @ total) (l : t list) : {u : unit | let m = amount_of l in let b = 2Z * threes l in 0Z - (m - 2Z) * pairs l <= b && b <= (m - 2Z) * pairs l} =
  sorting_keeps l; sorted_rises l; least_bent (sorted l); most_bent (sorted l)
let (ends_are @ total) (l : {l : t list | 3Z <= amount_of l && not (all_equal l)}) :
    {u : unit | let m = amount_of l in let b = 2Z * threes l in all_but_one l === (b = (m - 2Z) * pairs l || b = 0Z - (m - 2Z) * pairs l)} =
  let s = sorted l in let m = amount_of l in let b = 2Z * threes l in
  sorting_keeps l; sorted_rises l; least_bent s; most_bent s; pairs_up l; all_but_one_def l; amount_of_def s; amount_of_def l;
  if some_stands l l (m - 1Z) then begin
    let v = who_stands l l (m - 1Z) in but_one v l; far_apart (odd_one v l) v;
    let _ : {u : unit | let w = odd_one v l in (m - 2Z) * ((m - 1Z) * between w v) = (m - 1Z) * (m - 2Z) * between w v} = () in ()
  end else if b = (m - 2Z) * pairs l then begin
    match s with [] -> () | v :: _ -> sorted_like v l; like_most v l; pairs_same v l; stands_there v l l (m - 1Z)
  end else if b = 0Z - (m - 2Z) * pairs l then begin
    match s with _ :: v :: _ -> sorted_like v l; like_most v l; pairs_same v l; stands_there v l l (m - 1Z) | _ :: r -> amount_of_def r | [] -> ()
  end else ()

let (one_rising @ total) (l : t list) (v : t) : {u : unit | let s = sorted l in rises s && like v s = like v l && amount_of s = amount_of l && sum_all s = sum_all l && pairs s = pairs l && threes s = threes l} =
  sorted_rises l; sorted_like v l; sorting_keeps l

(* {1 Sizes} *)

let[@def] rec all_within (b : t) (l : t list) : bool = match l with [] -> true | x :: r -> 0Z - b <= x && x <= b && all_within b r
let rec (pairs_with_within @ total) (b : t) (x : {x : t | 0Z - b <= x && x <= b}) (l : {l : t list | all_within b l}) : {u : unit | pairs_with x l <= 2Z * (amount_of l * b)} =
  all_within_def b l; pairs_with_def x l; amount_of_def l; match l with [] -> () | y :: r -> far_apart x y; pairs_with_within b x r
let rec (means_within @ total) (b : {b : t | 0Z <= b}) (l : {l : t list | all_within b l}) :
    {u : unit | let m = amount_of l in pairs l <= m * (m - 1Z) * b && 0Z - m * b <= sum_all l && sum_all l <= m * b} =
  all_within_def b l; pairs_def l; amount_of_def l; sum_all_def l;
  match l with
  | [] -> ()
  | x :: r -> means_within b r; pairs_with_within b x r; let _ : {u : unit | let n = amount_of r in (n + 1Z) * n * b = n * (n - 1Z) * b + 2Z * (n * b)} = () in ()
