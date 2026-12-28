(* The code for percentiles. Some numbers of a list in growing order are found without the whole order: the list is split at the middle of the range
   of its values, and each half has only those places that lie in it. *)
open Number_spec
open Pixel_spec

(* {1 Places}  How many values of [l] are below [v], or with [too] at most [v]. A value has place [k] when at most [k] are below it and more than [k]
   are at most as large. *)

let[@def] rec under (l : int list) (v : int) (too : bool) : Bigint.t = match l with [] -> 0Z | w :: later -> Bigint.add (if w < v || (too && w = v) then 1Z else 0Z) (under later v too)
let[@def] rec size (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (size later)
let[@def] at_place (l : int list) (k : Bigint.t) (v : int) : bool = Bigint.( <= ) (under l v false) k && Bigint.( < ) k (under l v true)
let[@def] rec within (l : int list) (low : int) (high : int) : bool = match l with [] -> true | v :: later -> low <= v && v <= high && within later low high

let rec (size_above @ total) (l : int list) : {u : unit | Bigint.( <= ) 0Z (size l)} = size_def l; match l with [] -> () | _ :: later -> size_above later
let rec (under_range @ total) (l : int list) (v : int) (too : bool) : {u : unit | Bigint.( <= ) 0Z (under l v too) && Bigint.( <= ) (under l v too) (size l)} =
  under_def l v too; size_def l; match l with [] -> () | _ :: later -> under_range later v too
let rec (under_grows @ total) (l : int list) (v : int) (w : {w : int | v < w}) : {u : unit | Bigint.( <= ) (under l v true) (under l w false)} =
  under_def l v true; under_def l w false; match l with [] -> () | _ :: later -> under_grows later v w
(* A place has one value. *)
let (one_value @ total) (l : int list) (k : Bigint.t) (v : {v : int | at_place l k v}) (w : {w : int | at_place l k w}) : {u : unit | v = w} =
  at_place_def l k v; at_place_def l k w; if v < w then under_grows l v w else if w < v then under_grows l w v else ()

(* {1 The order of the definition} *)

let[@def] rec grows (l : int list) : bool = match l with [] -> true | v :: later -> (match later with [] -> true | w :: _ -> v <= w) && grows later
let rec (put_told @ total) (v : int) (l : {l : int list | grows l}) : {u : unit | let r = put_in v l in grows r && size r = Bigint.add 1Z (size l) && (match r, l with w :: _, x :: _ -> w = v || w = x | [ w ], [] -> w = v | _ -> false)} =
  put_in_def v l; grows_def l; size_def l; size_def (put_in v l); grows_def (put_in v l);
  match l with [] -> grows_def []; size_def [] | w :: later -> if v <= w then () else begin put_told v later; put_in_def v later end
let rec (put_under @ total) (v : int) (l : int list) (x : int) (too : bool) : {u : unit | under (put_in v l) x too = under (v :: l) x too} =
  put_in_def v l; under_def (v :: l) x too; under_def l x too; under_def (put_in v l) x too; match l with [] -> () | w :: later -> if v <= w then () else begin put_under v later x too; under_def (v :: later) x too end
let rec (order_told @ total) (l : int list) : {u : unit | grows (in_order l) && size (in_order l) = size l} =
  in_order_def l; size_def l; match l with [] -> grows_def [] | v :: later -> order_told later; put_told v (in_order later)
let rec (order_under @ total) (l : int list) (x : int) (too : bool) : {u : unit | under (in_order l) x too = under l x too} =
  in_order_def l; under_def l x too; match l with [] -> () | v :: later -> order_under later x too; put_under v (in_order later) x too; under_def (v :: in_order later) x too

(* No value is below the first. *)
let rec (item_above @ total) (l : {l : int list | grows l}) (k : {k : Bigint.t | Bigint.( < ) k (size l)}) : {u : unit | match l with [] -> true | v :: _ -> v <= item l k} =
  grows_def l; item_def l k; size_def l; match l with [] -> () | _ :: later -> size_def later; if Bigint.( <= ) k 0Z then () else item_above later (Bigint.sub k 1Z)
let rec (first_same @ total) (l : {l : int list | grows l}) (v : {v : int | match l with [] -> true | w :: _ -> v <= w}) : {u : unit | under l v false = 0Z} =
  grows_def l; under_def l v false; match l with [] -> () | _ :: later -> first_same later v
let rec (item_told @ total) (l : {l : int list | grows l}) (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( < ) k (size l)}) : {u : unit | at_place l k (item l k)} =
  let x = item l k in
  grows_def l; item_def l k; size_def l; at_place_def l k x; under_def l x false; under_def l x true;
  match l with
  | [] -> ()
  | v :: later ->
    if Bigint.( <= ) k 0Z then begin first_same later v; under_range later v true end
    else begin let j = Bigint.sub k 1Z in item_told later j; at_place_def later j x; item_above l k end

(* What has place [k] in a list is number [k] of its order. *)
let (item_is @ total) (l : int list) (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( < ) k (size l)}) (v : {v : int | at_place l k v}) : {u : unit | item (in_order l) k = v} =
  let o = in_order l in let x = item o k in
  order_told l; item_told o k; at_place_def o k x; order_under l x false; order_under l x true; at_place_def l k x; one_value l k x v

(* {1 Halves} *)

(* The values up to [mid], and those above it, before [onto]. *)
let[@def] rec low_part (l : int list) (mid : int) (onto : int list) : int list = match l with [] -> onto | v :: later -> low_part later mid (if v <= mid then v :: onto else onto)
let[@def] rec high_part (l : int list) (mid : int) (onto : int list) : int list = match l with [] -> onto | v :: later -> high_part later mid (if v <= mid then onto else v :: onto)
type halves = { low : int list; high : int list; c : int }
let[@def] few (l : int list) : bool = Bigint.( <= ) (size l) 1_000_000_000Z
let rec (split @ total) (l : int list) (mid : int) (low : int list) (high : int list) (c : {c : int | Bigint.of_int c = size low && Bigint.( <= ) (Bigint.add (size low) (size l)) 1_000_000_000Z}) :
    {h : halves | h.low === low_part l mid low && h.high === high_part l mid high && Bigint.of_int h.c = size h.low} =
  ghost_ (low_part_def l mid low; high_part_def l mid high; size_def l);
  match l with
  | [] -> { low; high; c }
  | v :: later -> ghost_ (size_def (v :: low); size_above low; size_above later); if v <= mid then split later mid (v :: low) high (c + 1) else split later mid low (v :: high) c

let rec (parts_under @ total) (l : int list) (mid : int) (a : int list) (b : int list) (x : int) (too : bool) :
    {u : unit | Bigint.add (under (low_part l mid a) x too) (under (high_part l mid b) x too) = Bigint.add (under l x too) (Bigint.add (under a x too) (under b x too))} =
  low_part_def l mid a; high_part_def l mid b; under_def l x too;
  match l with [] -> () | v :: later -> under_def (v :: a) x too; under_def (v :: b) x too; if v <= mid then parts_under later mid (v :: a) b x too else parts_under later mid a (v :: b) x too
let rec (parts_told @ total) (l : int list) (mid : int) (a : int list) (b : int list) (lo : int) (hi : {h : int | lo <= mid && mid < h && within l lo h && within a lo mid && within b (mid + 1) h}) :
    {u : unit | within (low_part l mid a) lo mid && within (high_part l mid b) (mid + 1) hi && Bigint.add (size (low_part l mid a)) (size (high_part l mid b)) = Bigint.add (size l) (Bigint.add (size a) (size b))} =
  low_part_def l mid a; high_part_def l mid b; within_def l lo hi; size_def l;
  match l with [] -> () | v :: later -> within_def (v :: a) lo mid; within_def (v :: b) (mid + 1) hi; size_def (v :: a); size_def (v :: b);
    if v <= mid then parts_told later mid (v :: a) b lo hi else parts_told later mid a (v :: b) lo hi
let rec (all_above @ total) (l : int list) (lo : int) (hi : {h : int | within l lo h}) (x : {x : int | x < lo}) (too : bool) : {u : unit | under l x too = 0Z} =
  within_def l lo hi; under_def l x too; match l with [] -> () | _ :: later -> all_above later lo hi x too
let rec (all_below @ total) (l : int list) (lo : int) (hi : {h : int | within l lo h}) (x : {x : int | hi < x}) (too : bool) : {u : unit | under l x too = size l} =
  within_def l lo hi; under_def l x too; size_def l; match l with [] -> () | _ :: later -> all_below later lo hi x too

(* {1 Several places at once} *)

let[@def] rec asked (ks : int list) (n : Bigint.t) : bool = match ks with [] -> true | k :: later -> 0 <= k && Bigint.( < ) (Bigint.of_int k) n && asked later n
let[@def] rec placed (l : int list) (ks : int list) (vs : int list) : bool = match ks, vs with [], [] -> true | k :: ks, v :: vs -> at_place l (Bigint.of_int k) v && placed l ks vs | _ -> false
(* The places in the lower half, those in the upper half, and what was found there in the order of [ks]. *)
let[@def] rec lows (ks : int list) (c : int) : int list = match ks with [] -> [] | k :: later -> if k < c then k :: lows later c else lows later c
let[@def] rec highs (ks : int list) (c : int) : int list = match ks with [] -> [] | k :: later -> if k < c then highs later c else (k - c) :: highs later c
let[@def] rec weave (ks : int list) (c : int) (a : int list) (b : int list) : int list =
  match ks with
  | [] -> []
  | k :: later -> if k < c then (match a with [] -> [] | v :: a -> v :: weave later c a b) else (match b with [] -> [] | v :: b -> v :: weave later c a b)
let rec (halves_asked @ total) (ks : int list) (c : {c : int | 0 <= c}) (n : {n : Bigint.t | asked ks n}) : {u : unit | asked (lows ks c) (Bigint.of_int c) && asked (highs ks c) (Bigint.sub n (Bigint.of_int c))} =
  asked_def ks n; lows_def ks c; highs_def ks c; asked_def (lows ks c) (Bigint.of_int c); asked_def (highs ks c) (Bigint.sub n (Bigint.of_int c));
  match ks with [] -> () | _ :: later -> halves_asked later c n
let rec (weave_told @ total) (l : int list) (mid : int) (lo : int) (hi : {h : int | lo <= mid && mid < h && within l lo h}) (ks : {ks : int list | asked ks (size l)})
    (c : {c : int | 0 <= c && Bigint.of_int c = size (low_part l mid [])})
    (a : {a : int list | within a lo mid && placed (low_part l mid []) (lows ks c) a}) (b : {b : int list | within b (mid + 1) hi && placed (high_part l mid []) (highs ks c) b}) :
    {u : unit | placed l ks (weave ks c a b) && within (weave ks c a b) lo hi} =
  let p = low_part l mid [] in let q = high_part l mid [] in
  asked_def ks (size l); lows_def ks c; highs_def ks c; weave_def ks c a b; placed_def l ks (weave ks c a b); placed_def p (lows ks c) a; placed_def q (highs ks c) b; within_def a lo mid; within_def b (mid + 1) hi; within_def (weave ks c a b) lo hi;
  within_def [] lo mid; within_def [] (mid + 1) hi; parts_told l mid [] [] lo hi; 
  match ks with
  | [] -> ()
  | k :: later ->
    let one (v : int) (too : bool) : {u : unit | Bigint.add (under p v too) (under q v too) = under l v too} = parts_under l mid [] [] v too; under_def [] v too in
    if k < c then (match a with [] -> () | v :: a -> weave_told l mid lo hi later c a b; one v true; one v false; at_place_def p (Bigint.of_int k) v; at_place_def l (Bigint.of_int k) v; all_above q (mid + 1) hi v true; all_above q (mid + 1) hi v false)
    else (match b with [] -> () | v :: b -> weave_told l mid lo hi later c a b; one v true; one v false; at_place_def q (Bigint.of_int (k - c)) v; at_place_def l (Bigint.of_int k) v; all_below p lo mid v true; all_below p lo mid v false)

let rec (all_same @ total) (l : int list) (v : {v : int | within l v v}) : {u : unit | under l v true = size l && under l v false = 0Z} =
  within_def l v v; under_def l v true; under_def l v false; size_def l; match l with [] -> () | _ :: later -> all_same later v
let rec (same_for_all @ total) (l : int list) (v : {v : int | within l v v}) (ks : {ks : int list | asked ks (size l)}) : {r : int list | placed l ks r && within r v v} =
  ghost_ (asked_def ks (size l)); match ks with
  | [] -> ghost_ (placed_def l [] []; within_def [] v v); []
  | k :: later -> let r = same_for_all l v later in ghost_ (all_same l v; at_place_def l (Bigint.of_int k) v; placed_def l ks (v :: r); within_def (v :: r) v v); v :: r

let rec (pick @ total) (l : {l : int list | few l}) (lo : {v : int | -10_000_000_000_000 <= v}) (hi : {v : int | lo <= v && v <= 10_000_000_000_000 && within l lo v}) (ks : {ks : int list | asked ks (size l)}) :
    {r : int list | placed l ks r && within r lo hi} =
  match ks with
  | [] -> ghost_ (placed_def l [] []; within_def [] lo hi); []
  | _ ->
    if lo = hi then same_for_all l lo ks
    else begin
      let mid = lo + Int.Refined.div (hi - lo) 2 in
      ghost_ (few_def l; size_def []; within_def [] lo mid; within_def [] (mid + 1) hi; parts_told l mid [] [] lo hi);
      let h = split l mid [] [] 0 in let c = h.c in
      ghost_ (size_above h.low; size_above h.high; halves_asked ks c (size l); few_def h.low; few_def h.high);
      let a = pick h.low lo mid (lows ks c) in let b = pick h.high (mid + 1) hi (highs ks c) in
      ghost_ (weave_told l mid lo hi ks c a b); weave ks c a b end
[@@decreases let a : int = lo in let b : int = hi in if -10_000_000_000_000 <= a && a <= b && b <= 10_000_000_000_000 then b - a else 0]
