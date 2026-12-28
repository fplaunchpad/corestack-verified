(* Words that the second statements share: none of a range, the first of a range, a sum with a condition, a place in a list, and a rank in a list. *)
open Numbers
open Sums
open Common_spec

(* No whole number from [a] up to and without [b] has the property. It is looked at from the last one. *)
let[@def] rec none : (int -> bool) @ total -> int -> int -> bool = fun p a b -> if a < b then not (p (b - 1)) && none p a (b - 1) else true
[@@decreases let a : int = a in let b : int = b in if a < b then (Bigint.( - ) (Bigint.of_int b) (Bigint.of_int a)) else 0Z]
let rec (none_at @ total) : (p : (int -> bool)) @ total -> (a : int) -> (b : {b : int | none p a b}) -> (k : {k : int | a <= k && k < b}) -> {u : unit | not (p k)} =
  fun p a b k -> none_def p a b; if k = b - 1 then () else none_at p a (b - 1) k
[@@decreases let b : int = b in let k : int = k in Bigint.( - ) (Bigint.of_int b) (Bigint.of_int k)]
let rec (none_front @ total) : (p : (int -> bool)) @ total -> (a : {a : int | not (p a)}) -> (b : {b : int | a < b && none p (a + 1) b}) -> {u : unit | none p a b} =
  fun p a b -> none_def p a b; none_def p (a + 1) b; none_def p a a; if b = a + 1 then () else none_front p a (b - 1)
[@@decreases let b : int = b in let a : int = a in Bigint.( - ) (Bigint.of_int b) (Bigint.of_int a)]

(* [k] is the first from [a] on with the property. *)
let[@def] is_first : (int -> bool) @ total -> int -> int -> bool = fun p a k -> a <= k && p k && none p a k

(* {1 Places in a list} *)

let[@def] rec nth (l : line list) (k : int) : line = match l with [] -> Nothing | x :: later -> if k <= 0 then x else nth later (k - 1)
let[@def] rec long (l : line list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (long later)

(* {1 Sums with a condition} *)

let rec (all_zero @ total) : (f : (int -> int)) @ total -> (a : {a : int | 0 <= a}) -> (b : int) -> (fact : ((i : {i : int | a <= i && i < b}) -> {u : unit | f i = 0})) @ total -> {u : unit | sum f a b = 0} =
  fun f a b fact -> sum_def f a b; if a < b then begin fact a; all_zero f (a + 1) b (fun i -> fact i) end else ()
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]
(* [g] is [f] from [lo] to [hi] and 0 elsewhere. *)
let (only @ total) : (f : (int -> int)) @ total -> (g : (int -> int)) @ total -> (lo : {l : int | 0 <= l}) -> (hi : {h : int | lo <= h}) -> (n : {n : int | hi <= n}) ->
    (fact : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | g i = (if lo <= i && i < hi then f i else 0)})) @ total -> {u : unit | sum g 0 n = sum f lo hi} =
  fun f g lo hi n fact ->
  split g 0 lo n; split g lo hi n; all_zero g 0 lo (fun i -> fact i); all_zero g hi n (fun i -> fact i); same g f lo hi (fun i -> fact i)

(* {1 Ranges of the file} *)

(* One number that is out of its range. *)
let rec (outside @ total) (b : bytes) (least : int) (most : int) (i : {i : int | 0 <= i}) (stop : {n : int | not (all_in b least most i n)}) : {k : int | i <= k && k < stop && not (least <= num b k && num b k <= most)} =
  all_in_def b least most i stop; if i < stop then (if least <= num b i && num b i <= most then outside b least most (i + 1) stop else i) else i
[@@decreases let i : int = i in let stop : int = stop in if i < stop then stop - i else 0]

(* {1 Ranks} *)

(* How many of the list are below [v]. *)
let[@def] rec below (l : int list) (v : int) : int = match l with [] -> 0 | x :: later -> if x < v then below later v + 1 else below later v
let[@def] rec size (l : int list) : int = match l with [] -> 0 | _ :: later -> size later + 1
(* [v] is the number at place [k], from 1 on, when the list is put in order: fewer than [k] are below it, and [k] or more are not above it. *)
let[@def] at_place (l : int list) (k : int) (v : int) = below l v < k && k <= below l (v + 1)

(* {1 Rounding} *)

(* [q] is the smallest whole number with n <= d q, from 0 on. *)
let (up_told @ total) (n : {n : int | n <= 6_000}) (d : {d : int | 1 <= d && d <= 400}) : {u : unit | let q = up n d in 0 <= q && q <= 6_000 && Bigint.( <= ) (Bigint.of_int n) (Bigint.mul (Bigint.of_int d) (Bigint.of_int q))
      && (q = 0 || Bigint.( < ) (Bigint.mul (Bigint.of_int d) (Bigint.sub (Bigint.of_int q) 1Z)) (Bigint.of_int n))} =
  up_def n d; if n <= 0 then () else begin
    let q = Rounding.divide Rounding.Down (n + d - 1) d in Rounding.rounds_def Rounding.Down (n + d - 1) d q; Rounding.Exact.down_def (n + d - 1) d q;
    if q < 0 then () else if 6_000 < q then () else () end

(* {1 Products} *)

let (grow @ total) (a : Bigint.t) (k : {k : Bigint.t | Bigint.( <= ) a k}) (m : {m : Bigint.t | Bigint.( <= ) 0Z m}) : {u : unit | Bigint.( <= ) (Bigint.mul a m) (Bigint.mul k m)} = ()
let (one_more @ total) (a : Bigint.t) (m : Bigint.t) : {u : unit | Bigint.mul (Bigint.add a 1Z) m = Bigint.add (Bigint.mul a m) m} = ()
let (next_row @ total) (r : {r : int | 0 <= r && r <= 1_000}) (w : {w : int | 1 <= w && w <= 1_000}) : {u : unit | (r + 1) * w = r * w + w && 0 <= r * w && r * w <= 1_000_000} =
  Place.exact (r + 1) w; Place.exact r w; one_more (Bigint.of_int r) (Bigint.of_int w); grow (Bigint.of_int r) 1_000Z (Bigint.of_int w)
