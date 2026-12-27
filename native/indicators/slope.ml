(* The slope: 100 times the median of all quotients.

   The quotients are not kept. A pass over the pairs counts those up to v / 67_600, and halving the
   interval of v finds where the one in the middle lies. A second pass finds a quotient there. *)
open Values
open Tools
open Sorted
open Sorted.Tests

(* {1 Bounds}  Values up to 10^11 on either side of 0, in at most 260 places. A rise is then at most
   2 x 10^11, and 67_600 times it at most 1.4 x 10^16. That times 260 steps is 3.6 x 10^18, below 2^62. *)

type top = {t : int | 0 <= t && t <= 100_000_000_000}
type length = {n : int | 0 <= n && n <= 260}

(* A place on the grid. *)
type spot = {v : int | -13_520_000_000_000_001 <= v && v <= 13_520_000_000_000_001}

let rec (row_good @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray)
    (q : {q : int | 0 <= q && q < 260}) (p : {p : int | 0 <= p && p <= q})
    (rest : {l : quotient list | Bigint.equal (many (bad top) l) 0Z}) : {u : unit | Bigint.equal (many (bad top) (row r a q p rest)) 0Z} =
  row_def r a q p rest;
  if p = 0 then () else begin
    row_good top r a q (p - 1) rest;
    known_def r a (p - 1); known_def r a q; present_def r (item a (p - 1)); present_def r (item a q);
    let x = { rise = item a q - item a (p - 1); steps = q - (p - 1) } in
    many_def (bad top) (x :: row r a q (p - 1) rest); bad_def top x
  end
[@@decreases let p : int = p in p]

let rec (all_good @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : length) :
    {u : unit | Bigint.equal (many (bad top) (quotients r a n)) 0Z} =
  quotients_def r a n; many_def (bad top) [];
  if n = 0 then () else begin all_good top r a (n - 1); row_good top r a (n - 1) (n - 1) (quotients r a (n - 1)) end
[@@decreases let n : int = n in n]

(* {1 Counting}  [t] is [v] times the steps from [p - 1] to [q]. *)

let rec (count_row @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (v : spot)
    (q : {q : int | 0 <= q && q < 260 && known r a q}) (y : {y : int | y = item a q}) (p : {p : int | 0 <= p && p <= q})
    (t : {t : int | Bigint.equal (Bigint.of_int t) (Bigint.mul (Bigint.of_int v) (Bigint.of_int (q - (p - 1))))
      && -13_520_000_000_000_001 * (q - (p - 1)) <= t && t <= 13_520_000_000_000_001 * (q - (p - 1))})
    (c : {c : int | 0 <= c && c <= 260 * q + (q - p)}) (rest : quotient list @ ghost) :
    {c' : int | 0 <= c' && c' <= 260 * q + q && Bigint.equal (Bigint.add (Bigint.of_int c') (many (up_to v) rest)) (Bigint.add (Bigint.of_int c) (many (up_to v) (row r a q p rest)))} =
  ghost_ (row_def r a q p rest);
  if p = 0 then c
  else begin
    let x = get a (p - 1) in
    let there = is_known r a (p - 1) in
    ghost_ (known_def r a (p - 1); known_def r a q; present_def r (item a (p - 1)); present_def r (item a q);
      let z = { rise = item a q - item a (p - 1); steps = q - (p - 1) } in
      many_def (up_to v) (z :: row r a q (p - 1) rest); up_to_def v z);
    count_row top r a v q y (p - 1) (t + v) (if there && (y - x) * 67_600 <= t then c + 1 else c) rest
  end
[@@decreases let p : int = p in p]

(* An unknown value at [q] adds no pair. *)
let rec (row_unknown @ total) (r : range) (a : int iarray) (q : {q : int | not (known r a q)}) (p : {p : int | 0 <= p}) (rest : quotient list) :
    {u : unit | row r a q p rest === rest} =
  row_def r a q p rest;
  if p = 0 then () else row_unknown r a q (p - 1) rest
[@@decreases let p : int = p in p]

(* The quotients of the first [n] places that are at most v / 67_600. *)
let rec (count_all @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (v : spot) (n : length)
    (q : {q : int | 0 <= q && q <= n}) (c : {c : int | 0 <= c && c <= 260 * q && Bigint.equal (Bigint.of_int c) (many (up_to v) (quotients r a q))}) :
    {c : int | 0 <= c && c <= 260 * n && Bigint.equal (Bigint.of_int c) (many (up_to v) (quotients r a n))} =
  if q = n then c
  else begin
    ghost_ (quotients_def r a (q + 1); row_def r a q 0 (quotients r a q));
    if is_known r a q then
      count_all top r a v n (q + 1) (count_row top r a v q (get a q) q v c (ghost_ (quotients r a q)))
    else begin
      ghost_ (row_unknown r a q q (quotients r a q));
      count_all top r a v n (q + 1) c
    end
  end
[@@decreases let n : int = n in let q : int = q in n - q]

let (count @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : length) (v : spot) :
    {c : int | 0 <= c && c <= 260 * n && Bigint.equal (Bigint.of_int c) (many (up_to v) (quotients r a n))} =
  ghost_ (quotients_def r a 0; many_def (up_to v) []);
  count_all top r a v n 0 0

(* {1 The ends of the grid} *)

let (none_low @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : length)
    (v : {v : spot | v = -135_200 * top - 1}) : {u : unit | Bigint.equal (many (up_to v) (quotients r a n)) 0Z} =
  all_good top r a n; many_range (up_to v) (quotients r a n);
  let (each @ total) (x : quotient) : {u : unit | not ((up_to v) x) || (bad top) x || (bad top) x} = up_to_def v x; bad_def top x in
  covered (up_to v) (bad top) (bad top) (fun x -> each x) (quotients r a n)

let (all_high @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : length)
    (v : {v : spot | v = 135_200 * top}) : {u : unit | Bigint.equal (many (up_to v) (quotients r a n)) (size (quotients r a n))} =
  all_good top r a n; many_range (up_to v) (quotients r a n); all_count (quotients r a n);
  let (each @ total) (x : quotient) : {u : unit | not (any x) || (up_to v) x || (bad top) x} = up_to_def v x; bad_def top x in
  covered any (up_to v) (bad top) (fun x -> each x) (quotients r a n)

(* {1 The two passes} *)

(* The neighbours on the grid between which the quotient at place [k] lies: the result is the upper
   one. *)
let rec (halve @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : length)
    (k : {k : int | 0 <= k}) (low : {v : spot | Bigint.( <= ) (many (up_to v) (quotients r a n)) (Bigint.of_int k)})
    (high : {v : spot | low < v && Bigint.( < ) (Bigint.of_int k) (many (up_to v) (quotients r a n))}) :
    {v : spot | low < v && v <= high && Bigint.( <= ) (many (up_to (v - 1)) (quotients r a n)) (Bigint.of_int k)
      && Bigint.( < ) (Bigint.of_int k) (many (up_to v) (quotients r a n))} =
  if high - low = 1 then high
  else begin
    let v = low + Int.Refined.div (high - low) 2 in
    if count top r a n v <= k then halve top r a n k v high else halve top r a n k low v
  end
[@@decreases let low : int = low in let high : int = high in high - low]

(* A quotient with [q] in ((v - 1) / 67_600, v / 67_600]. When there is none, the pairs with [q] add as
   many to both counts. *)
let rec (find_row @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray)
    (low : spot) (v : {v : spot | v = low + 1})
    (q : {q : int | 0 <= q && q < 260 && known r a q}) (y : {y : int | y = item a q}) (p : {p : int | 0 <= p && p <= q})
    (t : {t : int | Bigint.equal (Bigint.of_int t) (Bigint.mul (Bigint.of_int v) (Bigint.of_int (q - (p - 1))))
      && -13_520_000_000_000_001 * (q - (p - 1)) <= t && t <= 13_520_000_000_000_001 * (q - (p - 1))})
    (rest : quotient list @ ghost) :
    {x : quotient option | match x with
      | Some x -> not ((bad top) x) && (up_to v) x && not ((up_to low) x)
      | None -> Bigint.equal (Bigint.add (many (up_to v) (row r a q p rest)) (many (up_to low) rest))
          (Bigint.add (many (up_to low) (row r a q p rest)) (many (up_to v) rest))} =
  ghost_ (row_def r a q p rest);
  if p = 0 then None
  else begin
    let x = get a (p - 1) in
    let there = is_known r a (p - 1) in
    ghost_ (known_def r a (p - 1); known_def r a q; present_def r (item a (p - 1)); present_def r (item a q);
      let z = { rise = item a q - item a (p - 1); steps = q - (p - 1) } in
      many_def (up_to v) (z :: row r a q (p - 1) rest); many_def (up_to low) (z :: row r a q (p - 1) rest);
      up_to_def v z; up_to_def low z; bad_def top z);
    let wide = (y - x) * 67_600 in
    if there && wide <= t && t - (q - (p - 1)) < wide then Some { rise = y - x; steps = q - (p - 1) }
    else find_row top r a low v q y (p - 1) (t + v) rest
  end
[@@decreases let p : int = p in p]

let rec (find_all @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray)
    (low : spot) (v : {v : spot | v = low + 1}) (n : length)
    (q : {q : int | 0 <= q && q <= n && Bigint.equal (many (up_to v) (quotients r a q)) (many (up_to low) (quotients r a q))}) :
    {x : quotient option | match x with
      | Some x -> not ((bad top) x) && (up_to v) x && not ((up_to low) x)
      | None -> Bigint.equal (many (up_to v) (quotients r a n)) (many (up_to low) (quotients r a n))} =
  if q = n then None
  else begin
    ghost_ (quotients_def r a (q + 1); row_def r a q 0 (quotients r a q));
    if is_known r a q then
      match find_row top r a low v q (get a q) q v (ghost_ (quotients r a q)) with
      | Some x -> Some x
      | None -> find_all top r a low v n (q + 1)
    else begin
      ghost_ (row_unknown r a q q (quotients r a q));
      find_all top r a low v n (q + 1)
    end
  end
[@@decreases let n : int = n in let q : int = q in n - q]

(* {1 The quotient at a place} *)

(* [x] is the quotient at place [k] of the sorted list, or one that is equal to it. *)
let[@def] stands_at (l : quotient list) (k : Bigint.t) (x : quotient) =
  match nth (sort l) k with
  | Some z -> not (Big.less z x) && not (Big.less x z) && 0 < z.steps
  | None -> false

type at = { v : spot; x : quotient }

let (at_place @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : length)
    (k : {k : int | 0 <= k && Bigint.( < ) (Bigint.of_int k) (size (quotients r a n))})
    (low : {v : spot | v < 135_200 * top && Bigint.( <= ) (many (up_to v) (quotients r a n)) (Bigint.of_int k)}) :
    {q : at | stands_at (quotients r a n) (Bigint.of_int k) q.x && not ((bad top) q.x)
      && Bigint.( <= ) (many (up_to (q.v - 1)) (quotients r a n)) (Bigint.of_int k) && low < q.v && q.v <= 135_200 * top} =
  let high = 135_200 * top in
  ghost_ (all_high top r a n high);
  let v = halve top r a n k low high in
  ghost_ (quotients_def r a 0; many_def (up_to v) []; many_def (up_to (v - 1)) []);
  match find_all top r a (v - 1) v n 0 with
  | None -> { v; x = { rise = 0; steps = 1 } }
  | Some x ->
    ghost_ (let l = quotients r a n in let k = Bigint.of_int k in
      all_good top r a n; sort_many any l; nth_there (sort l) k; stands_at_def l k x;
      match nth (sort l) k with
      | None -> ()
      | Some z ->
        place top l k (v - 1) v z;
        Grid.not_less top v (v - 1) x z; Grid.not_less top v (v - 1) z x; Big.less_def x z; Big.less_def z x; bad_def top z);
    { v; x }

(* {1 The slope} *)

module Median = struct
  open Bigint

  (* 100 x for the one in the middle. *)
  let (one @ total) (top : top) (x : {x : quotient | not ((bad top) x)}) :
      {q : int | Exact.is_r (of_int 100 * of_int x.rise) (of_int x.steps) (of_int q)} =
    ghost_ (bad_def top x);
    Exact.small_r (of_int 100 * of_int x.rise) (of_int x.steps)

  let (two_fit @ total) (top : top) (x : {x : quotient | not ((bad top) x)}) (y : {y : quotient | not ((bad top) y)}) :
      {u : unit | of_int 0 < of_int x.steps * of_int y.steps
        && of_int (-4_000_000_000_000_000_000) * (of_int 2 * (of_int x.steps * of_int y.steps)) <= of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps)
        && of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps) <= of_int 4_000_000_000_000_000_000 * (of_int 2 * (of_int x.steps * of_int y.steps))} =
    bad_def top x; bad_def top y;
    let c = of_int x.steps in let d = of_int y.steps in let most = of_int 200_000_000_000 in
    Order.times (of_int x.rise) (most * c) d; Order.times (~- most * c) (of_int x.rise) d;
    Order.times (of_int y.rise) (most * d) c; Order.times (~- most * d) (of_int y.rise) c;
    Order.times (of_int 0) c d

  (* 100 (x + y) / 2 for the two in the middle. *)
  let (two @ total) (top : top) (x : {x : quotient | not ((bad top) x)}) (y : {y : quotient | not ((bad top) y)}) :
      {q : int | Exact.is_r (of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps)) (of_int 2 * (of_int x.steps * of_int y.steps)) (of_int q)} =
    ghost_ (two_fit top x y);
    Exact.small_r (of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps)) (of_int 2 * (of_int x.steps * of_int y.steps))

  (* Equal quotients give the same number. *)
  let[@def] same (x : quotient) (z : quotient) =
    of_int 0 < of_int x.steps && of_int 0 < of_int z.steps && of_int x.rise * of_int z.steps = of_int z.rise * of_int x.steps

  let (one_alike @ total) (x : quotient) (z : {z : quotient | same x z})
      (q : {q : int | Exact.is_r (of_int 100 * of_int x.rise) (of_int x.steps) (of_int q)}) :
      {u : unit | Exact.is_r (of_int 100 * of_int z.rise) (of_int z.steps) (of_int q)} =
    same_def x z;
    Exact.alike (of_int 100 * of_int x.rise) (of_int x.steps) (of_int 100 * of_int z.rise) (of_int z.steps) (of_int q)

  let (scaled @ total) (a : t) (b : {b : t | a = b}) (c : t) : {u : unit | a * c = b * c} = ()

  let (two_alike @ total) (x : quotient) (y : quotient) (z : {z : quotient | same x z}) (w : {w : quotient | same y w})
      (q : {q : int | Exact.is_r (of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps)) (of_int 2 * (of_int x.steps * of_int y.steps)) (of_int q)}) :
      {u : unit | Exact.is_r (of_int 100 * (of_int z.rise * of_int w.steps + of_int w.rise * of_int z.steps)) (of_int 2 * (of_int z.steps * of_int w.steps)) (of_int q)} =
    same_def x z; same_def y w;
    let c = of_int x.steps in let d = of_int y.steps in let e = of_int z.steps in let f = of_int w.steps in
    scaled (of_int x.rise * e) (of_int z.rise * c) (d * f); scaled (of_int y.rise * f) (of_int w.rise * d) (c * e);
    Order.times (of_int 0) c d; Order.times (of_int 0) e f;
    Exact.alike (of_int 100 * (of_int x.rise * d + of_int y.rise * c)) (of_int 2 * (c * d))
      (of_int 100 * (of_int z.rise * f + of_int w.rise * e)) (of_int 2 * (e * f)) (of_int q)

  let (stands_same @ total) (l : quotient list) (k : t) (top : top) (x : {x : quotient | stands_at l k x && not ((bad top) x)}) :
      {u : unit | match nth (sort l) k with Some z -> same x z | None -> false} =
    stands_at_def l k x; bad_def top x;
    match nth (sort l) k with Some z -> same_def x z; Big.less_def z x; Big.less_def x z | None -> ()
end

let (slope_of @ total) (top : top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : length) :
    {q : int | is_slope r a n q} =
  let low = -135_200 * top - 1 in
  let high = 135_200 * top in
  let m = count top r a n high in
  ghost_ (all_high top r a n high; none_low top r a n low; is_slope_def r a n missing; Middle.is_middle_def (quotients r a n) missing);
  if m = 0 then missing
  else if Int.Refined.rem m 2 = 1 then begin
    let k = Int.Refined.div (m - 1) 2 in
    let x = at_place top r a n k low in
    let q = Median.one top x.x in
    ghost_ (let l = quotients r a n in
      Median.stands_same l (Bigint.of_int k) top x.x; is_slope_def r a n q; Middle.is_middle_def l q;
      match nth (sort l) (Bigint.of_int k) with Some z -> Median.one_alike x.x z q | None -> ());
    q
  end else begin
    let h = Int.Refined.div m 2 in
    let x = at_place top r a n (h - 1) low in
    let y = at_place top r a n h (x.v - 1) in
    let q = Median.two top x.x y.x in
    ghost_ (let l = quotients r a n in
      Median.stands_same l (Bigint.of_int (h - 1)) top x.x; Median.stands_same l (Bigint.of_int h) top y.x;
      is_slope_def r a n q; Middle.is_middle_def l q;
      match nth (sort l) (Bigint.of_int (h - 1)), nth (sort l) (Bigint.of_int h) with
      | Some z, Some w -> Median.two_alike x.x y.x z w q
      | _ -> ());
    q
  end
