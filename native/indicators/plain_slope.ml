(* The slope is the one of [plain.ml]: a number is the slope exactly when two quotients are in the middle
   of all pairs, by counting, and the number is 100 times half their sum, rounded. *)
open Values
open Tools
open Sorted
open Sorted.Tests
open Plain_trend

(* {1 Counting pairs of places instead of quotients in a list} *)

let[@def] quotient_of (a : int iarray) (i : int) (j : int) : quotient = { rise = item a j - item a i; steps = j - i }

let rec (row_pairs @ total) (f : (quotient -> bool) @ total stateless) (t : (int -> bool) @ total stateless) (r : range) (a : int iarray) (q : int)
    (each : ((i : {i : int | 0 <= i && i < q}) -> {u : unit | t i = (known r a i && known r a q && f (quotient_of a i q))}) @ total)
    (p : {p : int | 0 <= p && p <= q}) (rest : quotient list) :
    {u : unit | Bigint.equal (many f (row r a q p rest)) (Bigint.add (many f rest) (Plain.number t 0 p))} =
  row_def r a q p rest;
  if p = 0 then none t 0 0 else begin
    row_pairs f t r a q (fun i -> each i) (p - 1) rest; each (p - 1); last_number t 0 p; quotient_of_def a (p - 1) q;
    many_def f ({ rise = item a q - item a (p - 1); steps = q - (p - 1) } :: row r a q (p - 1) rest)
  end
[@@decreases let p : int = p in p]

let rec (all_pairs @ total) (f : (quotient -> bool) @ total stateless) (t : (int -> (int -> bool) @ total stateless) @ total stateless) (r : range) (a : int iarray) (n : size)
    (each : ((j : {j : int | 0 <= j && j < n}) -> (i : {i : int | 0 <= i && i < j}) -> {u : unit | (t j) i = (known r a i && known r a j && f (quotient_of a i j))}) @ total) :
    {u : unit | Bigint.equal (many f (quotients r a n)) (Plain.pairs t n)} =
  quotients_def r a n; Plain.pairs_def t n; many_def f [];
  if n = 0 then () else begin
    all_pairs f t r a (n - 1) (fun j i -> each j i);
    row_pairs f (t (n - 1)) r a (n - 1) (fun i -> each (n - 1) i) (n - 1) (quotients r a (n - 1))
  end
[@@decreases let n : int = n in n]

(* There are c (c - 1) / 2 quotients. *)
let rec (row_size @ total) (r : range) (a : int iarray) (q : int) (p : {p : int | 0 <= p && p <= 260}) (rest : quotient list) :
    {u : unit | Bigint.equal (size (row r a q p rest)) (Bigint.add (size rest) (if known r a q then Bigint.of_int (Means.count r a 0 p) else 0Z))
      && 0 <= Means.count r a 0 p && Means.count r a 0 p <= p} =
  row_def r a q p rest; Means.count_def r a 0 p;
  if p = 0 then () else begin row_size r a q (p - 1) rest; size_def ({ rise = item a q - item a (p - 1); steps = q - (p - 1) } :: row r a q (p - 1) rest) end
[@@decreases let p : int = p in p]

module Halves = struct
  open Bigint
  let[@def] double (c : int) = of_int c * (of_int c - of_int 1)
  let (next @ total) (c : {c : int | of_int 0 <= of_int c && of_int c <= of_int 260}) (d : {d : int | of_int d = of_int c + of_int 1}) : {u : unit | double d = double c + of_int 2 * of_int c} = double_def c; double_def d
  let (half_is @ total) (c : int) (m : {m : t | of_int 2 * m = double c}) : {u : unit | Plain.half (of_int c) = m} = double_def c; Plain.half_def (of_int c)
end

let rec (all_size @ total) (r : range) (a : int iarray) (n : size) :
    {u : unit | Bigint.equal (Bigint.mul 2Z (size (quotients r a n))) (Halves.double (Means.count r a 0 n)) && 0 <= Means.count r a 0 n && Means.count r a 0 n <= n} =
  quotients_def r a n; Means.count_def r a 0 n; size_def []; Halves.double_def 0;
  if n = 0 then () else begin
    all_size r a (n - 1); row_size r a (n - 1) (n - 1) (quotients r a (n - 1));
    if known r a (n - 1) then Halves.next (Means.count r a 0 (n - 1)) (Means.count r a 0 n) else ()
  end
[@@decreases let n : int = n in n]

(* {1 Both tests} *)

let (below_pairs @ total) (r : range) (a : int iarray) (n : size) (w : quotient)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (many (below w) (quotients r a n)) (Plain.pairs ((Plain.slower a) w) n)} =
  all_pairs (below w) ((Plain.slower a) w) r a n (fun j i ->
    each i; each j; Plain.slower_def a w j i; Plain.both_def a a i; Plain.both_def a a j; quotient_of_def a i j;
    below_def w (quotient_of a i j); Big.less_def (quotient_of a i j) w; Plain.Exactly.less_def (item a j - item a i) (j - i) w)

let (up_to_pairs @ total) (r : range) (a : int iarray) (n : size) (w : quotient)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (many (not_above w) (quotients r a n)) (Plain.pairs ((Plain.not_faster a) w) n)} =
  all_pairs (not_above w) ((Plain.not_faster a) w) r a n (fun j i ->
    each i; each j; Plain.not_faster_def a w j i; Plain.both_def a a i; Plain.both_def a a j; quotient_of_def a i j;
    not_above_def w (quotient_of a i j); Big.less_def w (quotient_of a i j); Plain.Exactly.at_most_def (item a j - item a i) (j - i) w)

(* {1 The two in the middle} *)

type two = { x : quotient; y : quotient }

module Middles = struct
  open Bigint

  let (at_least_two @ total) (c : {c : int | of_int 0 <= of_int c && of_int c <= of_int 260}) (m : {m : t | of_int 2 * m = Halves.double c}) :
      {u : unit | (of_int c < of_int 2) === (m = of_int 0) && of_int 0 <= m} =
    Halves.double_def c;
    if of_int c < of_int 2 then (if of_int c = of_int 0 then () else ())
    else Order.times (of_int 1) (of_int c - of_int 1) (of_int c)

  (* The odd case in the form of the even one. *)
  let (once @ total) (x : {x : quotient | of_int 0 < of_int x.steps}) (q : int) :
      {u : unit | Plain.Exactly.hundred_halves x x q === Exact.is_r (of_int 100 * of_int x.rise) (of_int x.steps) (of_int q)} =
    let c = of_int x.steps in let a = of_int 100 * of_int x.rise in let q' = of_int q in
    Plain.Exactly.hundred_halves_def x x q; Exact.is_r_def a c q';
    if of_int 2 * q' * c <= of_int 2 * a + c then Order.times (of_int 2 * q' * c) (of_int 2 * a + c) c
    else Order.times (of_int 2 * a + c + of_int 1) (of_int 2 * q' * c) c;
    if of_int 2 * a + c < of_int 2 * q' * c + of_int 2 * c then Order.times (of_int 2 * a + c + of_int 1) (of_int 2 * q' * c + of_int 2 * c) c
    else Order.times (of_int 2 * q' * c + of_int 2 * c) (of_int 2 * a + c) c

  let (twice @ total) (x : quotient) (y : quotient) (q : int) :
      {u : unit | Plain.Exactly.hundred_halves x y q
        === Exact.is_r (of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps)) (of_int 2 * (of_int x.steps * of_int y.steps)) (of_int q)} =
    Plain.Exactly.hundred_halves_def x y q;
    Exact.is_r_def (of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps)) (of_int 2 * (of_int x.steps * of_int y.steps)) (of_int q)

  (* What is at most [x] is below a larger [z]. *)
  let (moved @ total) (top : int) (x : {x : quotient | of_int 0 < of_int x.steps}) (z : {z : quotient | of_int 0 < of_int z.steps && Big.less x z}) (p : quotient) :
      {u : unit | not ((not_above x) p) || (below z) p || (bad top) p} =
    not_above_def x p; below_def z p; bad_def top p; Big.less_def x p; Big.less_def p z; Big.less_def x z;
    if (bad top) p || Big.less x p then () else begin
      Order.times (of_int p.rise * of_int x.steps) (of_int x.rise * of_int p.steps) (of_int z.steps);
      Order.times (of_int x.rise * of_int z.steps + of_int 1) (of_int z.rise * of_int x.steps) (of_int p.steps);
      if of_int z.rise * of_int p.steps <= of_int p.rise * of_int z.steps then Order.times (of_int z.rise * of_int p.steps) (of_int p.rise * of_int z.steps) (of_int x.steps) else ()
    end

  (* Two quotients with the same rank are equal. *)
  let (same_rank @ total) (top : int) (l : {l : quotient list | many (bad top) l = of_int 0}) (k : t)
      (x : {x : quotient | of_int 0 < of_int x.steps && many (below x) l <= k && k < many (not_above x) l})
      (z : {z : quotient | of_int 0 < of_int z.steps && many (below z) l <= k && k < many (not_above z) l}) : {u : unit | Slope.Median.same x z} =
    Slope.Median.same_def x z; Big.less_def x z; Big.less_def z x;
    if Big.less x z then covered (not_above x) (below z) (bad top) (fun p -> moved top x z p) l
    else if Big.less z x then covered (not_above z) (below x) (bad top) (fun p -> moved top z x p) l
    else ()

  (* The quotient at a place, with its rank in the list that is not sorted. *)
  let (ranked @ total) (top : int) (l : {l : quotient list | many (bad top) l = of_int 0}) (k : {k : t | of_int 0 <= k && k < size l}) :
      {x : quotient | nth (sort l) k === Some x && of_int 0 < of_int x.steps && many (below x) l <= k && k < many (not_above x) l} =
    let s = sort l in
    ghost_ (sort_sorted top l; sort_many (bad top) l; nth_there s k);
    match nth s k with
    | None -> { rise = 0; steps = 1 }
    | Some x ->
      ghost_ (bad_def top x; (if (bad top) x then nth_counts (bad top) s k x else ()); rank s k x; sort_many (below x) l; sort_many (not_above x) l);
      x

  let (forward @ total) (top : int) (l : {l : quotient list | many (bad top) l = of_int 0 && of_int 0 < size l}) (q : {q : int | Middle.is_middle l q}) :
      {w : two | of_int 0 < of_int w.x.steps && of_int 0 < of_int w.y.steps && Plain.Exactly.hundred_halves w.x w.y q
        && Plain.Exactly.in_the_middle (size l) (many (below w.x) l) (many (not_above w.x) l) (many (below w.y) l) (many (not_above w.y) l)} =
    let m = size l in
    ghost_ (Middle.is_middle_def l q);
    if m mod of_int 2 = of_int 1 then begin
      let x = ranked top l ((m - of_int 1) / of_int 2) in
      ghost_ (once x q; Plain.Exactly.in_the_middle_def m (many (below x) l) (many (not_above x) l) (many (below x) l) (many (not_above x) l));
      { x; y = x }
    end else begin
      let x = ranked top l (m / of_int 2 - of_int 1) in
      let y = ranked top l (m / of_int 2) in
      ghost_ (twice x y q; Plain.Exactly.in_the_middle_def m (many (below x) l) (many (not_above x) l) (many (below y) l) (many (not_above y) l));
      { x; y }
    end

  let (back @ total) (top : int) (l : {l : quotient list | many (bad top) l = of_int 0 && of_int 0 < size l}) (x : {x : quotient | of_int 0 < of_int x.steps}) (y : {y : quotient | of_int 0 < of_int y.steps})
      (q : {q : int | Plain.Exactly.hundred_halves x y q && Plain.Exactly.in_the_middle (size l) (many (below x) l) (many (not_above x) l) (many (below y) l) (many (not_above y) l)}) :
      {u : unit | Middle.is_middle l q} =
    let m = size l in
    Middle.is_middle_def l q; Plain.Exactly.in_the_middle_def m (many (below x) l) (many (not_above x) l) (many (below y) l) (many (not_above y) l);
    twice x y q;
    if m mod of_int 2 = of_int 1 then begin
      let k = (m - of_int 1) / of_int 2 in
      let z = ranked top l k in
      same_rank top l k x z; same_rank top l k y z; Slope.Median.two_alike x y z z q; twice z z q; once z q
    end else begin
      let z = ranked top l (m / of_int 2 - of_int 1) in let w = ranked top l (m / of_int 2) in
      same_rank top l (m / of_int 2 - of_int 1) x z; same_rank top l (m / of_int 2) y w; Slope.Median.two_alike x y z w q
    end
end

(* {1 The slope}  For every list of up to 260 places with values within 10^11 of 0. *)

let (slope_plain @ total) (top : Slope.top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) (q : {q : int | is_slope r a n q}) :
    {w : two | Plain.is_slope a n w.x w.y q} =
  let _gone : {m : int | m = missing && m = -1_000_000_000_000} = missing in
  let l = quotients r a n in
  ghost_ (is_slope_def r a n q; Middle.is_middle_def l q; Slope.all_good top r a n; all_size r a n; count_plain r a n (fun y -> each y);
    Middles.at_least_two (Means.count r a 0 n) (size l); Halves.half_is (Means.count r a 0 n) (size l));
  if Bigint.equal (size l) 0Z then begin
    let z = { rise = 0; steps = 1 } in ghost_ (Plain.is_slope_def a n z z q); { x = z; y = z }
  end else begin
    let w = Middles.forward top l q in
    ghost_ (below_pairs r a n w.x (fun y -> each y); up_to_pairs r a n w.x (fun y -> each y); below_pairs r a n w.y (fun y -> each y); up_to_pairs r a n w.y (fun y -> each y);
      Plain.is_slope_def a n w.x w.y q);
    w
  end

let (only_slope @ total) (top : Slope.top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) (x : quotient) (y : quotient)
    (q : {q : int | Plain.is_slope a n x y q}) : {u : unit | is_slope r a n q} =
  let _gone : {m : int | m = missing && m = -1_000_000_000_000} = missing in
  let l = quotients r a n in
  is_slope_def r a n q; Slope.all_good top r a n; all_size r a n; count_plain r a n (fun y -> each y); Middle.is_middle_def l q;
  Middles.at_least_two (Means.count r a 0 n) (size l); Halves.half_is (Means.count r a 0 n) (size l); Plain.is_slope_def a n x y q;
  if Bigint.equal (size l) 0Z then () else begin
    below_pairs r a n x (fun y -> each y); up_to_pairs r a n x (fun y -> each y); below_pairs r a n y (fun y -> each y); up_to_pairs r a n y (fun y -> each y);
    Middles.back top l x y q
  end
