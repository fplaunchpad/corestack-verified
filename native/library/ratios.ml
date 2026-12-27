(* The quotient of two sums, rounded once.

   Two series have a value for each place, such as the burnt area and the area of each farm.
   Only the places where both values are present count. The share of the first sum in the
   second is that of all places together, which the mean of the shares of the places is not.

   A weighted mean is such a quotient too: the first series holds each value times its weight,
   and the second the weights. *)
open Values
open Rounding

(* {1 Specification} *)

(* The range of each series. *)
type ranges = { top : Means.small; bottom : Means.small }

let[@def] both (r : ranges) (a : int iarray) (b : int iarray) (k : int) = known r.top a k && known r.bottom b k

(* The sum of the series [x] over the places from [i] up to and without [j] where both values
   are present. It is what it says for the ranges and numbers of places of [Means]. *)
let[@def] rec sum (r : ranges) (a : int iarray) (b : int iarray) (x : int iarray) (i : int) (j : int) =
  if i < j then sum r a b x i (j - 1) + (if both r a b (j - 1) then item x (j - 1) else 0) else 0
[@@decreases let j : int = j in let i : int = i in if i < j then Bigint.sub (Bigint.of_int j) (Bigint.of_int i) else 0Z]

(* [q] is the sum of [a] over the sum of [b], rounded, or [missing] when the second sum is not
   more than 0. *)
let[@def] is_mean (how : rounding) (r : ranges) (a : int iarray) (b : int iarray) (i : int) (j : int)
    (missing : int) (q : int) =
  if 0 < sum r a b b i j then rounds how (sum r a b a i j) (sum r a b b i j) q else q = missing

(* [q] is the same quotient in the unit of a share. A negative first sum counts as missing. *)
let[@def] is_share (how : rounding) (u : Shares.units) (r : ranges) (a : int iarray) (b : int iarray)
    (i : int) (j : int) (missing : int) (q : int) =
  Shares.is_share how u (sum r a b a i j) (sum r a b b i j) missing q

(* {1 Laws} *)

type place = Means.place

let rec (sum_within @ total) (r : ranges) (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) :
    {u : unit | -1_000_000_000_000 * (j - i) <= sum r a b a i j && sum r a b a i j <= 1_000_000_000_000 * (j - i)
      && -1_000_000_000_000 * (j - i) <= sum r a b b i j && sum r a b b i j <= 1_000_000_000_000 * (j - i)} =
  sum_def r a b a i j; sum_def r a b b i j;
  if i = j then () else begin
    sum_within r a b i (j - 1); both_def r a b (j - 1);
    known_def r.top a (j - 1); present_def r.top (item a (j - 1)); Means.fits_def r.top;
    known_def r.bottom b (j - 1); present_def r.bottom (item b (j - 1)); Means.fits_def r.bottom
  end
[@@decreases let j : int = j in let i : int = i in j - i]

let rec (top_below @ total) (r : {r : ranges | 0 <= r.top.high}) (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) :
    {u : unit | Exact.between (-1_000_000_000_000) r.top.high (sum r a b a i j) (j - i)} =
  sum_def r a b a i j; Exact.between_def (-1_000_000_000_000) r.top.high (sum r a b a i j) (j - i);
  if i = j then () else begin
    top_below r a b i (j - 1); sum_within r a b i (j - 1);
    Exact.between_def (-1_000_000_000_000) r.top.high (sum r a b a i (j - 1)) (j - 1 - i);
    both_def r a b (j - 1);
    known_def r.top a (j - 1); present_def r.top (item a (j - 1)); Means.fits_def r.top
  end
[@@decreases let j : int = j in let i : int = i in j - i]

(* The first sum is at most [limit] when the largest value times the number of places is. *)
let (top_at_most @ total) (r : {r : ranges | 0 <= r.top.high}) (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (limit : {l : int | Exact.covers r.top.high (j - i) l}) :
    {u : unit | sum r a b a i j <= limit} =
  top_below r a b i j; Exact.covers_def r.top.high (j - i) limit;
  Exact.between_def (-1_000_000_000_000) r.top.high (sum r a b a i j) (j - i)

(* When the quotient of each place lies between two whole numbers, so does that of the sums:
   a weighted mean stays within the range of the values. *)
let rec (sums_between @ total) (low : int) (high : int) (r : ranges) (a : int iarray) (b : int iarray)
    (each : ((k : int) -> {u : unit | not (both r a b k) || Exact.between low high (item a k) (item b k)}) @ total)
    (i : place) (j : {j : place | i <= j && j <= i + 1_000_000}) :
    {u : unit | Exact.between low high (sum r a b a i j) (sum r a b b i j)} =
  sum_def r a b a i j; sum_def r a b b i j; Exact.between_def low high (sum r a b a i j) (sum r a b b i j);
  if i = j then () else begin
    sums_between low high r a b each i (j - 1); each (j - 1);
    Exact.between_def low high (item a (j - 1)) (item b (j - 1));
    Exact.between_def low high (sum r a b a i (j - 1)) (sum r a b b i (j - 1));
    sum_within r a b i (j - 1); sum_within r a b i j
  end
[@@decreases let j : int = j in let i : int = i in j - i]

let (mean_between @ total) (how : rounding) (low : int) (high : int) (r : ranges) (a : int iarray) (b : int iarray)
    (each : ((k : int) -> {u : unit | not (both r a b k) || Exact.between low high (item a k) (item b k)}) @ total)
    (i : place) (j : {j : place | i <= j && j <= i + 1_000_000}) (missing : int)
    (q : {q : int | is_mean how r a b i j missing q}) : {u : unit | q = missing || (low <= q && q <= high)} =
  is_mean_def how r a b i j missing q; sums_between low high r a b each i j;
  if 0 < sum r a b b i j then stays how low high (sum r a b a i j) (sum r a b b i j) q else ()

(* There is one such mean and one such share. *)
let (mean_unique @ total) (how : rounding) (r : ranges) (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (missing : int)
    (q : {q : int | is_mean how r a b i j missing q}) (p : {p : int | is_mean how r a b i j missing p}) :
    {u : unit | p = q} =
  is_mean_def how r a b i j missing q; is_mean_def how r a b i j missing p;
  if 0 < sum r a b b i j then unique how (sum r a b a i j) (sum r a b b i j) q p else ()

(* {1 Code} *)

type sums = #{ top : int; bottom : int }

let rec (add @ total) (r : ranges) (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (k : {k : place | i <= k && k <= j})
    (top : {s : int | s = sum r a b a i k}) (bottom : {s : int | s = sum r a b b i k}) :
    {s : sums | s.#top = sum r a b a i j && s.#bottom = sum r a b b i j} =
  if k = j then #{ top; bottom }
  else begin
    ghost_ (sum_def r a b a i (k + 1); sum_def r a b b i (k + 1); both_def r a b k);
    let there = is_known r.top a k && is_known r.bottom b k in
    let x = get a k in
    let y = get b k in
    add r a b i j (k + 1) (if there then top + x else top) (if there then bottom + y else bottom)
  end
[@@decreases let k : int = k in let j : int = j in j - k]

let (sums_of @ total) (r : ranges) (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) :
    {s : sums | s.#top = sum r a b a i j && s.#bottom = sum r a b b i j} =
  ghost_ (sum_def r a b a i i; sum_def r a b b i i);
  add r a b i j i 0 0

let (mean_of @ total) (how : rounding) (r : ranges) (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (missing : int) :
    {q : int | is_mean how r a b i j missing q} =
  let #{ top; bottom } = sums_of r a b i j in
  ghost_ (sum_within r a b i j);
  if 0 < bottom then begin
    let q = divide how top bottom in
    ghost_ (is_mean_def how r a b i j missing q);
    q
  end else begin
    ghost_ (is_mean_def how r a b i j missing missing);
    missing
  end

(* The largest first value times the number of places has to be at most [Shares.most u]. *)
let (share_of @ total) (how : rounding) (u : Shares.units) (r : {r : ranges | 0 <= r.top.high})
    (a : int iarray) (b : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000 && Exact.covers r.top.high (j - i) (Shares.most u)})
    (missing : int) : {q : int | is_share how u r a b i j missing q} =
  let #{ top; bottom } = sums_of r a b i j in
  ghost_ (sum_within r a b i j; top_at_most r a b i j (Shares.most u));
  let q = Shares.share_of how u top bottom missing in
  ghost_ (is_share_def how u r a b i j missing q);
  q
