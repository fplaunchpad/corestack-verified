(* Count, sum and mean of the values of a series that are present.

   They cover the places from [i] up to and without [j]. A place outside the series is a
   missing value. When there is no answer, the result is the number that the caller
   states as [missing]. It should be a number that no answer can be: outside the range for a
   mean, and outside what the values can add up to for a total ([total_known]).

   [count], [sum], [total] and [is_mean] add with the [int] of OCaml. They mean what they say
   within the bounds below, and every law and all code ask for these. *)
open Values
open Rounding

(* {1 Specification} *)

let[@def] rec count (r : range) (a : int iarray) (i : int) (j : int) =
  if i < j then count r a i (j - 1) + (if known r a (j - 1) then 1 else 0) else 0
[@@decreases let j : int = j in let i : int = i in if i < j then Bigint.sub (Bigint.of_int j) (Bigint.of_int i) else 0Z]

let[@def] rec sum (r : range) (a : int iarray) (i : int) (j : int) =
  if i < j then sum r a i (j - 1) + (if known r a (j - 1) then item a (j - 1) else 0) else 0
[@@decreases let j : int = j in let i : int = i in if i < j then Bigint.sub (Bigint.of_int j) (Bigint.of_int i) else 0Z]

(* The sum of all values, missing as soon as one of them is. The total over no places is 0. *)
let[@def] total (r : range) (a : int iarray) (i : int) (j : int) (missing : int) =
  if count r a i j = j - i then sum r a i j else missing

(* [q] is the mean of the values that are present, rounded. There has to be at least one,
   and at least [least]. *)
let[@def] is_mean (how : rounding) (r : range) (a : int iarray) (i : int) (j : int)
    (least : int) (missing : int) (q : int) =
  if 0 < count r a i j && least <= count r a i j then rounds how (sum r a i j) (count r a i j) q
  else q = missing

(* {1 Bounds}  Values up to 10^12, up to 1,000,000 of them. So a sum is at most 10^18. *)

let[@def] fits (r : range) = -1_000_000_000_000 <= r.low && r.high <= 1_000_000_000_000

type small = {r : range | fits r}
type place = {i : int | -1_000_000_000_000 <= i && i <= 1_000_000_000_000}

let rec (ranges @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) :
    {u : unit | 0 <= count r a i j && count r a i j <= j - i
      && -1_000_000_000_000 * (j - i) <= sum r a i j && sum r a i j <= 1_000_000_000_000 * (j - i)} =
  count_def r a i j; sum_def r a i j;
  if i = j then () else begin
    ranges r a i (j - 1);
    known_def r a (j - 1); present_def r (item a (j - 1)); fits_def r
  end
[@@decreases let j : int = j in let i : int = i in j - i]

(* {1 Laws} *)

(* The sum lies between the count times the lowest and the count times the highest value. *)
let rec (sum_between @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) :
    {u : unit | Exact.between r.low r.high (sum r a i j) (count r a i j)} =
  count_def r a i j; sum_def r a i j;
  Exact.between_def r.low r.high (sum r a i j) (count r a i j);
  if i = j then () else begin
    ranges r a i (j - 1); sum_between r a i (j - 1);
    Exact.between_def r.low r.high (sum r a i (j - 1)) (count r a i (j - 1));
    known_def r a (j - 1); present_def r (item a (j - 1)); fits_def r
  end
[@@decreases let j : int = j in let i : int = i in j - i]

(* The caller's own range and number of places bound the sum: with values up to [r.high] in at
   most [n] places it is at most [limit], when [n] times [r.high] is. *)
let (sum_at_most @ total) (r : {r : small | 0 <= r.high}) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (n : {n : int | j - i <= n})
    (limit : {l : int | Exact.covers r.high n l}) :
    {u : unit | sum r a i j <= limit} =
  ranges r a i j; sum_between r a i j;
  Exact.between_def r.low r.high (sum r a i j) (count r a i j); Exact.covers_def r.high n limit

let (sum_at_least_0 @ total) (r : {r : small | 0 <= r.low}) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) : {u : unit | 0 <= sum r a i j} =
  ranges r a i j; sum_between r a i j;
  Exact.between_def r.low r.high (sum r a i j) (count r a i j)

(* A mean of present values is itself in the range. So a [missing] outside the range can
   never be taken for a mean. *)
let (mean_in_range @ total) (how : rounding) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (least : int) (missing : int)
    (q : {q : int | is_mean how r a i j least missing q}) :
    {u : unit | present r q || q = missing} =
  is_mean_def how r a i j least missing q; ranges r a i j; sum_between r a i j; present_def r q;
  if 0 < count r a i j && least <= count r a i j then
    stays how r.low r.high (sum r a i j) (count r a i j) q
  else ()

let (mean_unique @ total) (how : rounding) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (least : int) (missing : int)
    (q : {q : int | is_mean how r a i j least missing q}) (p : {p : int | is_mean how r a i j least missing p}) : {u : unit | p = q} =
  is_mean_def how r a i j least missing q; is_mean_def how r a i j least missing p;
  if 0 < count r a i j && least <= count r a i j then unique how (sum r a i j) (count r a i j) q p
  else ()

(* Two parts of a period add up to the whole. *)
let rec (parts @ total) (r : small) (a : int iarray) (i : place) (m : {m : place | i <= m})
    (j : {j : place | m <= j && j <= i + 1_000_000}) :
    {u : unit | count r a i j = count r a i m + count r a m j
      && sum r a i j = sum r a i m + sum r a m j} =
  count_def r a m j; sum_def r a m j;
  if m = j then () else begin
    count_def r a i j; sum_def r a i j; parts r a i m (j - 1)
  end
[@@decreases let j : int = j in let m : int = m in j - m]

(* When the count is full, every value is present. So a total that is not missing leaves out
   nothing. *)
let rec (all_known @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000 && count r a i j = j - i})
    (k : {k : int | i <= k && k < j}) : {u : unit | known r a k} =
  count_def r a i j; ranges r a i (j - 1);
  if k = j - 1 then () else all_known r a i (j - 1) k
[@@decreases let j : int = j in let i : int = i in j - i]

(* And when one is missing, so is the total. *)
let (gap_shows @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000})
    (k : {k : int | i <= k && k < j && not (known r a k)}) (missing : int) :
    {u : unit | total r a i j missing = missing} =
  total_def r a i j missing;
  if count r a i j = j - i then all_known r a i j k else ()

(* When [missing] is a number that the values cannot add up to, the total is [missing]
   exactly when a value is. With values from 0 on, -1 is such a number. *)
let (total_known @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000})
    (missing : {m : int | Exact.outside r.low r.high (j - i) m}) :
    {u : unit | (total r a i j missing = missing) = (count r a i j <> j - i)} =
  total_def r a i j missing; ranges r a i j; sum_between r a i j;
  Exact.between_def r.low r.high (sum r a i j) (count r a i j);
  Exact.outside_def r.low r.high (j - i) missing

let (total_of_none @ total) (r : small) (a : int iarray) (i : place) (missing : int) :
    {u : unit | total r a i i missing = 0} =
  total_def r a i i missing; count_def r a i i; sum_def r a i i

(* {1 Code} *)

type tally = #{ n : int; s : int }

let rec (scan @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (k : {k : place | i <= k && k <= j})
    (n : {n : int | n = count r a i k}) (s : {s : int | s = sum r a i k}) :
    {t : tally | t.#n = count r a i j && t.#s = sum r a i j} =
  if k = j then #{ n; s }
  else begin
    ghost_ (count_def r a i (k + 1); sum_def r a i (k + 1));
    let there = is_known r a k in
    let v = get a k in
    scan r a i j (k + 1) (if there then n + 1 else n) (if there then s + v else s)
  end
[@@decreases let k : int = k in let j : int = j in j - k]

let (tally @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) :
    {t : tally | t.#n = count r a i j && t.#s = sum r a i j} =
  ghost_ (count_def r a i i; sum_def r a i i);
  scan r a i j i 0 0

let (total_of @ total) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (missing : int) :
    {t : int | t = total r a i j missing} =
  ghost_ (total_def r a i j missing);
  let #{ n; s } = tally r a i j in
  if n = j - i then s else missing

let (mean_of @ total) (how : rounding) (r : small) (a : int iarray) (i : place)
    (j : {j : place | i <= j && j <= i + 1_000_000}) (least : int) (missing : int) :
    {q : int | is_mean how r a i j least missing q} =
  let #{ n; s } = tally r a i j in
  ghost_ (ranges r a i j);
  if 0 < n && least <= n then begin
    let q = divide how s n in
    ghost_ (is_mean_def how r a i j least missing q);
    q
  end else begin
    ghost_ (is_mean_def how r a i j least missing missing);
    missing
  end
