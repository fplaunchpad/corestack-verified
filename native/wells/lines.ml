(* Sums, counts and means of the lines of a long table by a key: the pixels of each watershed, or the
   images of each day. A line has a key and a value, which may be missing. The table is given by two
   functions of the place of a line. *)
open Values
open Exact
open Borrow_iarray

(* {1 Definition}  Of the first [n] lines, those with the key [k] and a present value. *)

let[@def] takes (key : series @ total stateless) (v : series @ total stateless) (k : int) (i : int) = key i = k && present (v i)

let[@def] rec number (key : series @ total stateless) (v : series @ total stateless) (k : int) (n : int) =
  if 0 < n then number key v k (n - 1) + (if takes key v k (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec total (key : series @ total stateless) (v : series @ total stateless) (k : int) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (total key v k (n - 1)) (if takes key v k (n - 1) then Bigint.of_int (v (n - 1)) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] mean (key : series @ total stateless) (v : series @ total stateless) (k : int) (n : int) =
  if number key v k n = 0 then -1_000_000_000_000 else whole (R.r (total key v k n) (Bigint.of_int (number key v k n)))

(* {1 Size}  With values up to 10^7 on either side of 0 and up to 10^11 lines a sum is at most 10^18,
   which 63 bits hold. Without a limit of the lines the sum could be too large for them. *)

type lines = {n : int | 0 <= n && n <= 100_000_000_000}

let[@def transparent] small (v : int) = not (present v) || (-10_000_000 <= v && v <= 10_000_000)

(* {1 Code}  One pass over the lines for all keys from 0 to [m - 1]. *)

type column = int iarray

let[@def] is_number : column @ immutable total -> (column @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun keys values n k x -> x = number (item keys) (item values) k n && 0 <= x && x <= n

let[@def] is_total : column @ immutable total -> (column @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun keys values n k x -> Bigint.of_int x = total (item keys) (item values) k n && -10_000_000 * n <= x && x <= 10_000_000 * n

let (numbers @ total) (keys : column) (values : {v : column | Iarray.length v = Iarray.length keys && Iarray.length v <= 100_000_000_000})
    (t : column) : {r : column | Iarray.length r = Iarray.length t && Fill.every (((is_number keys) values) (Iarray.length keys)) r 0 (Iarray.length t)} =
  let m = Iarray.length t in
  let zero = Fill.tabulate (((is_number keys) values) 0) m (fun k -> ghost_ (is_number_def keys values 0 k 0; number_def (item keys) (item values) k 0); 0) t in
  Owned_array.into_iarray (By_key.pass ((is_number keys) values) (item keys) (Iarray.length keys) (fun i -> get keys i)
    (fun i k x ->
      let y = if get values i = -1_000_000_000_000 then x else x + 1 in
      ghost_ (is_number_def keys values i k x; is_number_def keys values (i + 1) k y; number_def (item keys) (item values) k (i + 1); takes_def (item keys) (item values) k i);
      y)
    (fun i k x -> is_number_def keys values i k x; is_number_def keys values (i + 1) k x; number_def (item keys) (item values) k (i + 1); takes_def (item keys) (item values) k i)
    m 0 (Owned_array.of_iarray zero))

let (totals @ total) (keys : column) (values : {v : column | Iarray.length v = Iarray.length keys && Iarray.length v <= 100_000_000_000})
    (fits : ((i : {i : int | 0 <= i && i < Iarray.length keys}) -> {u : unit | small (item values i)}) @ total ghost)
    (t : column) : {r : column | Iarray.length r = Iarray.length t && Fill.every (((is_total keys) values) (Iarray.length keys)) r 0 (Iarray.length t)} =
  let m = Iarray.length t in
  let zero = Fill.tabulate (((is_total keys) values) 0) m (fun k -> ghost_ (is_total_def keys values 0 k 0; total_def (item keys) (item values) k 0); 0) t in
  Owned_array.into_iarray (By_key.pass ((is_total keys) values) (item keys) (Iarray.length keys) (fun i -> get keys i)
    (fun i k x ->
      let w = get values i in
      let y = if w = -1_000_000_000_000 then x else x + w in
      ghost_ (fits i; is_total_def keys values i k x; is_total_def keys values (i + 1) k y; total_def (item keys) (item values) k (i + 1); takes_def (item keys) (item values) k i);
      y)
    (fun i k x -> is_total_def keys values i k x; is_total_def keys values (i + 1) k x; total_def (item keys) (item values) k (i + 1); takes_def (item keys) (item values) k i)
    m 0 (Owned_array.of_iarray zero))
