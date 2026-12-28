(* What holds for the sums, counts and means of [lines.ml], whatever the keys and values are. *)
open Exact
open Lines

type f = (int -> int)

(* {1 The same lines give the same} *)

let rec (same @ total) (key : f @ total stateless) (v : f @ total stateless) (key' : f @ total stateless) (v' : f @ total stateless) (k : int) (n : int)
    (fact : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | key i = key' i && v i = v' i}) @ total) :
    {u : unit | number key v k n = number key' v' k n && total key v k n = total key' v' k n && mean key v k n = mean key' v' k n} =
  number_def key v k n; number_def key' v' k n; total_def key v k n; total_def key' v' k n; mean_def key v k n; mean_def key' v' k n;
  if 0 < n then begin
    fact (n - 1); takes_def key v k (n - 1); takes_def key' v' k (n - 1); same key v key' v' k (n - 1) (fun i -> fact i)
  end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 When a mean is missing, and where it lies} *)

let rec (number_range @ total) (key : f @ total stateless) (v : f @ total stateless) (k : int) (n : {n : int | 0 <= n}) : {u : unit | 0 <= number key v k n && number key v k n <= n} =
  number_def key v k n; if n = 0 then () else number_range key v k (n - 1)
[@@decreases let n : int = n in n]

(* A line that is taken makes the count more than 0, and a count above 0 has such a line. *)
let rec (counted @ total) (key : f @ total stateless) (v : f @ total stateless) (k : int) (n : int) (i : {i : int | 0 <= i && i < n && key i = k && present (v i)}) : {u : unit | 0 < number key v k n} =
  number_def key v k n; takes_def key v k (n - 1); number_range key v k (n - 1); if i = n - 1 then () else counted key v k (n - 1) i
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (one_of @ total) (key : f @ total stateless) (v : f @ total stateless) (k : int) (n : {n : int | number key v k n <> 0}) : {i : int | 0 <= i && i < n && key i = k && present (v i)} =
  number_def key v k n; takes_def key v k (n - 1); if takes key v k (n - 1) then n - 1 else one_of key v k (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (total_within @ total) (key : f @ total stateless) (v : f @ total stateless) (low : int) (high : int) (k : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | not (present (v i)) || (low <= v i && v i <= high)}) @ total) :
    {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.of_int low) (Bigint.of_int (number key v k n))) (total key v k n)
      && Bigint.( <= ) (total key v k n) (Bigint.mul (Bigint.of_int high) (Bigint.of_int (number key v k n)))} =
  number_def key v k n; total_def key v k n;
  if n = 0 then () else begin takes_def key v k (n - 1); each (n - 1); number_range key v k (n - 1); total_within key v low high k (n - 1) (fun i -> each i) end
[@@decreases let n : int = n in n]

type limit = {x : int | -900_000_000_000 <= x && x <= 900_000_000_000}

(* A mean is within the range of its values, and so it is missing exactly when there is no value. *)
let (mean_says @ total) (key : f @ total stateless) (v : f @ total stateless) (low : limit) (high : limit) (k : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | not (present (v i)) || (low <= v i && v i <= high)}) @ total) :
    {u : unit | if number key v k n = 0 then mean key v k n = -1_000_000_000_000
      else low <= mean key v k n && mean key v k n <= high && Bigint.of_int (mean key v k n) = R.r (total key v k n) (Bigint.of_int (number key v k n))} =
  mean_def key v k n; number_range key v k n; total_within key v low high k n (fun i -> each i);
  if number key v k n = 0 then () else begin
    R.within (Bigint.of_int low) (Bigint.of_int high) (total key v k n) (Bigint.of_int (number key v k n));
    whole_says (R.r (total key v k n) (Bigint.of_int (number key v k n)))
  end

(* {1 Tiles}  The lines of two tables one after the other, or in two tiles of a map. *)

let rec (joined @ total) (key : f @ total stateless) (v : f @ total stateless) (key1 : f @ total stateless) (v1 : f @ total stateless) (key2 : f @ total stateless) (v2 : f @ total stateless)
    (k : int) (n1 : {n : int | 0 <= n && n <= 1_000_000_000_000}) (n2 : {n : int | 0 <= n && n <= 1_000_000_000_000})
    (first : ((i : {i : int | 0 <= i && i < n1}) -> {u : unit | key i = key1 i && v i = v1 i}) @ total)
    (second : ((i : {i : int | 0 <= i && i < n2}) -> {u : unit | key (n1 + i) = key2 i && v (n1 + i) = v2 i}) @ total) :
    {u : unit | number key v k (n1 + n2) = number key1 v1 k n1 + number key2 v2 k n2
      && total key v k (n1 + n2) = Bigint.add (total key1 v1 k n1) (total key2 v2 k n2)} =
  number_def key2 v2 k n2; total_def key2 v2 k n2;
  if n2 = 0 then same key v key1 v1 k n1 (fun i -> first i)
  else begin
    number_def key v k (n1 + n2); total_def key v k (n1 + n2); second (n2 - 1); takes_def key v k (n1 + n2 - 1); takes_def key2 v2 k (n2 - 1);
    joined key v key1 v1 key2 v2 k n1 (n2 - 1) (fun i -> first i) (fun i -> second i)
  end
[@@decreases let n : int = n2 in n]

(* {1 Order}  [p] says which line stands at a place in the other order, and [q] where a line has gone. *)

type size = {n : int | 0 <= n && n <= 1_000_000_000_000}

(* The first [n] lines of the other order, of those that are among the first [m] of this one. *)
let[@def] rec number_to (key : f @ total stateless) (v : f @ total stateless) (p : f @ total stateless) (k : int) (m : int) (n : int) =
  if 0 < n then number_to key v p k m (n - 1) + (if p (n - 1) < m && takes key v k (p (n - 1)) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec total_to (key : f @ total stateless) (v : f @ total stateless) (p : f @ total stateless) (k : int) (m : int) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (total_to key v p k m (n - 1)) (if p (n - 1) < m && takes key v k (p (n - 1)) then Bigint.of_int (v (p (n - 1))) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

(* One more line of this order is one more of the other, once its place is reached. *)
let rec (one_more @ total) (key : f @ total stateless) (v : f @ total stateless) (p : f @ total stateless) (q : f @ total stateless) (k : int) (m : size) (n : size)
    (there : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= p i && q (p i) = i}) @ total) (back : {u : unit | p (q m) = m && 0 <= q m}) :
    {u : unit | number_to key v p k (m + 1) n = number_to key v p k m n + (if q m < n && takes key v k m then 1 else 0)
      && total_to key v p k (m + 1) n = Bigint.add (total_to key v p k m n) (if q m < n && takes key v k m then Bigint.of_int (v m) else 0Z)} =
  number_to_def key v p k (m + 1) n; number_to_def key v p k m n; total_to_def key v p k (m + 1) n; total_to_def key v p k m n;
  if n = 0 then () else begin there (n - 1); one_more key v p q k m (n - 1) (fun i -> there i) back end
[@@decreases let n : int = n in n]

let rec (nothing_yet @ total) (key : f @ total stateless) (v : f @ total stateless) (p : f @ total stateless) (k : int) (n : size)
    (there : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= p i}) @ total) : {u : unit | number_to key v p k 0 n = 0 && total_to key v p k 0 n = 0Z} =
  number_to_def key v p k 0 n; total_to_def key v p k 0 n;
  if n = 0 then () else begin there (n - 1); nothing_yet key v p k (n - 1) (fun i -> there i) end
[@@decreases let n : int = n in n]

let rec (all_reached @ total) (key : f @ total stateless) (v : f @ total stateless) (p : f @ total stateless) (q : f @ total stateless) (k : int) (n : size) (m : {m : size | m <= n})
    (there : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= p i && p i < n && q (p i) = i}) @ total)
    (back : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= q i && q i < n && p (q i) = i}) @ total) :
    {u : unit | number_to key v p k m n = number key v k m && total_to key v p k m n = total key v k m} =
  number_def key v k m; total_def key v k m;
  if m = 0 then nothing_yet key v p k n (fun i -> there i)
  else begin back (m - 1); one_more key v p q k (m - 1) n (fun i -> there i) (); all_reached key v p q k n (m - 1) (fun i -> there i) (fun i -> back i) end
[@@decreases let m : int = m in m]

let rec (in_order @ total) (key : f @ total stateless) (v : f @ total stateless) (key' : f @ total stateless) (v' : f @ total stateless) (p : f @ total stateless) (k : int) (m : int) (n : size)
    (fact : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | p i < m && key' i = key (p i) && v' i = v (p i)}) @ total) :
    {u : unit | number key' v' k n = number_to key v p k m n && total key' v' k n = total_to key v p k m n} =
  number_def key' v' k n; total_def key' v' k n; number_to_def key v p k m n; total_to_def key v p k m n;
  if n = 0 then () else begin
    fact (n - 1); takes_def key' v' k (n - 1); takes_def key v k (p (n - 1)); in_order key v key' v' p k m (n - 1) (fun i -> fact i) end
[@@decreases let n : int = n in n]

(* Lines in another order have the same counts, sums and means. *)
let (reordered @ total) (key : f @ total stateless) (v : f @ total stateless) (key' : f @ total stateless) (v' : f @ total stateless) (p : f @ total stateless) (q : f @ total stateless)
    (k : int) (n : size)
    (fact : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | key' i = key (p i) && v' i = v (p i)}) @ total)
    (there : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= p i && p i < n && q (p i) = i}) @ total)
    (back : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= q i && q i < n && p (q i) = i}) @ total) :
    {u : unit | number key' v' k n = number key v k n && total key' v' k n = total key v k n && mean key' v' k n = mean key v k n} =
  mean_def key v k n; mean_def key' v' k n;
  in_order key v key' v' p k n n (fun i -> there i; fact i); all_reached key v p q k n n (fun i -> there i) (fun i -> back i)
