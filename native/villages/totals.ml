(* Laws about sums by key in general: what all keys get is what the table holds, and in a list in
   strict order each pair occurs once. *)

(* {1 All keys together} *)

(* The sums of the keys 0 to [m - 1], added up. *)
let[@def] rec all_keys (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : int) (n : int) =
  if 0 < m then all_keys key value (m - 1) n + Keyed.sum key value (m - 1) n else 0
[@@decreases let m : int = m in if 0 < m then m else 0]

(* The values of all lines with a key from 0 to [m - 1]. *)
let[@def] rec with_key (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : int) (n : int) =
  if 0 < n then with_key key value m (n - 1) + (if 0 <= key (n - 1) && key (n - 1) < m then value (n - 1) else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (one_more @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : Keyed.size) (n : {n : int | 0 < n}) :
    {u : unit | all_keys key value m n = all_keys key value m (n - 1) + (if 0 <= key (n - 1) && key (n - 1) < m then value (n - 1) else 0)} =
  all_keys_def key value m n; all_keys_def key value m (n - 1);
  if m = 0 then () else begin Keyed.sum_def key value (m - 1) n; one_more key value (m - 1) n end
[@@decreases let m : int = m in m]

let rec (nothing @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : Keyed.size) : {u : unit | all_keys key value m 0 = 0} =
  all_keys_def key value m 0;
  if m = 0 then () else begin Keyed.sum_def key value (m - 1) 0; nothing key value (m - 1) end
[@@decreases let m : int = m in m]

(* Nothing is lost and nothing counted twice. *)
let rec (kept @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : Keyed.size) (n : Keyed.size) :
    {u : unit | all_keys key value m n = with_key key value m n} =
  with_key_def key value m n;
  if n = 0 then nothing key value m else begin one_more key value m n; kept key value m (n - 1) end
[@@decreases let n : int = n in n]

(* {1 Lists in strict order} *)

(* A later line has a later pair. *)
let rec (later @ total) (one : (int -> int) @ total stateless) (two : (int -> int) @ total stateless) (n : int)
    (i : {i : int | 0 <= i}) (j : {j : int | i < j && j < n})
    (strict : ((i : {i : int | 1 <= i && i < n}) -> {u : unit | one (i - 1) < one i || (one (i - 1) = one i && two (i - 1) < two i)}) @ total) :
    {u : unit | one i < one j || (one i = one j && two i < two j)} =
  strict j;
  if i = j - 1 then () else later one two n i (j - 1) (fun i -> strict i)
[@@decreases let j : int = j in j]

(* The sum over the lines with the key [k] is [c], when [c] is the value of the one line [at] that
   has [x] beside this key, and the others have 0. The key is the first number of the pair when
   [first], and otherwise the second. *)
let rec (single @ total) (first : bool) (one : (int -> int) @ total stateless) (two : (int -> int) @ total stateless) (value : (int -> int) @ total stateless)
    (k : int) (x : int) (c : int) (all : int) (n : {n : int | 0 <= n && n <= all}) (at : {l : int | 0 <= l && l < all && one l = k && two l = x})
    (strict : ((i : {i : int | 1 <= i && i < all}) ->
      {u : unit | if first then one (i - 1) < one i || (one (i - 1) = one i && two (i - 1) < two i)
        else two (i - 1) < two i || (two (i - 1) = two i && one (i - 1) < one i)}) @ total)
    (fact : ((i : {i : int | 0 <= i && i < all && one i = k}) -> {u : unit | value i = (if two i = x then c else 0)}) @ total) :
    {u : unit | Keyed.sum one value k n = (if at < n then c else 0)} =
  Keyed.sum_def one value k n;
  if n = 0 then () else begin
    single first one two value k x c all (n - 1) at (fun i -> strict i) (fun i -> fact i);
    let i = n - 1 in
    if one i = k then begin
      fact i;
      if i = at then ()
      else if first then begin
        if i < at then later one two all i at (fun i -> strict i) else later one two all at i (fun i -> strict i)
      end else begin
        if i < at then later two one all i at (fun i -> strict i) else later two one all at i (fun i -> strict i)
      end
    end else ()
  end
[@@decreases let n : int = n in n]

(* Without a best line there is no line with this key, and so no sum. *)
let rec (no_line @ total) (largest : bool) (key : (int -> int) @ total stateless) (score : (int -> int) @ total stateless) (name : (int -> int) @ total stateless)
    (value : (int -> int) @ total stateless) (k : int) (n : {n : int | 0 <= n && Keyed.best largest key score name k n < 0})
    (scores : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= score i}) @ total) : {u : unit | Keyed.sum key value k n = 0} =
  Keyed.sum_def key value k n; Keyed.best_def largest key score name k n;
  if n = 0 then () else begin
    scores (n - 1); Keyed.best_range largest key score name k (n - 1);
    no_line largest key score name value k (n - 1) (fun i -> scores i)
  end
[@@decreases let n : int = n in n]
