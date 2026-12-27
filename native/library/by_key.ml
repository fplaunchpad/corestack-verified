(* Sums over the lines of a table that have one key, for every key in one pass over the table.

   A table is given by functions of the place of a line, from 0 on: its key and a value. Such a
   function is total: outside the table it gives some number, which nothing reads. The sums are
   numbers of OCaml, so the caller has to know that his own stay within them. *)
open Values
open Borrow_iarray

(* {1 Definition} *)

(* The sum of [value] over the first [n] lines, of those with the key [k]. *)
let[@def] rec sum (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (k : int) (n : int) =
  if 0 < n then sum key value k (n - 1) + (if key (n - 1) = k then value (n - 1) else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] one : (int -> int) @ total stateless = fun _ -> 1

(* How many of the first [n] lines have the key [k]. *)
let[@def] count (key : (int -> int) @ total stateless) (k : int) (n : int) = sum key one k n

(* {1 One pass}  [is i k v] says that [v] is right for the key [k] after [i] lines. *)

let rec (advance @ total) : ('a : immutable_data). (is : (int -> (int -> 'a -> bool) @ total)) @ total stateless -> (key : (int -> int)) @ total stateless ->
    (n : int) -> (from : {f : int | 0 <= f}) -> (a : {a : 'a iarray | Fill.every (is n) a from (Iarray.length a)}) @ immutable total ->
    (v : 'a) @ immutable total ->
    (hit : ((k : {k : int | k = key n}) -> {u : unit | (is (n + 1)) k v})) @ total ->
    (skip : ((k : {k : int | k <> key n}) -> (v : {v : 'a | (is n) k v}) @ immutable total -> {u : unit | (is (n + 1)) k v})) @ total ->
    {u : unit | Fill.every (is (n + 1)) (Vox_iarray.updated a (key n) v) from (Iarray.length a)} =
  fun is key n from a v hit skip ->
  Fill.every_def (is n) a from (Iarray.length a);
  Fill.every_def (is (n + 1)) (Vox_iarray.updated a (key n) v) from (Iarray.length a);
  if from < Iarray.length a then begin
    Vox_iarray.updated_read a (key n) v from; Vox_iarray.at_get a from;
    if from = key n then hit from else skip from (Iarray.Refined.get a from);
    advance is key n (from + 1) a v hit skip
  end else ()
[@@decreases let m : int = Iarray.length a in let from : int = from in if from < m then m - from else 0]

(* As it stands when the key is no place. *)
let rec (stay @ total) : ('a : immutable_data). (is : (int -> (int -> 'a -> bool) @ total)) @ total stateless -> (key : (int -> int)) @ total stateless ->
    (n : int) -> (from : {f : int | 0 <= f}) -> 
    (a : {a : 'a iarray | Fill.every (is n) a from (Iarray.length a) && not (0 <= key n && key n < Iarray.length a)}) @ immutable total ->
    (skip : ((k : {k : int | k <> key n}) -> (v : {v : 'a | (is n) k v}) @ immutable total -> {u : unit | (is (n + 1)) k v})) @ total ->
    {u : unit | Fill.every (is (n + 1)) a from (Iarray.length a)} =
  fun is key n from a skip ->
  Fill.every_def (is n) a from (Iarray.length a); Fill.every_def (is (n + 1)) a from (Iarray.length a);
  if from < Iarray.length a then begin
    Vox_iarray.at_get a from; skip from (Iarray.Refined.get a from); stay is key n (from + 1) a skip
  end else ()
[@@decreases let m : int = Iarray.length a in let from : int = from in if from < m then m - from else 0]

let rec (pass @ total) : ('a : immutable_data). (is : (int -> (int -> 'a -> bool) @ total)) @ total stateless -> (key : (int -> int)) @ total stateless ->
    (n : int) -> (f : ((i : {i : int | 0 <= i && i < n}) -> {k : int | k = key i})) @ total stateless ->
    (step : ((i : {i : int | 0 <= i && i < n}) -> (k : {k : int | k = key i}) -> (v : {v : 'a | (is i) k v}) @ immutable total -> {r : 'a | (is (i + 1)) k r})) @ total ->
    (skip : ((i : {i : int | 0 <= i && i < n}) -> (k : {k : int | k <> key i}) -> (v : {v : 'a | (is i) k v}) @ immutable total -> {u : unit | (is (i + 1)) k v})) @ total ->
    (m : int) -> (i : {i : int | 0 <= i && i <= n}) ->
    (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = m && Fill.every (is i) (Owned_array.contents a) 0 m}) @ unique ->
    {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = m && Fill.every (is n) (Owned_array.contents r) 0 m} @ unique =
  fun is key n f step skip m i a ->
  if i = n then a
  else begin
    let k = f i in
    let before = ghost_ (Owned_array.contents (borrow_ a)) in
    if 0 <= k && k < m then begin
      let v = Owned_array.get (borrow_ a) k in
      ghost_ (Vox_iarray.at_get before k; Fill.every_at (is i) before k 0 m);
      let r = step i k v in
      ghost_ (advance is key i 0 before r (fun j -> ()) (fun k v -> skip i k v); Vox_iarray.updated_length before k r);
      pass is key n f step skip m (i + 1) (Owned_array.set a k r)
    end else begin
      ghost_ (stay is key i 0 before (fun k v -> skip i k v));
      pass is key n f step skip m (i + 1) a
    end
  end
[@@decreases let n : int = n in let i : int = i in n - i]

(* {1 Sums of all keys from 0 on}

   The key and the value of every line stand in arrays. *)

type size = {n : int | 0 <= n}

type column = int iarray

let[@def] is_sum : column @ immutable total -> (column @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun keys values n k v -> v = sum (item keys) (item values) k n

(* [t] only gives an array of the wanted length. *)
let (sums @ total) (keys : column) (values : column) (t : column) :
    {r : column | Iarray.length r = Iarray.length t && Fill.every (((is_sum keys) values) (Iarray.length keys)) r 0 (Iarray.length t)} =
  let m = Iarray.length t in
  let n = Iarray.length keys in
  let zero = Fill.tabulate (((is_sum keys) values) 0) m (fun k -> ghost_ (is_sum_def keys values 0 k 0; sum_def (item keys) (item values) k 0); 0) t in
  Owned_array.into_iarray (pass ((is_sum keys) values) (item keys) n (fun i -> get keys i)
    (fun i k v ->
      let r = v + get values i in
      ghost_ (is_sum_def keys values i k v; is_sum_def keys values (i + 1) k r; sum_def (item keys) (item values) k (i + 1));
      r)
    (fun i k v -> is_sum_def keys values i k v; is_sum_def keys values (i + 1) k v; sum_def (item keys) (item values) k (i + 1))
    m 0 (Owned_array.of_iarray zero))

(* {1 From the arrays to what they hold} *)

let rec (same_sum @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (key' : (int -> int) @ total stateless) (value' : (int -> int) @ total stateless) (k : int) (n : size)
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | key i = key' i && value i = value' i}) @ total) :
    {u : unit | sum key value k n = sum key' value' k n} =
  sum_def key value k n; sum_def key' value' k n;
  if n = 0 then () else begin same (n - 1); same_sum key value key' value' k (n - 1) (fun i -> same i) end
[@@decreases let n : int = n in n]

(* {1 One pass with the caller's fact}  [ok k v] is what the caller wants to know of the number [v]
   at the place [k], and [fact] shows it from what the pass gives for the key [k]. *)

let rec (turned @ total) (was : (int -> int -> bool) @ total stateless) (ok : (int -> int -> bool) @ total stateless) (a : column) (m : int)
    (from : {from : int | 0 <= from && Fill.every was a from m})
    (fact : ((k : {k : int | 0 <= k && k < m}) -> (v : {v : int | was k v}) -> {u : unit | ok k v}) @ total) :
    {u : unit | Fill.every ok a from m} =
  Fill.every_def was a from m; Fill.every_def ok a from m;
  if from < m then begin
    (match Vox_iarray.at a from with Some v -> fact from v | None -> ());
    turned was ok a m (from + 1) (fun k v -> fact k v)
  end else ()
[@@decreases let m : int = m in let from : int = from in if from < m then m - from else 0]

let (sums_as @ total) (ok : (int -> int -> bool) @ total stateless) (keys : column) (values : column) (t : column)
    (fact : ((k : {k : int | 0 <= k && k < Iarray.length t}) -> (v : {v : int | v = sum (item keys) (item values) k (Iarray.length keys)}) -> {u : unit | ok k v}) @ total) :
    {r : column | Iarray.length r = Iarray.length t && Fill.every ok r 0 (Iarray.length t)} =
  let r = sums keys values t in
  ghost_ (turned (((is_sum keys) values) (Iarray.length keys)) ok r (Iarray.length t) 0 (fun k v ->
    is_sum_def keys values (Iarray.length keys) k v; fact k v));
  r

(* {1 Laws} *)

(* A key that no line has gets 0. *)
let rec (without @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (k : int) (n : size)
    (none : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | key i <> k}) @ total) : {u : unit | sum key value k n = 0} =
  sum_def key value k n;
  if n = 0 then () else begin none (n - 1); without key value k (n - 1) (fun i -> none i) end
[@@decreases let n : int = n in n]

(* There are from 0 to [n] lines with a key. *)
let rec (count_range @ total) (key : (int -> int) @ total stateless) (k : int) (n : size) : {u : unit | 0 <= count key k n && count key k n <= n} =
  count_def key k n; sum_def key one k n;
  if n = 0 then () else begin one_def (n - 1); count_def key k (n - 1); count_range key k (n - 1) end
[@@decreases let n : int = n in n]

(* {2 All keys together} *)

(* The sums of the keys 0 to [m - 1], added up. *)
let[@def] rec all_keys (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : int) (n : int) =
  if 0 < m then all_keys key value (m - 1) n + sum key value (m - 1) n else 0
[@@decreases let m : int = m in if 0 < m then m else 0]

(* The values of all lines with a key from 0 to [m - 1]. *)
let[@def] rec with_key (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : int) (n : int) =
  if 0 < n then with_key key value m (n - 1) + (if 0 <= key (n - 1) && key (n - 1) < m then value (n - 1) else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (one_more @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : size) (n : {n : int | 0 < n}) :
    {u : unit | all_keys key value m n = all_keys key value m (n - 1) + (if 0 <= key (n - 1) && key (n - 1) < m then value (n - 1) else 0)} =
  all_keys_def key value m n; all_keys_def key value m (n - 1);
  if m = 0 then () else begin sum_def key value (m - 1) n; one_more key value (m - 1) n end
[@@decreases let m : int = m in m]

let rec (nothing @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : size) : {u : unit | all_keys key value m 0 = 0} =
  all_keys_def key value m 0;
  if m = 0 then () else begin sum_def key value (m - 1) 0; nothing key value (m - 1) end
[@@decreases let m : int = m in m]

(* Nothing is lost and nothing counted twice. *)
let rec (kept @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (m : size) (n : size) :
    {u : unit | all_keys key value m n = with_key key value m n} =
  with_key_def key value m n;
  if n = 0 then nothing key value m else begin one_more key value m n; kept key value m (n - 1) end
[@@decreases let n : int = n in n]
