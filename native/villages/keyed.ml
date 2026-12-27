(* Tables joined by key: sums and best lines over the lines that have one key, for every key in
   one pass over the table.

   A table is given by functions of the place of a line, from 0 on: its key, a value, a name.
   Such a function is total: outside the table it gives some number, which nothing reads. *)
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

(* Line [i] is better than line [b]: by its score, and when that is the same by the smaller name. *)
let[@def] better (largest : bool) (score : (int -> int) @ total stateless) (name : (int -> int) @ total stateless) (i : int) (b : int) =
  if score i = score b then name i < name b else if largest then score b < score i else score i < score b

(* The best of the first [n] lines, of those with the key [k] and a score, or -1. A score below 0
   is a missing one. *)
let[@def] rec best (largest : bool) (key : (int -> int) @ total stateless) (score : (int -> int) @ total stateless) (name : (int -> int) @ total stateless) (k : int) (n : int) =
  if 0 < n then
    let b : int = best largest key score name k (n - 1) in
    if key (n - 1) = k && 0 <= score (n - 1) && (b < 0 || better largest score name (n - 1) b) then n - 1 else b
  else -1
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A number read in two ways. *)
let (reads @ total) (a : int iarray) (i : int) :
    {u : unit | match Vox_iarray.at a i with Some v -> 0 <= i && i < Iarray.length a && item a i = v | None -> (i < 0 || Iarray.length a <= i) && item a i = 0} =
  item_def a i; if 0 <= i && i < Iarray.length a then Vox_iarray.at_get a i else Vox_iarray.at_outside a i

(* [n] places of some array, to be written over. *)
let (space @ total) (room : int iarray) (n : {n : int | 0 <= n && n <= Iarray.length room}) : {a : int iarray | Iarray.length a = n} = Vox_iarray.sub room 0 n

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

(* {1 Sums and best lines of all keys from 0 on}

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

let[@def] is_best : bool -> (column @ immutable total -> (column @ immutable total -> (column @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless) @ total stateless =
  fun largest keys scores names n k v -> v = best largest (item keys) (item scores) (item names) k n

let (bests @ total) (largest : bool) (keys : column) (scores : column) (names : column) (t : column) :
    {r : column | Iarray.length r = Iarray.length t && Fill.every (((((is_best largest) keys) scores) names) (Iarray.length keys)) r 0 (Iarray.length t)} =
  let m = Iarray.length t in
  let n = Iarray.length keys in
  let none = Fill.tabulate (((((is_best largest) keys) scores) names) 0) m (fun k ->
    let v = -1 in ghost_ (is_best_def largest keys scores names 0 k v; best_def largest (item keys) (item scores) (item names) k 0); v) t in
  Owned_array.into_iarray (pass ((((is_best largest) keys) scores) names) (item keys) n (fun i -> get keys i)
    (fun i k b ->
      ghost_ (is_best_def largest keys scores names i k b; best_def largest (item keys) (item scores) (item names) k (i + 1);
              better_def largest (item scores) (item names) i b);
      let x = get scores i in
      let r = if 0 <= x && (b < 0 || (let y = get scores b in if x = y then get names i < get names b else if largest then y < x else x < y)) then i else b in
      ghost_ (is_best_def largest keys scores names (i + 1) k r);
      r)
    (fun i k b -> is_best_def largest keys scores names i k b; is_best_def largest keys scores names (i + 1) k b;
      best_def largest (item keys) (item scores) (item names) k (i + 1))
    m 0 (Owned_array.of_iarray none))

(* {1 From the arrays to what they hold} *)

let rec (same_sum @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (key' : (int -> int) @ total stateless) (value' : (int -> int) @ total stateless) (k : int) (n : size)
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | key i = key' i && value i = value' i}) @ total) :
    {u : unit | sum key value k n = sum key' value' k n} =
  sum_def key value k n; sum_def key' value' k n;
  if n = 0 then () else begin same (n - 1); same_sum key value key' value' k (n - 1) (fun i -> same i) end
[@@decreases let n : int = n in n]

let rec (best_range @ total) (largest : bool) (key : (int -> int) @ total stateless) (score : (int -> int) @ total stateless) (name : (int -> int) @ total stateless) (k : int) (n : size) :
    {u : unit | let b = best largest key score name k n in -1 <= b && b < n && (b < 0 || (key b = k && 0 <= score b))} =
  best_def largest key score name k n;
  if n = 0 then () else best_range largest key score name k (n - 1)
[@@decreases let n : int = n in n]

let rec (same_best @ total) (largest : bool) (key : (int -> int) @ total stateless) (score : (int -> int) @ total stateless) (name : (int -> int) @ total stateless) (key' : (int -> int) @ total stateless) (score' : (int -> int) @ total stateless) (name' : (int -> int) @ total stateless) (k : int) (n : size)
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | key i = key' i && score i = score' i && name i = name' i}) @ total) :
    {u : unit | best largest key score name k n = best largest key' score' name' k n} =
  best_def largest key score name k n; best_def largest key' score' name' k n;
  if n = 0 then () else begin
    same (n - 1); same_best largest key score name key' score' name' k (n - 1) (fun i -> same i);
    best_range largest key score name k (n - 1);
    let b : {b : int | b = best largest key score name k (n - 1)} = best largest key score name k (n - 1) in
    better_def largest score name (n - 1) b; better_def largest score' name' (n - 1) b;
    if 0 <= b then same b else ()
  end
[@@decreases let n : int = n in n]

(* {1 One pass with the caller's fact}  [ok k v] is what the caller wants to know of the number [v]
   at the place [k], and [fact] shows it from the sum or the best line of the key [k]. *)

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

let (bests_as @ total) (ok : (int -> int -> bool) @ total stateless) (largest : bool) (keys : column) (scores : column) (names : column) (t : column)
    (fact : ((k : {k : int | 0 <= k && k < Iarray.length t}) ->
      (v : {v : int | v = best largest (item keys) (item scores) (item names) k (Iarray.length keys)}) -> {u : unit | ok k v}) @ total) :
    {r : column | Iarray.length r = Iarray.length t && Fill.every ok r 0 (Iarray.length t)} =
  let r = bests largest keys scores names t in
  ghost_ (turned (((((is_best largest) keys) scores) names) (Iarray.length keys)) ok r (Iarray.length t) 0 (fun k v ->
    is_best_def largest keys scores names (Iarray.length keys) k v; fact k v));
  r

(* Two facts that agree at every place hold for the same arrays. *)
let rec (same_every @ total) (ok : (int -> int -> bool) @ total stateless) (ok' : (int -> int -> bool) @ total stateless) (a : column) (m : {m : int | m <= Iarray.length a})
    (from : {from : int | 0 <= from})
    (same : ((k : {k : int | 0 <= k && k < m}) -> (v : int) -> {u : unit | ok k v = ok' k v}) @ total) :
    {u : unit | Fill.every ok a from m = Fill.every ok' a from m} =
  Fill.every_def ok a from m; Fill.every_def ok' a from m;
  if from < m then begin
    Vox_iarray.at_get a from; same from (Iarray.Refined.get a from); same_every ok ok' a m (from + 1) (fun k v -> same k v)
  end else ()
[@@decreases let m : int = m in let from : int = from in if from < m then m - from else 0]

(* The number at a place of an array for which [is] is known. *)
let[@inline] (known @ total) (is : (int -> int -> bool) @ total stateless) (a : column) (m : {m : int | m <= Iarray.length a && Fill.every is a 0 m})
    (k : {k : int | 0 <= k && k < m}) : {v : int | is k v && v = item a k} =
  ghost_ (Fill.every_at is a k 0 m; item_def a k);
  Iarray.Refined.get a k
