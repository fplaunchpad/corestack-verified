(* Best lines by key, for every key in one pass over the table, with [By_key] of the library, and
   ways to read an array for which a fact is known. A line has a key, a score and a name, given
   as functions of its place. *)
open Values
open By_key
open Borrow_iarray

(* {1 Definition} *)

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

(* {1 The best line of all keys from 0 on} *)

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

(* The same with the caller's fact. *)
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
