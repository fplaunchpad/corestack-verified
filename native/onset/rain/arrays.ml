(* Arrays that are filled from the last place to the first, as in [Made] of native/trees. There the check [ok] takes any [k]; here one that is
   total, so that a check can hand parts of it to another check, as those for arrays of arrays do. [k] is there for the proof alone. *)
open Borrow_iarray

(* Writes place [i] when the places after it are done. *)
let (put @ total) : ('k : immutable_data) ('a : immutable_data). (ok : ('k @ total immutable -> (int -> 'a -> bool) @ total)) @ total -> (k : 'k) @ ghost immutable total -> (n : {n : int | 0 <= n}) ->
   (i : {i : int | 0 <= i && i < n}) ->
   (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n && Fill.every (ok k) (Owned_array.contents a) (i + 1) n}) @ unique -> (v : {v : 'a | (ok k) i v}) @ immutable total ->
   {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && Fill.every (ok k) (Owned_array.contents r) i n} @ unique =
  fun ok k n i a v ->
  let before = ghost_ (Owned_array.contents (borrow_ a)) in
  ghost_ (Fill.keeps (ok k) before (i + 1) n i v; Vox_iarray.updated_read before i v i; Vox_iarray.updated_length before i v; Fill.every_def (ok k) (Vox_iarray.updated before i v) i n);
  Owned_array.set a i v

let rec (fill @ total) : ('k : immutable_data) ('a : immutable_data). (ok : ('k @ total immutable -> (int -> 'a -> bool) @ total)) @ total -> (k : 'k) @ ghost immutable total -> (n : {n : int | 0 <= n}) ->
   (f : ((i : {i : int | 0 <= i && i < n}) -> {v : 'a | (ok k) i v})) @ total -> (i : {i : int | 0 <= i && i <= n}) ->
   (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n && Fill.every (ok k) (Owned_array.contents a) i n}) @ unique ->
   {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && Fill.every (ok k) (Owned_array.contents r) 0 n} @ unique =
  fun ok k n f i a -> if i = 0 then a else fill ok k n f (i - 1) (put ok k n (i - 1) a (f (i - 1)))
[@@decreases let i : int = i in i]

(* An array with [f i] at place [i]. It starts as a copy of [room], of which nothing is left. *)
let (table @ total) : ('k : immutable_data) ('a : immutable_data). (ok : ('k @ total immutable -> (int -> 'a -> bool) @ total)) @ total -> (k : 'k) @ ghost immutable total -> (n : {n : int | 0 <= n}) ->
    (f : ((i : {i : int | 0 <= i && i < n}) -> {v : 'a | (ok k) i v})) @ total -> (room : {t : 'a iarray | Iarray.length t = n}) @ immutable total ->
    {r : 'a iarray | Iarray.length r = n && Fill.every (ok k) r 0 n} =
  fun ok k n f room -> ghost_ (Fill.every_def (ok k) room n n); Owned_array.into_iarray (fill ok k n f n (Owned_array.of_iarray room))
