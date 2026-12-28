(* Arrays that are filled from the last place to the first, as in [Fill] of the library. There the check is an argument of the program. Here
   it is [ok k], where [k] is there for the proof alone, so it may speak of the contents of a file. *)
open Borrow_iarray

(* Writes place [i] when the places after it are done. *)
let (put @ total) : ('k : immutable_data) ('a : immutable_data). (ok : ('k -> (int -> 'a -> bool) @ total)) @ total -> (k : 'k) @ ghost immutable total -> (n : {n : int | 0 <= n}) ->
   (i : {i : int | 0 <= i && i < n}) ->
   (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n && Fill.every (ok k) (Owned_array.contents a) (i + 1) n}) @ unique -> (v : {v : 'a | (ok k) i v}) @ immutable total ->
   {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && Fill.every (ok k) (Owned_array.contents r) i n} @ unique =
  fun ok k n i a v ->
  let before = ghost_ (Owned_array.contents (borrow_ a)) in
  ghost_ (Fill.keeps (ok k) before (i + 1) n i v; Vox_iarray.updated_read before i v i; Vox_iarray.updated_length before i v; Fill.every_def (ok k) (Vox_iarray.updated before i v) i n);
  Owned_array.set a i v

let rec (fill @ total) : ('k : immutable_data) ('a : immutable_data). (ok : ('k -> (int -> 'a -> bool) @ total)) @ total -> (k : 'k) @ ghost immutable total -> (n : {n : int | 0 <= n}) ->
   (f : ((i : {i : int | 0 <= i && i < n}) -> {v : 'a | (ok k) i v})) @ total -> (i : {i : int | 0 <= i && i <= n}) ->
   (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n && Fill.every (ok k) (Owned_array.contents a) i n}) @ unique ->
   {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && Fill.every (ok k) (Owned_array.contents r) 0 n} @ unique =
  fun ok k n f i a -> if i = 0 then a else fill ok k n f (i - 1) (put ok k n (i - 1) a (f (i - 1)))
[@@decreases let i : int = i in i]

(* An array with [f i] at place [i]. It starts as a copy of [room], of which nothing is left. *)
let (table @ total) : ('k : immutable_data) ('a : immutable_data). (ok : ('k -> (int -> 'a -> bool) @ total)) @ total -> (k : 'k) @ ghost immutable total -> (n : {n : int | 0 <= n}) ->
    (f : ((i : {i : int | 0 <= i && i < n}) -> {v : 'a | (ok k) i v})) @ total -> (room : {t : 'a iarray | Iarray.length t = n}) @ immutable total ->
    {r : 'a iarray | Iarray.length r = n && Fill.every (ok k) r 0 n} =
  fun ok k n f room -> ghost_ (Fill.every_def (ok k) room n n); Owned_array.into_iarray (fill ok k n f n (Owned_array.of_iarray room))

(* What [Fill.every] says of one place. *)
let (known_at @ total) (ok : (int -> int -> bool) @ total) (a : int iarray) (n : {n : int | n <= Iarray.length a && Fill.every ok a 0 n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | ok i (Walk_spec.at a i)} = Fill.every_at ok a i 0 n; Walk_spec.at_def a i
