(* Arrays that are filled place by place, with what is known of every place.

   Vox has no "for all". [every ok a from n] is a recursive check that says it, where [ok] is a
   definition of the caller: [ok i v] says that [v] is right at place [i]. *)
open Borrow_iarray

(* {1 What is known of every place} *)

(* [ok i] holds for the value at every place [i] from [from] to [n - 1]. *)
let[@def] rec every : ('a : immutable_data). (int -> 'a -> bool) @ total -> 'a iarray @ immutable total -> int -> int -> bool =
  fun ok a from n ->
  if 0 <= from && from < n then
    (match Vox_iarray.at a from with Some v -> ok from v | None -> false) && every ok a (from + 1) n
  else 0 <= from
[@@decreases let from : int = from in let n : int = n in if 0 <= from && from < n then n - from else 0]

let rec (every_at @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (i : {i : int | 0 <= i && i < Iarray.length a}) -> (from : {f : int | 0 <= f && f <= i}) ->
    (n : {n : int | i < n && every ok a from n}) -> {u : unit | ok i (Iarray.Refined.get a i)} =
  fun ok a i from n ->
  every_def ok a from n;
  if i = from then Vox_iarray.at_get a i
  else every_at ok a i (from + 1) n
[@@decreases let i : int = i in let from : int = from in i - from]

(* The other way round: what [fact] shows for each place holds for all. *)
let rec (every_from @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (from : {f : int | 0 <= f}) -> (n : int) ->
    (fact : ((i : {i : int | from <= i && i < n}) -> {u : unit | match Vox_iarray.at a i with Some v -> ok i v | None -> false})) @ total ->
    {u : unit | every ok a from n} =
  fun ok a from n fact ->
  every_def ok a from n;
  if from < n then begin fact from; every_from ok a (from + 1) n (fun i -> fact i) end else ()
[@@decreases let n : int = n in let from : int = from in if from < n then n - from else 0]

(* When it does not hold for all, the first place where it fails. *)
let rec (place @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (k : {k : int | 0 <= k && k <= Iarray.length a && not (every ok a k (Iarray.length a))}) ->
    {i : int | k <= i && i < Iarray.length a && every ok a k i && (match Vox_iarray.at a i with Some v -> not (ok i v) | None -> false)} =
  fun ok a k ->
  every_def ok a k (Iarray.length a);
  if k = Iarray.length a then k
  else begin
    Vox_iarray.at_get a k;
    if ok k (Iarray.Refined.get a k) then begin let i = place ok a (k + 1) in ghost_ (every_def ok a k i); i end
    else begin ghost_ (every_def ok a k k); k end
  end
[@@decreases let k : int = k in let n : int = Iarray.length a in if k < n then n - k else 0]

(* An array for which [every] holds up to [n] has at least [n] places. *)
let rec (every_length @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (from : {f : int | 0 <= f}) -> (n : {n : int | every ok a from n}) -> {u : unit | n <= from || n <= Iarray.length a} =
  fun ok a from n ->
  every_def ok a from n; Vox_iarray.at_outside a from;
  if from < n then every_length ok a (from + 1) n else ()
[@@decreases let n : int = n in let from : int = from in if from < n then n - from else 0]

(* {1 Making an array} *)

(* A change before [from] leaves the later places as they are. *)
let rec (keeps @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (from : {f : int | 0 <= f}) -> (n : {n : int | every ok a from n}) -> (i : {i : int | i < from}) -> (v : 'a) @ immutable total ->
    {u : unit | every ok (Vox_iarray.updated a i v) from n} =
  fun ok a from n i v ->
  every_def ok a from n; every_def ok (Vox_iarray.updated a i v) from n;
  if from < n then begin Vox_iarray.updated_read a i v from; keeps ok a (from + 1) n i v end else ()
[@@decreases let n : int = n in let from : int = from in if from < n then n - from else 0]

(* Writes place [i] when the places after it are done. *)
let (put @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (n : {n : int | 0 <= n}) ->
   (i : {i : int | 0 <= i && i < n}) -> 
   (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n && every ok (Owned_array.contents a) (i + 1) n}) @ unique ->
   (v : {v : 'a | ok i v}) @ immutable total ->
   {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && every ok (Owned_array.contents r) i n} @ unique =
  fun ok n i a v ->
  let before = ghost_ (Owned_array.contents (borrow_ a)) in
  ghost_ (keeps ok before (i + 1) n i v; Vox_iarray.updated_read before i v i; Vox_iarray.updated_length before i v;
          every_def ok (Vox_iarray.updated before i v) i n);
  Owned_array.set a i v

(* Fills the places before [i] from the last to the first with [f]. *)
let rec (fill @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (n : {n : int | 0 <= n}) ->
   (f : ((i : {i : int | 0 <= i && i < n}) -> {v : 'a | ok i v})) @ total ->
   (i : {i : int | 0 <= i && i <= n}) -> 
   (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n && every ok (Owned_array.contents a) i n}) @ unique ->
   {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && every ok (Owned_array.contents r) 0 n} @ unique =
  fun ok n f i a ->
  if i = 0 then a else fill ok n f (i - 1) (put ok n (i - 1) a (f (i - 1)))
[@@decreases let i : int = i in i]

(* An array of [n] places with [f i] at place [i]. It starts as a copy of [t], of which
   nothing is left. *)
let (tabulate @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (n : {n : int | 0 <= n}) ->
    (f : ((i : {i : int | 0 <= i && i < n}) -> {v : 'a | ok i v})) @ total ->
    (t : {t : 'a iarray | Iarray.length t = n}) @ immutable total ->
    {r : 'a iarray | Iarray.length r = n && every ok r 0 n} =
  fun ok n f t ->
  ghost_ (every_def ok t n n);
  Owned_array.into_iarray (fill ok n f n (Owned_array.of_iarray t))

(* An array of [n] places, all the same. This is the one step without a proof that it ends:
   the library function stops the program when there is no memory. *)
let blank : ('a : immutable_data). (n : {n : int | 0 <= n}) -> (v : 'a) @ immutable total -> {r : 'a iarray | Iarray.length r = n} =
  fun n v -> (Iarray.init : int -> local_ (int -> 'a) -> 'a iarray) n (fun _ -> v)
